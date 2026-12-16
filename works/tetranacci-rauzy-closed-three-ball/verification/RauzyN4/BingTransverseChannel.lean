import RauzyN4.BingPhysicalTransversePair
import RauzyN4.BingTransverseCube

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingTransverseChannel

open BingRadialSuccessor (E)
open BingTransversePrismPair (Space cell mark level)
open BingTransverseFiberBudget (fiber bufferedBox buffered_box_budget_iff cell_diameter_floors)
open BingTransverseCube (coords cube top)
open BingPhysicalTransversePair (Sections boxCell cell_in_box fiber_in_cell)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000

/-- The chart sends the two actual surfaces to the two cube boundaries,
with the two prescribed endpoints on the positive vertical axis. -/
def MarkedChart (g : E ≃ₜ E) (S T : Set E) (x y : E) : Prop :=
  IsPLHomeomorphOn g univ univ ∧ g '' S = frontier (cube 1) ∧ g '' T = frontier (cube 2) ∧
    g x = top 1 ∧ g y = top 2

/-- The center of the old cut and the center of the new cut are distinct
physical points on the moving common face. -/
theorem MarkedChart.distinct {g : E ≃ₜ E} {S T : Set E} {x y : E}
    (frame : MarkedChart g S T x y) : x ≠ y := by
  intro equal
  have hit : top 1 = top 2 := frame.2.2.2.1.symm.trans ((congrArg g equal).trans frame.2.2.2.2)
  have coordinates : (((0,0),1) : Space) = ((0,0),2) := coords.injective hit
  have heights := congrArg Prod.snd coordinates
  norm_num at heights

def toPhysical (g : E ≃ₜ E) : Space ≃ₜ E := coords.toHomeomorph.trans g.symm

def axis (g : E ≃ₜ E) : Set E := toPhysical g '' fiber 1 2

def chamber (g : E ≃ₜ E) (i : Bool) (r : ℝ) : Set E := boxCell (toPhysical g) i r

def Fits (H g : E ≃ₜ E) (ε r : ℝ) : Prop :=
  ∀ i, diam (chamber g i r) < ε ∧ diam (H.symm '' chamber g i r) < ε

theorem axis_as_path (g : E ≃ₜ E) : axis g = (fun t => g.symm (top t)) '' Icc (1 : ℝ) 2 := by
  ext p
  constructor
  · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    obtain rfl := mem_singleton_iff.mp hv
    exact ⟨t,ht,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨((0,0),t),⟨mem_singleton _,ht⟩,rfl⟩

theorem axis_in_chamber (g : E ≃ₜ E) (i : Bool) {r : ℝ} (hr : 0 < r) : axis g ⊆ chamber g i r :=
  image_mono (fiber_in_cell i hr)

theorem chamber_compact (g : E ≃ₜ E) (i : Bool) (r : ℝ) : IsCompact (chamber g i r) :=
  (BingTransversePrismPair.cell_compact i r (1-r) (2+r)).image (toPhysical g).continuous

/-- Both budgets on this entire physical fiber give one positive width
which pays both budgets on both buffered cells for every thinner width. -/
theorem paid_widths (H g : E ≃ₜ E) {ε : ℝ}
    (cost : diam (axis g) < ε ∧ diam (H.symm '' axis g) < ε) :
    ∃ w > (0 : ℝ), w ≤ 1/4 ∧ ∀ r > (0 : ℝ), r < w → Fits H g ε r := by
  let G := toPhysical g
  obtain ⟨w,hw,thin⟩ := (buffered_box_budget_iff G H G.continuous (by norm_num : (1 : ℝ) ≤ 2)
    isOpen_univ (subset_univ _)).mp cost
  refine ⟨min w (1/4),lt_min hw (by norm_num),min_le_right _ _,?_⟩
  intro r hr hrw i
  obtain ⟨_,physical,inverse⟩ := thin r hr (hrw.trans_le (min_le_left _ _))
  have compact : IsCompact (G '' bufferedBox r 1 2) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image G.continuous
  have sub : chamber g i r ⊆ G '' bufferedBox r 1 2 := image_mono (cell_in_box i hr.le)
  exact ⟨(diam_mono sub compact.isBounded).trans_lt physical,
    (diam_mono (image_mono sub) (compact.image H.symm.continuous).isBounded).trans_lt inverse⟩

theorem axis_budget_iff (H g : E ≃ₜ E) (ε : ℝ) :
    diam (axis g) < ε ∧ diam (H.symm '' axis g) < ε ↔
      ∃ r ∈ Ioo (0 : ℝ) (1/4), Fits H g ε r := by
  constructor
  · intro cost
    obtain ⟨w,hw,quarter,good⟩ := paid_widths H g cost
    exact ⟨w/2,⟨half_pos hw,(half_lt_self hw).trans_le quarter⟩,good _ (half_pos hw) (half_lt_self hw)⟩
  · rintro ⟨r,hr,good⟩
    have lower := cell_diameter_floors H (axis_in_chamber g false hr.1) (chamber_compact g false r)
    exact ⟨lower.1.trans_lt (good false).1,lower.2.trans_lt (good false).2⟩

/-- Every chart with these true spherical boundaries gives two buffered
physical three-cells. Their entire old and new cuts and their moving
common face are obtained from the two horizontal sections of the tube. -/
theorem actual_sections {S T : Set E} {x y : E} {g : E ≃ₜ E}
    (frame : MarkedChart g S T x y) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1/4)) :
    ∃ f q : E → E, Sections S T x y (fun i => chamber g i r) f q := by
  obtain ⟨pl,src,tgt,hx,hy⟩ := frame
  let G := toPhysical g
  have chartPL : IsPLHomeomorphOn G univ univ := BingTransverseCube.coords_pl.trans pl.homeomorph_symm
  have levels {Z : Set E} (R : ℝ) (hZ : g '' Z = frontier (cube R))
      (window : BingTransverseCube.tube r ∩ coords ⁻¹' frontier (cube R) =
        BingTransverseCube.tube r ∩ BingTransverseCube.level R) :
      ∀ v ∈ bufferedBox r 1 2, G v ∈ Z ↔ v ∈ level R := by
    intro v hv
    have loc : coords v ∈ frontier (cube R) ↔ v ∈ level R :=
      ⟨fun h => (window.subset ⟨hv,h⟩).2,fun h => (window.symm.subset ⟨hv,h⟩).2⟩
    rw [← loc,← hZ]
    constructor
    · intro h
      exact ⟨G v,h,g.apply_symm_apply (coords v)⟩
    · rintro ⟨z,hz,eq⟩
      exact (g.symm_apply_eq.mpr eq.symm).symm ▸ hz
  have atOld : G (mark 1) = x := g.symm_apply_eq.mpr hx.symm
  have atNew : G (mark 2) = y := g.symm_apply_eq.mpr hy.symm
  rw [← atOld,← atNew]
  exact BingPhysicalTransversePair.transport_sections G chartPL hr.1
    (levels 1 src (BingTransverseCube.tube_frontier_one hr.1 hr.2))
    (levels 2 tgt (BingTransverseCube.tube_frontier_two hr.1 hr.2))

end RauzyN4.BingTransverseChannel
