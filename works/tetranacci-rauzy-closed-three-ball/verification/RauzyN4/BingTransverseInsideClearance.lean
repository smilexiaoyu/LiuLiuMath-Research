import RauzyN4.BingTransverseChannel
import RauzyN4.BingNestedTerminalFlags
import RauzyN4.BingInheritedChart

noncomputable section
open Set Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingTransverseInsideClearance

open BingRadialSuccessor (E S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (terminal)
open BingTransverseCube (cube top)
open BingTransverseFiberBudget (fiber fiber_compact buffered_box_subset_fiber_thickening)
open BingTransverseChannel (MarkedChart axis chamber toPhysical Fits)
open BingPhysicalTransversePair (Sections)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem filled_image {D : Set E} {R : ℝ} (g : E ≃ₜ E)
    (hD : IsPLBall 3 D) (fr : g '' frontier D = frontier (cube R)) :
    g '' D = cube R := by
  have hi : (interior (g '' D)).Nonempty := by
    rw [← g.image_interior]
    exact hD.interior_nonempty.image g
  exact DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
    (hD.isPolyhedron.isCompact.image g.continuous) hi (BingTransverseCube.poly R).convex
    (BingTransverseCube.poly R).isClosed ((g.image_frontier D).symm.trans fr)

/-- A marked chart recovers the filled target from its actual frontier.
Its entire physical axis belongs to that solid and hence to the actual inside. -/
theorem actual_axis_in_filled_target {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {k l : ℕ} {x y : E} {g : E ≃ₜ E}
    (frame : MarkedChart g (terminal s k) (terminal s l) x y) :
    ∃ D : Set E, IsPLBall 3 D ∧ frontier D = terminal s l ∧
      g '' D = cube 2 ∧ axis g ⊆ D ∧ D ⊆ euclideanInside := by
  obtain ⟨D,hD,fr,inside,_⟩ := BingNestedTerminalFlags.actual_inside_filled_terminals ha s
  change ∀ n, frontier (D n) = terminal s n at fr
  have hsolid : g '' D l = cube 2 := filled_image g (hD l) (by
    rw [fr l]
    exact frame.2.2.1)
  refine ⟨D l,hD l,fr l,hsolid,?_,inside l⟩
  rw [BingTransverseChannel.axis_as_path]
  rintro _ ⟨t,ht,rfl⟩
  have htpos : 0 ≤ t := by linarith [ht.1]
  have htop : top t ∈ cube 2 := by
    apply BingTransverseCube.coords_mem_cube_iff.mpr
    change ‖((0 : ℝ × ℝ), t)‖ ≤ (2 : ℝ)
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_nonneg htpos]
    exact max_le (by norm_num) ht.2
  obtain ⟨z,hz,eq⟩ := hsolid.symm.subset htop
  change g.symm (top t) ∈ D l
  rwa [g.symm_apply_eq.mpr eq.symm]

/-- A single positive physical margin works on both closed chambers at every
smaller positive width, for any open set containing the compact channel axis. -/
theorem chamber_clearance {U : Set E} (hU : IsOpen U) (g : E ≃ₜ E) (hin : axis g ⊆ U) :
    ∃ w > (0 : ℝ), ∃ d > (0 : ℝ), ∀ r > (0 : ℝ), r < w →
      cthickening d (⋃ i : Bool, chamber g i r) ⊆ U := by
  let G := toPhysical g
  have hline : fiber 1 2 ⊆ G ⁻¹' U := fun z hz => hin (mem_image_of_mem G hz)
  obtain ⟨w,hw,hmodel⟩ := (fiber_compact 1 2).exists_cthickening_subset_open
    (hU.preimage G.continuous) hline
  let K := G '' cthickening w (fiber 1 2)
  have hK : IsCompact K := ((fiber_compact 1 2).cthickening (r := w)).image G.continuous
  have hKU : K ⊆ U := image_subset_iff.mpr hmodel
  obtain ⟨d,hd,buffer⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨w,hw,d,hd,?_⟩
  intro r hr hrw
  apply (cthickening_subset_of_subset d _).trans buffer
  apply iUnion_subset
  intro i
  apply image_mono
  exact (BingPhysicalTransversePair.cell_in_box i hr.le).trans
    ((buffered_box_subset_fiber_thickening (by norm_num : (1:ℝ) ≤ 2) hr.le hrw).trans
      (thickening_subset_cthickening w _))

/-- Both diameter tests, both complete proper sections, and a uniform positive
physical exterior clearance hold at every sufficiently small positive width. -/
theorem actual_paid_inside_sections {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {k l : ℕ} {x y : E} {g : E ≃ₜ E}
    (frame : MarkedChart g (terminal s k) (terminal s l) x y) (H : E ≃ₜ E) {ε : ℝ}
    (cost : diam (axis g) < ε ∧ diam (H.symm '' axis g) < ε) :
    ∃ w > (0 : ℝ), w ≤ 1/4 ∧ ∃ d > (0 : ℝ), ∀ r > (0 : ℝ), r < w →
      cthickening d (⋃ i : Bool, chamber g i r) ⊆ euclideanInside ∧ Fits H g ε r ∧
      ∃ f q : E → E, Sections (terminal s k) (terminal s l) x y (fun i => chamber g i r) f q := by
  obtain ⟨_,_,_,_,axisD,Din⟩ := actual_axis_in_filled_target ha s frame
  obtain ⟨v,hv,d,hd,safe⟩ := chamber_clearance euclideanInside_isOpen g (axisD.trans Din)
  obtain ⟨u,hu,hquarter,paid⟩ := BingTransverseChannel.paid_widths H g cost
  refine ⟨min u v,lt_min hu hv,(min_le_left _ _).trans hquarter,d,hd,?_⟩
  intro r hr hrw
  have ru := hrw.trans_le (min_le_left u v)
  have rv := hrw.trans_le (min_le_right u v)
  exact ⟨safe r hr rv,paid r hr ru,
    BingTransverseChannel.actual_sections frame ⟨hr,ru.trans_le hquarter⟩⟩

end RauzyN4.BingTransverseInsideClearance
