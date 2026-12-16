import RauzyN4.BingCrossBoundaryRetiming
import RauzyN4.BingAffineAxisFrame
import RauzyN4.BingShortPhysicalCrossing
import RauzyN4.BingShortAffineSlices
import RauzyN4.BingLocalizedAxisCompression

noncomputable section
open Set Metric Topology Bornology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPaidCrossingCells

open BingRadialSuccessor (E A)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
open BingCrossBoundaryFirstStep (First)
open BingTransversePrismPair (Space mark cell disk level)
open BingTransverseFiberBudget (fiber bufferedBox)
open BingPhysicalTransversePair (boxCell Sections)
open BingShortAffineSlices (Height straighten graphDisk)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

def physical (Q : Space ≃ᵃ[ℝ] E) (a b : Height) : Space ≃ₜ E :=
  (straighten a b).trans (AffineEquiv.toContinuousAffineEquiv Q).toHomeomorph

/-- Both graphs are over the same whole half rectangle. The identical
coordinate system and the same first inverse are used at every width. -/
structure Paid (S T : Set E) (H : E ≃ₜ E) (x y : E) (ε : ℝ)
    (Q : Space ≃ᵃ[ℝ] E) (a b : Height) (U : Set E) (w : ℝ) : Prop where
  positive : 0 < w
  open_window : IsOpen U
  inside : U ⊆ euclideanInside
  segment_in : segment ℝ x y ⊆ U
  bounded : IsBounded U
  inverse_bounded : IsBounded (H.symm '' U)
  forward_cost : diam U < ε/4
  inverse_cost : diam (H.symm '' U) < ε/4
  axis : physical Q a b '' fiber 1 2 = segment ℝ x y
  old_mark : physical Q a b (mark 1) = x
  new_mark : physical Q a b (mark 2) = y
  uniform_width : ∀ r ∈ Ioo (0 : ℝ) w,
    let G := physical Q a b
    let q := (AffineEquiv.toContinuousAffineEquiv Q).toHomeomorph
    (∀ i, boxCell G i r ⊆ U) ∧
    (∀ i, S ∩ boxCell G i r = graphDisk q a i r ∧ T ∩ boxCell G i r = graphDisk q b i r) ∧
    (∀ i, S ∩ boxCell G i r = G '' disk i r 1 ∧ T ∩ boxCell G i r = G '' disk i r 2) ∧
    ∃ f inv : E → E, Sections S T x y (fun i => boxCell G i r) f inv

theorem physical_pl (Q : Space ≃ᵃ[ℝ] E) (a b : Height) :
    IsPLHomeomorphOn (physical Q a b) univ univ :=
  (BingShortAffineSlices.straighten_pl a b).trans (BingShortAffineSlices.affine_chart_pl Q)

private theorem complete_disk (G : Space ≃ₜ E) {S : Set E} (i : Bool) {r s : ℝ}
    (hs : s ∈ Icc (1-r) (2+r))
    (localLevel : ∀ z ∈ cell i r (1-r) (2+r), G z ∈ S ↔ z ∈ level s) :
    S ∩ boxCell G i r = G '' disk i r s := by
  rw [← BingTransversePrismPair.cell_inter_level i hs]
  ext x
  constructor
  · rintro ⟨hx,⟨p,hp,rfl⟩⟩
    exact ⟨p,⟨hp,(localLevel p hp).mp hx⟩,rfl⟩
  · rintro ⟨p,⟨hp,on⟩,rfl⟩
    exact ⟨(localLevel p hp).mpr on,mem_image_of_mem G hp⟩

private theorem thinner_boxes {V : Set Space} (hV : IsOpen V) (axis : fiber 1 2 ⊆ V) :
    ∃ w > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) w, bufferedBox r 1 2 ⊆ V := by
  obtain ⟨w,hw,inside⟩ := (BingTransverseFiberBudget.fiber_compact 1 2).exists_thickening_subset_open hV axis
  exact ⟨w,hw,fun r hr => (BingTransverseFiberBudget.buffered_box_subset_fiber_thickening
    (by norm_num : (1:ℝ) ≤ 2) hr.1.le hr.2).trans inside⟩

/-- The parameter change is supported in the chosen neighborhood of the whole
regular chord. It agrees pointwise on the old frontier. -/
theorem local_paid_retiming (Hbar : E ≃ₜ E) {D L N : Set E}
    (d : IsPLBall 3 D) (nested : D ⊆ interior L)
    (openN : IsOpen N) (Ninside : N ⊆ euclideanInside) {ε : ℝ} (hε : 0 < ε) {p x y : E}
    (hx : x ∈ frontier D) (hy : y ∈ frontier L) (different : x ≠ y)
    (small : segment ℝ x y ⊆ ball p (ε/16) ∩ N)
    (mid : openSegment ℝ x y ⊆ interior L \ D)
    (oldFlat : BingShortPhysicalCrossing.FlatEnd D x (y-x))
    (newFlat : BingShortPhysicalCrossing.FlatEnd L y (y-x)) :
    ∃ (h : E ≃ₜ E) (Q : Space ≃ᵃ[ℝ] E) (a b : Height) (U : Set E) (w : ℝ),
      IsPLHomeomorphOn h univ univ ∧ EqOn h id (frontier D ∪ Nᶜ) ∧ U ⊆ N ∧
        Paid (frontier D) (frontier L) (Hbar.trans h) x y ε Q a b U w := by
  classical
  let radius := ε/16
  have hr : 0 < radius := by dsimp [radius]; positivity
  obtain ⟨Q,qx,qy,_,_⟩ := BingAffineAxisFrame.exists_axis_frame different
  obtain ⟨r₁,h₁,n₁,hn₁,_,plane₁⟩ := oldFlat.neighborhood
  obtain ⟨r₂,h₂,n₂,hn₂,_,plane₂⟩ := newFlat.neighborhood
  have segInside := small.trans inter_subset_right
  obtain ⟨a,b,line,left,right,⟨V,opV,fiberV,flat⟩,w₀,hw₀,sections⟩ :=
    BingShortAffineSlices.sections_of_short_transverse_segment Q qx qy d.isPolyhedron.isClosed nested hx hy mid
      ⟨r₁,h₁,n₁,hn₁,plane₁⟩ ⟨r₂,h₂,n₂,hn₂,plane₂⟩ openN segInside
  let G := physical Q a b
  have axis : G '' fiber 1 2 = segment ℝ x y := line
  have hit (z : Space) (hz : z ∈ fiber 1 2) (old : G z ∈ frontier D) : z = (0,1) := by
    exact Prod.ext (show z.1 = 0 from hz.1) ((flat z (fiberV hz)).1.mp old)
  have axisFree : G '' fiber 1 2 ⊆ N \ (∅ : Set E) := by
    rw [axis,sdiff_empty]
    exact segInside
  obtain ⟨h,hpl,fixed,_,slim⟩ := BingLocalizedAxisCompression.exists_compressed_tube_axis_of_flat_germ
    G Hbar (physical_pl Q a b) isClosed_frontier openN isClosed_empty axisFree hit
    opV (fiberV (show (mark 1) ∈ fiber 1 2 from ⟨mem_singleton _,le_rfl,by norm_num [mark]⟩))
    (fun z hz hD => le_of_eq ((flat z hz).1.mp hD)) hr
  have support : EqOn h id (frontier D ∪ Nᶜ) := by
    intro z hz
    rcases hz with hold | hout
    · exact fixed (Or.inl (Or.inl hold))
    · exact fixed (Or.inr hout)
  let H₁ := Hbar.trans h
  have center : Hbar.symm (G (mark 1)) = Hbar.symm x :=
    congrArg Hbar.symm left
  have invSeg : H₁.symm '' segment ℝ x y ⊆ ball (Hbar.symm x) radius := by
    rw [← axis,← center]
    exact slim
  let U := (ball p radius ∩ H₁.symm ⁻¹' ball (Hbar.symm x) radius) ∩ N
  have openU : IsOpen U := (isOpen_ball.inter (isOpen_ball.preimage H₁.symm.continuous)).inter openN
  have inU : segment ℝ x y ⊆ U := by
    intro z hz
    exact ⟨⟨(small hz).1,invSeg (mem_image_of_mem H₁.symm hz)⟩,segInside hz⟩
  have pu : U ⊆ ball p radius := inter_subset_left.trans inter_subset_left
  have iu : H₁.symm '' U ⊆ ball (Hbar.symm x) radius := image_subset_iff.mpr (inter_subset_left.trans inter_subset_right)
  have bound : 2 * radius < ε/4 := by dsimp [radius]; linarith
  have openBoth := opV.inter (openU.preimage G.continuous)
  have axisBoth : fiber 1 2 ⊆ V ∩ G ⁻¹' U := subset_inter fiberV (image_subset_iff.mp (axis.subset.trans inU))
  obtain ⟨w₁,hw₁,narrow⟩ := thinner_boxes openBoth axisBoth
  let w := min w₀ w₁
  refine ⟨h,Q,a,b,U,w,hpl,support,inter_subset_right,⟨lt_min hw₀ hw₁,openU,inter_subset_right.trans Ninside,inU,
    isBounded_ball.subset pu,isBounded_ball.subset iu,
    ((diam_mono pu isBounded_ball).trans (diam_ball hr.le)).trans_lt bound,
    ((diam_mono iu isBounded_ball).trans (diam_ball hr.le)).trans_lt bound,axis,left,right,?_⟩⟩
  intro r hwidth
  have hr₀ := hwidth.2.trans_le (min_le_left w₀ w₁)
  have hr₁ := hwidth.2.trans_le (min_le_right w₀ w₁)
  obtain ⟨_,graphs,maps⟩ := sections r ⟨hwidth.1,hr₀⟩
  have model (i : Bool) := (BingPhysicalTransversePair.cell_in_box i hwidth.1.le).trans
    (narrow r ⟨hwidth.1,hr₁⟩)
  refine ⟨fun i => image_subset_iff.mpr ((model i).trans inter_subset_right),graphs,?_,maps⟩
  intro i
  exact ⟨complete_disk G i (s := 1) (by constructor <;> linarith [hwidth.1])
    (fun z hz => (flat _ (model i hz).1).1),
    complete_disk G i (s := 2) (by constructor <;> linarith [hwidth.1])
    (fun z hz => (flat _ (model i hz).1).2)⟩


/-- Local inverse agreement transfers the complete common-window estimates. -/
theorem Paid.congr_inverse {S T : Set E} {H J : E ≃ₜ E} {x y : E} {ε : ℝ}
    {Q : Space ≃ᵃ[ℝ] E} {a b : Height} {U : Set E} {w : ℝ}
    (P : Paid S T H x y ε Q a b U w) (agrees : EqOn J.symm H.symm U) :
    Paid S T J x y ε Q a b U w := by
  exact { P with
    inverse_bounded := agrees.image_eq.symm ▸ P.inverse_bounded
    inverse_cost := agrees.image_eq.symm ▸ P.inverse_cost }

/-- Jointly choose the first chart using the actual finite straight chord.
The old disk and the entire tile-wide radial estimate survive the final
supported retiming. Its inverse shortens the whole physical chord. -/
theorem cross_with_two_paid_cells {D₀ D L W : Set E}
    (d₀ : IsPLBall 3 D₀) (d : IsPLBall 3 D)
    (oldInside : D₀ ⊆ euclideanInside) (insideL : L ⊆ euclideanInside) (nested : D ⊆ interior L)
    (work : IsPLBall 3 W) (enclose : euclideanTile ⊆ interior W)
    (H : E ≃ₜ E) (root : H '' A = frontier D₀) {first tail ε : ℝ}
    (cost : diam W < first) (invCost : diam (H.symm '' W) < first) (htail : 0 < tail)
    (hε : 0 < ε) {p v x y : E} (hv : v ∈ A) (hx : x ∈ frontier D) (hy : y ∈ frontier L)
    (different : x ≠ y) (small : segment ℝ x y ⊆ ball p (ε/16) ∩ L)
    (mid : openSegment ℝ x y ⊆ interior L \ D)
    (oldFlat : BingShortPhysicalCrossing.FlatEnd D x (y-x))
    (newFlat : BingShortPhysicalCrossing.FlatEnd L y (y-x)) :
    ∃ (g : E ≃ₜ E) (Q : Space ≃ᵃ[ℝ] E) (a b : Height) (U : Set E) (w : ℝ),
      First D₀ D W H g first tail ∧ (H.trans g) v = x ∧
        Paid (frontier D) (frontier L) (H.trans g) x y ε Q a b U w := by
  have dIn := nested.trans (interior_subset.trans insideL)
  obtain ⟨g,firstStep,gv⟩ := BingCrossBoundaryFirstStep.marked_crossing
    d₀ d oldInside dIn work enclose H root cost invCost htail hv hx
  have restrict : segment ℝ x y ⊆ ball p (ε/16) ∩ euclideanInside :=
    fun z hz => ⟨(small hz).1,insideL (small hz).2⟩
  obtain ⟨h,Q,a,b,U,w,hpl,fixed,_,paid⟩ := local_paid_retiming (H.trans g) d nested
    euclideanInside_isOpen Subset.rfl hε hx hy different restrict mid oldFlat newFlat
  have sameD : EqOn h id (frontier D) := fixed.mono subset_union_left
  have away : EqOn h id euclideanInsideᶜ := fixed.mono subset_union_right
  refine ⟨g.trans h,Q,a,b,U,w,
    BingCrossBoundaryRetiming.retimed_first firstStep d work cost invCost hpl sameD away enclose,?_,paid⟩
  change h ((H.trans g) v) = x
  rw [gv,sameD hx]
  rfl

end RauzyN4.BingPaidCrossingCells
