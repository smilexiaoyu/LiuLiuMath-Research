import RauzyN4.BingActualSharedFace
import DifferentialGeometry.Topology.PiecewiseLinear.CircleParametrization

/-! A patch map which fixes every internal frontier and the exterior cannot
carry a connected set disjointly away from itself using several disjoint
patch interiors. The statement applies to relative interiors on the shared
face, and to ordinary ambient patches for the whole terminal. -/
noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingFixedPatchObstruction

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart (Chart Candidate terminal)
open BingSharedFaceCandidates (rimRoot firstBudget)
open BingSharedFacePhysical (face)
open BingActualSharedFace (LinkedFace)
open BingOriginalDenseMarks BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2700000

def advanceMap (H₁ H₂ : E ≃ₜ E) (x : E) : E := H₂ (H₁.symm x)

/-- The frame condition requires each relative patch frontier to be fixed
pointwise. A common nonidentity map on an overlap need not have this property. -/
structure FixedFrame {ι : Type*} (W : Set E) (P : ι → Set E) (f : E → E) : Prop where
  contained : ∀ i, P i ⊆ W
  compact : ∀ i, IsCompact (P i)
  separated : Pairwise fun i j => Disjoint
    (interior ((Subtype.val : W → E) ⁻¹' P i)) (interior ((Subtype.val : W → E) ⁻¹' P j))
  frontier_fixed : ∀ i (x : W), x ∈ frontier ((Subtype.val : W → E) ⁻¹' P i) → f x = x
  exterior_fixed : EqOn f id (W \ ⋃ i, P i)
  preserved : ∀ i, MapsTo f (P i) (P i)

/-- Connectedness forces one patch to contain the entire moving carrier
and its image. No bound on the number of patches is needed. -/
theorem single_patch_of_disjoint_image {ι : Type*} {W J L : Set E} {P : ι → Set E} {f : E → E}
    (frame : FixedFrame W P f) (hJ : IsConnected J) (hJW : J ⊆ W)
    (hdis : Disjoint J L) (him : f '' J = L) : ∃ i, J ∪ L ⊆ P i := by
  classical
  let _ : ConnectedSpace ↥J := Subtype.connectedSpace hJ
  let incl : J → W := Set.inclusion hJW
  have hc : Continuous incl := continuous_subtype_val.subtype_mk _
  let V (i : ι) : Set J := incl ⁻¹' interior ((Subtype.val : W → E) ⁻¹' P i)
  have openV (i : ι) : IsOpen (V i) := isOpen_interior.preimage hc
  have disV {i j : ι} (h : i ≠ j) : Disjoint (V i) (V j) :=
    (frame.separated h).preimage incl
  have cover (z : J) : ∃ i, z ∈ V i := by
    have moved : f z.val ≠ z.val := fun eq =>
      Set.disjoint_left.mp hdis z.property (eq ▸ him.subset (mem_image_of_mem f z.property))
    by_contra miss
    by_cases hp : z.val ∈ ⋃ i, P i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      have hbi : incl z ∈ frontier ((Subtype.val : W → E) ⁻¹' P i) :=
        ⟨subset_closure hi,fun h => miss ⟨i,h⟩⟩
      exact moved (frame.frontier_fixed i (incl z) hbi)
    · exact moved (frame.exterior_fixed ⟨hJW z.property,hp⟩)
  obtain ⟨z,hz⟩ := hJ.nonempty
  obtain ⟨i,hi⟩ := cover ⟨z,hz⟩
  have eqC : (V i)ᶜ = ⋃ j : {j : ι // j ≠ i}, V j.val := by
    ext x
    constructor
    · intro hn
      obtain ⟨j,hj⟩ := cover x
      exact mem_iUnion.mpr ⟨⟨j,fun eq => hn (eq ▸ hj)⟩,hj⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact fun hx => Set.disjoint_left.mp (disV j.property) hj hx
  have closedV : IsClosed (V i) := isOpen_compl_iff.mp (eqC ▸ isOpen_iUnion (fun j => openV j.val))
  have all := (show IsClopen (V i) from ⟨closedV,openV i⟩).eq_univ ⟨⟨z,hz⟩,hi⟩
  have inOne : J ⊆ P i := by
    intro x hx
    have hv : (⟨x,hx⟩ : J) ∈ V i := all.symm.subset (mem_univ _)
    have hv' : incl ⟨x,hx⟩ ∈ interior ((Subtype.val : W → E) ⁻¹' P i) := hv
    exact (show incl ⟨x,hx⟩ ∈ (Subtype.val : W → E) ⁻¹' P i from interior_subset hv')
  refine ⟨i,union_subset inOne ?_⟩
  rw [← him]
  exact fun _ ⟨x,hx,eq⟩ => eq ▸ frame.preserved i (inOne hx)

section Linked

variable {T : ℕ → Set E} {H₀ : Chart (T 0)} {C : Bool → Set E}
    {c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ}
    {m₀ : BoundaryMatching C (T 0) (T c₀.next.index)} {l outer : ℕ}
    {m₁ : BoundaryMatching C (T c₀.next.index) (T l)}
    {c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ}

/-- All points of the middle rim have precisely their initial inverse labels. -/
theorem linked_rim_pullback (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer) :
    c₀.next.chart.map.symm '' (T c₀.next.index ∩ face C) = H₀.map.symm '' (T 0 ∩ face C) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨j,rfl⟩ := link.middle_range.symm.subset hx
    exact ⟨j.val,j.property,(link.full_labels j).2.2.1.symm⟩
  · rintro ⟨x,hx,rfl⟩
    let j : ↥(T 0 ∩ face C) := ⟨x,hx⟩
    exact ⟨c₀.next.label j,link.middle_range.subset (mem_range_self j),(link.full_labels j).2.2.1⟩

/-- The one patch on the actual physical face must contain both full rims.
Its inverse mesh is bounded below by the initial inverse rim diameter. -/
theorem linked_rim_one_patch (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer)
    {ι : Type*} {P : ι → Set E}
    (frame : FixedFrame (face C) P (advanceMap c₀.next.chart.map c₁.next.chart.map)) :
    let J := T c₀.next.index ∩ face C
    let L := T l ∩ face C
    ∃ i, J ∪ L ⊆ P i ∧ 0 < diam J ∧ diam J ≤ diam (P i) ∧
      0 < diam (H₀.map.symm '' (T 0 ∩ face C)) ∧
      diam (H₀.map.symm '' (T 0 ∩ face C)) ≤ diam (c₀.next.chart.map.symm '' P i) := by
  dsimp only
  let J := T c₀.next.index ∩ face C
  have him : advanceMap c₀.next.chart.map c₁.next.chart.map '' J = T l ∩ face C :=
    (show EqOn (advanceMap c₀.next.chart.map c₁.next.chart.map) (m₁.boundary false) J from
      fun _ hx => link.second_face _ hx.2).image_eq.trans (link.physical.rim_image false)
  obtain ⟨i,hi⟩ := single_patch_of_disjoint_image frame link.physical.source_circle.isConnected
    inter_subset_right link.physical.disjoint_rims him
  have hJ : J ⊆ P i := subset_union_left.trans hi
  have hnt : J.Nontrivial := exists_ne_mem_of_isPLSphere_one link.physical.source_circle
  have hcmp : IsCompact J := link.physical.source_circle.isPolyhedron.isCompact
  have hpos := Metric.diam_pos hnt hcmp.isBounded
  have invPos := Metric.diam_pos (hnt.image c₀.next.chart.map.symm.injective)
    (hcmp.image c₀.next.chart.map.symm.continuous).isBounded
  have invBound := Metric.diam_mono (image_mono (f := c₀.next.chart.map.symm) hJ)
    ((frame.compact i).image c₀.next.chart.map.symm.continuous).isBounded
  have eq := linked_rim_pullback link
  change c₀.next.chart.map.symm '' J = _ at eq
  rw [eq] at invPos invBound
  exact ⟨i,hi,hpos,Metric.diam_mono hJ (frame.compact i).isBounded,invPos,invBound⟩

/-- The positive thresholds are chosen from the actual two chart images
before the patch family. Either strict whole-family bound is impossible. -/
theorem linked_rim_excludes_small_frames (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer)
    {ι : Type*} :
    let J := T c₀.next.index ∩ face C
    let J₀ := T 0 ∩ face C
    0 < diam J ∧ 0 < diam (H₀.map.symm '' J₀) ∧
      ¬ ∃ P : ι → Set E, FixedFrame (face C) P (advanceMap c₀.next.chart.map c₁.next.chart.map) ∧
        ((∀ i, diam (P i) < diam J) ∨ (∀ i, diam (c₀.next.chart.map.symm '' P i) < diam (H₀.map.symm '' J₀))) := by
  dsimp only
  have nt := exists_ne_mem_of_isPLSphere_one link.physical.source_circle
  have nt₀ : (T 0 ∩ face C).Nontrivial := exists_ne_mem_of_isPLSphere_one link.physical.initial_circle
  refine ⟨Metric.diam_pos nt link.physical.source_circle.isPolyhedron.isCompact.isBounded,
    Metric.diam_pos (nt₀.image H₀.map.symm.injective)
      (link.physical.initial_circle.isPolyhedron.isCompact.image H₀.map.symm.continuous).isBounded,?_⟩
  rintro ⟨P,frame,small⟩
  obtain ⟨i,_,_,phys,_,inv⟩ := linked_rim_one_patch link frame
  exact small.elim (fun h => (h i).not_ge phys) (fun h => (h i).not_ge inv)

end Linked

/-- For the actual entire terminal, disjointness holds by protection of the
earlier stage. The inverse image under the precise middle chart is the
unit sphere. Every fixed-frame refinement therefore has inverse mesh at
least two, even when the number of patches is unbounded. -/
theorem actual_terminal_one_patch {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {H₀ : Chart (terminal s 0)} {C : Bool → Set E}
    {c₀ : Candidate (rimRoot (terminal s) H₀ C) (firstBudget H₀.map) euclideanInsideᶜ}
    {m₀ : BoundaryMatching C (terminal s 0) (terminal s c₀.next.index)} {l outer : ℕ}
    {m₁ : BoundaryMatching C (terminal s c₀.next.index) (terminal s l)}
    {c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ}
    (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer) {ι : Type*} {P : ι → Set E}
    (frame : FixedFrame univ P (advanceMap c₀.next.chart.map c₁.next.chart.map)) :
    ∃ i, terminal s c₀.next.index ∪ terminal s l ⊆ P i ∧
      2 ≤ diam (c₀.next.chart.map.symm '' P i) ∧
      dist (mark 0 : E) (mark 1 : E) - 2 * b c₀.next.index < diam (P i) := by
  let k := c₀.next.index
  let H := c₀.next.chart.map
  let G := c₁.next.chart.map
  have oldSphere : H '' A = terminal s k := c₀.next.chart.image
  have newSphere : G '' A = terminal s l :=
    c₁.next.chart.image.trans (congrArg (terminal s) link.second_index)
  have pull : H.symm '' terminal s k = A := by
    rw [← oldSphere,BingPhysicalCellTransport.cancel_image]
  have imageNext : advanceMap H G '' terminal s k = terminal s l := by
    change (G ∘ H.symm) '' terminal s k = _
    rw [Set.image_comp,pull,newSphere]
  have later : k < l := c₁.later.trans_eq link.second_index
  have ord := BingPrepaidRayHistory.ordered_inside_prepaid_sets ha s
  have disj : Disjoint (terminal s k) (terminal s l) := Set.disjoint_left.mpr fun _ hx hy =>
    (ord.separates l).right_subset_compl (ord.earlier_in_protection k l later hx) hy
  obtain ⟨i,hi⟩ := single_patch_of_disjoint_image frame (s k).selected.chosen.stage.isPLSphere.isConnected
    (subset_univ _) disj imageNext
  have hsub : terminal s k ⊆ P i := subset_union_left.trans hi
  have hiBound := Metric.diam_mono (image_mono (f := H.symm) hsub)
    ((frame.compact i).image H.symm.continuous).isBounded
  rw [pull] at hiBound
  have dA : diam A = 2 := by
    change diam (sphere (0 : E) 1) = 2
    rw [Metric.diam_sphere_eq 0 (by norm_num : 0 ≤ (1 : ℝ)),mul_one]
  obtain ⟨x,hx,dx⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s k H oldSphere
    (mark 0) (mark 0).property
  obtain ⟨y,hy,dy⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s k H oldSphere
    (mark 1) (mark 1).property
  have across := dist_le_diam_of_mem (frame.compact i).isBounded
    (hsub (oldSphere.subset (mem_image_of_mem H hx))) (hsub (oldSphere.subset (mem_image_of_mem H hy)))
  refine ⟨i,hi,dA ▸ hiBound,?_⟩
  have first := dist_triangle (mark 0 : E) (H x) (mark 1 : E)
  rw [dist_comm (mark 0 : E) (H x)] at first
  linarith [dist_triangle (H x) (H y) (mark 1 : E)]

/-- No number of compact, invariant, fixed-frame patches with inverse
mesh strictly below two can realize the actual second advance. -/
theorem actual_terminal_excludes_subtwo_frames {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {H₀ : Chart (terminal s 0)} {C : Bool → Set E}
    {c₀ : Candidate (rimRoot (terminal s) H₀ C) (firstBudget H₀.map) euclideanInsideᶜ}
    {m₀ : BoundaryMatching C (terminal s 0) (terminal s c₀.next.index)} {l outer : ℕ}
    {m₁ : BoundaryMatching C (terminal s c₀.next.index) (terminal s l)}
    {c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ}
    (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer) {ι : Type*} :
    ¬ ∃ P : ι → Set E, FixedFrame univ P (advanceMap c₀.next.chart.map c₁.next.chart.map) ∧
      ∀ i, diam (c₀.next.chart.map.symm '' P i) < 2 := by
  rintro ⟨P,frame,mesh⟩
  obtain ⟨i,_,floor,_⟩ := actual_terminal_one_patch ha s link frame
  exact (mesh i).not_ge floor

end RauzyN4.BingFixedPatchObstruction
