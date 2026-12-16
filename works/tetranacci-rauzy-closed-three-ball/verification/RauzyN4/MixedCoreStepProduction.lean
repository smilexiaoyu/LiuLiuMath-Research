import RauzyN4.MixedCoreDiskGeometry

/-! Actual component surgery in a possibly disconnected whole core.

The selected component is produced from the old whole-boundary component.
The entire untouched remainder is constructed and retained in the next
literal carrier. Exterior thickening is performed in U minus that remainder.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MixedCoreStepProduction

open MixedCoreGoal MixedCoreDiskGeometry
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

/-- An actual proper disk in the whole core produces one actual mixed step.
Its connected owner is derived, and both pieces of a separating cut remain. -/
theorem exists_inner_step_of_disk
    (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3) (C : MultiCoreIn U)
    (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
    (D : Set E) (r : (Fin 3 → ℝ) → E)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDC : D ⊆ C.carrier)
    (hDfront : D ∩ frontier C.carrier = r '' stdSimplexBoundary 2)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 C.complex) c).space)
    (hnon : ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic) :
    ∃ T : MultiCoreIn U, ActualComponentMixedStep T C := by
  obtain ⟨a, cA, hcomponent, hSA⟩ := exists_boundary_component_owner C.complex c
  let A := connectedComponentComplex C.complex a
  letI : Finite A.faces := (connectedComponentComplex_faces_finite C.complex a).to_subtype
  have hA : IsCombinatorialManifoldWithBoundary 3 A := C.manifold.connectedComponentComplex a
  have hAc : IsConnected A.space := isConnected_connectedComponentComplex_space C.complex a
  have hAU : A.space ⊆ U := (ActualCoreComponents.component_subset C.complex a).trans C.inside
  obtain ⟨hboundaryA, hnonA⟩ := essential_rim_transport hcomponent.symm hboundary hnon
  have hDball : IsPLBall 2 D := ⟨r, hr⟩
  obtain ⟨y, hy⟩ := rim_nonempty r
  have hDA : D ⊆ A.space := connected_subset_component_of_meets
    C.complex a hDball.isConnected hDC
      ⟨y, (hDfront.symm.subset hy).1, hSA (hboundary hy)⟩
  have hDfrontA : D ∩ frontier A.space = r '' stdSimplexBoundary 2 := by
    have heq : D ∩ frontier A.space = D ∩ frontier C.carrier := by
      rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim A hA,
        ActualCoreComponents.boundary_component_space,
        ← frontier_space_eq_boundaryComplex_space_of_finrank hdim C.complex C.manifold]
      apply Subset.antisymm
      · exact fun _ hx => ⟨hx.1, hx.2.1⟩
      · exact fun _ hx => ⟨hx.1, hx.2, hDA hx.1⟩
    exact heq.trans hDfront
  obtain ⟨B, hBfin, hB, hBspace, hcover, hdis, _hBboundary, _hboundaryOld, _he⟩ :=
    ActualComponentRemainder.exists_actual_remainder C.complex C.manifold a
  letI : Finite B.faces := hBfin.to_subtype
  obtain ⟨d, hsep, hnsep⟩ := HandleReconstructionCertified.actual_interior_compression_with_reconstruction
    A hA hAc hdim cA D U r hr hDA hDfrontA hboundaryA hU hAU
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  have hcutdis : Disjoint d.cut.space B.space := hdis.mono d.cut_in_core Subset.rfl
  obtain ⟨L, hLfin, hL, hLspace, _hLboundary⟩ :=
    d.manifold.exists_space_disjoint_union d.cut B hB hcutdis
  have hBU : B.space ⊆ U := (hBspace.subset.trans sdiff_subset).trans C.inside
  let T : MultiCoreIn U := {
    complex := L
    finite_faces := hLfin
    manifold := hL
    inside := by rw [hLspace]; exact union_subset d.cut_in_open hBU }
  refine ⟨T, a, B, hBfin, hB, hBspace, cA, D, r, hr, hboundaryA, hnonA, Or.inl ?_⟩
  exact ⟨hDA, hDfrontA, d, hsep, hnsep, hLspace⟩

/-- A clean disk avoids the whole old core.  Thickening in U minus the
complete remainder therefore cannot collide with an untouched sibling. -/
theorem exists_outer_step_of_disk
    (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3) (C : MultiCoreIn U)
    (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
    (D : Set E) (r : (Fin 3 → ℝ) → E)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDC : D ∩ C.carrier = r '' stdSimplexBoundary 2) (hDU : D ⊆ U)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 C.complex) c).space)
    (hnon : ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic) :
    ∃ T : MultiCoreIn U, ActualComponentMixedStep T C := by
  obtain ⟨a, cA, hcomponent, hSA⟩ := exists_boundary_component_owner C.complex c
  let A := connectedComponentComplex C.complex a
  letI : Finite A.faces := (connectedComponentComplex_faces_finite C.complex a).to_subtype
  have hA : IsCombinatorialManifoldWithBoundary 3 A := C.manifold.connectedComponentComplex a
  have hAc : IsConnected A.space := isConnected_connectedComponentComplex_space C.complex a
  have hAC : A.space ⊆ C.carrier := ActualCoreComponents.component_subset C.complex a
  obtain ⟨hboundaryA, hnonA⟩ := essential_rim_transport hcomponent.symm hboundary hnon
  obtain ⟨B, hBfin, hB, hBspace, hcover, hdis, _hBboundary, _hboundaryOld, _he⟩ :=
    ActualComponentRemainder.exists_actual_remainder C.complex C.manifold a
  letI : Finite B.faces := hBfin.to_subtype
  have hDA : D ∩ A.space = r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · exact fun _ hx => hDC.subset ⟨hx.1, hAC hx.2⟩
    · exact fun _ hx => ⟨(hDC.symm.subset hx).1, hSA (hboundary hx)⟩
  have hDB : Disjoint D B.space := by
    apply disjoint_left.mpr
    intro x hxD hxB
    have hxrim := hDC.subset ⟨hxD, (hBspace.subset hxB).1⟩
    exact (hBspace.subset hxB).2 (hSA (hboundary hxrim))
  have hU' : IsOpen (U \ B.space) := hU.sdiff (isPolyhedron_space B).isClosed
  have hDU' : D ⊆ U \ B.space := fun x hx => ⟨hDU hx, disjoint_left.mp hDB hx⟩
  have hAU' : A.space ⊆ U \ B.space := fun x hx =>
    ⟨C.inside (hAC hx), disjoint_left.mp hdis hx⟩
  obtain ⟨d⟩ := ExteriorHandleCertified.actual_exterior_handle
    A hA hAc hdim cA D (U \ B.space) r hr hDA hboundaryA hU' hDU' hAU'
  letI : Finite d.complex.faces := d.finite_faces.to_subtype
  have hnewdis : Disjoint d.complex.space B.space := by
    apply disjoint_left.mpr
    intro x hx hxB
    exact (d.union_inside (d.union_eq.subset hx)).2 hxB
  obtain ⟨L, hLfin, hL, hLspace, _hLboundary⟩ :=
    d.manifold.exists_space_disjoint_union d.complex B hB hnewdis
  have hnewU : d.complex.space ⊆ U := fun x hx => (d.union_inside (d.union_eq.subset hx)).1
  have hBU : B.space ⊆ U := (hBspace.subset.trans sdiff_subset).trans C.inside
  let T : MultiCoreIn U := {
    complex := L
    finite_faces := hLfin
    manifold := hL
    inside := by rw [hLspace]; exact union_subset hnewU hBU }
  refine ⟨T, a, B, hBfin, hB, hBspace, cA, D, r, hr, hboundaryA, hnonA, Or.inr ?_⟩
  exact ⟨hDC, hDU, d, hLspace⟩

/-- Failure of either literal boundary map internally produces one of the
two genuine steps.  There is no caller-supplied disk-selection premise. -/
theorem exists_step_of_not_biincompressible
    (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3) (C : MultiCoreIn U)
    (hnot : ¬ BiIncompressible hdim C) :
    ∃ T : MultiCoreIn U, ActualComponentMixedStep T C := by
  by_cases hi : InnerIncompressible C
  · have ho : ¬ OuterIncompressible hdim C := fun ho => hnot ⟨hi, ho⟩
    unfold OuterIncompressible at ho
    push_neg at ho
    obtain ⟨c, x, hnotinj⟩ := ho
    have hkernel : ∃ g : FundamentalGroup
        (connectedComponentComplex (boundaryComplex 3 C.complex) c).space x,
        g ≠ 1 ∧ FundamentalGroup.map
          (ExteriorBoundaryInjectivity.boundaryComponentExteriorInclusion
            C.complex C.manifold hdim U C.inside c) x g = 1 := by
      by_contra hn
      apply hnotinj
      apply (injective_iff_map_eq_one _).mpr
      intro g hg
      by_contra hne
      exact hn ⟨g, hne, hg⟩
    obtain ⟨g, hg, hnull⟩ := hkernel
    obtain ⟨D, r, hr, hDC, hDU, hboundary, hnon⟩ :=
      whole_core_exterior_disk_of_nontrivial_kernel U hU hdim C c x g hg hnull
    exact exists_outer_step_of_disk hU hdim C c D r hr hDC hDU hboundary hnon
  · unfold InnerIncompressible at hi
    push_neg at hi
    obtain ⟨c, x, hnotinj⟩ := hi
    obtain ⟨D, r, hr, hDC, hDfront, hboundary, hnon⟩ :=
      EssentialDiskBridge.exists_essential_proper_disk_of_noninjective
        C.complex C.manifold hdim c x hnotinj
    exact exists_inner_step_of_disk hU hdim C c D r hr hDC hDfront hboundary hnon

end RauzyN4.MixedCoreStepProduction
