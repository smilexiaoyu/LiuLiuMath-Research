import RauzyN4.RelativeAnnulusCutCore

/-!
The actual re-gluing interface of the constructed cut is exactly the
new boundary seam.  This pays the equality between the intersection
of the two three-dimensional carriers and the closed surface region
used by the annulus coordinates; no transversality or bicollar data
are added.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RelativeAnnulusCutIntersection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

private theorem closed_surface_boundary_empty
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsCombinatorialManifold 2 B) :
    (boundaryComplex 2 B).space = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨s, hs, _⟩ := (boundaryComplex 2 B).mem_space_iff.mp hx
  have hfaces : (boundaryComplex 2 B).faces = ∅ := by
    simpa only [boundaryComplex_eq_canonical] using hB.boundaryComplex_faces_eq_empty B
  rw [hfaces] at hs
  exact hs

/-- Equality of the literal gluing interface and the actual new
boundary of a constructed cut. -/
theorem actual_seam_eq
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    {P U : Set E} (C : RelativeAnnulusCutCore.Data N P U) :
    C.neighborhood.space ∩ C.remainder.space =
      closure ((boundaryComplex 3 C.neighborhood).space \ (boundaryComplex 3 N).space) := by
  letI : Finite C.neighborhood.faces := C.finite_neighborhood.to_subtype
  letI : Finite C.remainder.faces := C.finite_remainder.to_subtype
  letI : Finite C.boundaryTrace.faces := C.finite_boundaryTrace.to_subtype
  let B := boundaryComplex 3 C.neighborhood
  let D := boundaryComplex 3 N
  let Q := C.boundaryTrace
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 C.neighborhood).to_subtype
  letI : Finite D.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  have hB : IsCombinatorialManifold 2 B :=
    isCombinatorialManifold_boundaryComplex C.neighborhood C.neighborhood_manifold
  have hD : IsCombinatorialManifold 2 D := isCombinatorialManifold_boundaryComplex N hN
  have hWN : C.neighborhood.space ⊆ N.space := fun _ hx => (C.neighborhood_region hx).1
  have hQW : Q.space ⊆ C.neighborhood.space :=
    fun _ hx => (C.boundary_trace.symm.subset hx).1
  have hQD : Q.space ⊆ D.space := fun _ hx => (C.boundary_trace.symm.subset hx).2
  have hQB : Q.space ⊆ B.space := fun _ hx =>
    inter_boundaryComplex_space_subset_of_subset N C.neighborhood hN
      C.neighborhood_manifold hWN ⟨hQW hx, hQD hx⟩
  have hQbdB : Disjoint Q.space (boundaryComplex 2 B).space := by
    rw [closed_surface_boundary_empty B hB]
    exact disjoint_empty _
  have hQbdD : Disjoint Q.space (boundaryComplex 2 D).space := by
    rw [closed_surface_boundary_empty D hD]
    exact disjoint_empty _
  have hQBfront : Q.space ∩ closure (B.space \ Q.space) = (boundaryComplex 2 Q).space :=
    inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary B Q
      hB.isCombinatorialManifoldWithBoundary C.boundaryTrace_manifold hQB hQbdB
  have hQDfront : Q.space ∩ closure (D.space \ Q.space) = (boundaryComplex 2 Q).space :=
    inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary D Q
      hD.isCombinatorialManifoldWithBoundary C.boundaryTrace_manifold hQD hQbdD
  have hdiff : B.space \ Q.space = B.space \ D.space := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxQ⟩
      refine ⟨hxB, fun hxD => ?_⟩
      exact hxQ (C.boundary_trace.subset
        ⟨boundaryComplex_space_subset 3 C.neighborhood hxB, hxD⟩)
    · rintro x ⟨hxB, hxD⟩
      exact ⟨hxB, fun hxQ => hxD (hQD hxQ)⟩
  have hseamB : C.neighborhood.space ∩ C.remainder.space ⊆ B.space := by
    rw [C.remainder_space]
    exact inter_closure_sdiff_subset_boundaryComplex N C.neighborhood hN
      C.neighborhood_manifold hWN
  change C.neighborhood.space ∩ C.remainder.space = closure (B.space \ D.space)
  apply Subset.antisymm
  · rintro x ⟨hxW, hxR⟩
    have hxB := hseamB ⟨hxW, hxR⟩
    by_cases hxD : x ∈ D.space
    · have hxQ := C.boundary_trace.subset ⟨hxW, hxD⟩
      have hxold : x ∈ closure (D.space \ Q.space) :=
        C.old_boundary_cut.subset ⟨hxR, hxD⟩
      have hxBdQ := hQDfront.subset ⟨hxQ, hxold⟩
      have hxnew := (hQBfront.symm.subset hxBdQ).2
      rwa [hdiff] at hxnew
    · exact subset_closure ⟨hxB, hxD⟩
  · apply closure_minimal _ ((isPolyhedron_space C.neighborhood).isClosed.inter
      (isPolyhedron_space C.remainder).isClosed)
    rintro x ⟨hxB, hxD⟩
    have hxW := boundaryComplex_space_subset 3 C.neighborhood hxB
    refine ⟨hxW, ?_⟩
    by_contra hxR
    have hxnot : x ∉ closure (N.space \ C.neighborhood.space) := by
      rwa [← C.remainder_space]
    have hnhds : C.neighborhood.space ∈ 𝓝[N.space] x := by
      have hO := isClosed_closure.isOpen_compl.mem_nhds hxnot
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with y hyN hyO
      by_contra hyW
      exact hyO (subset_closure ⟨hyN, hyW⟩)
    exact hxD ((mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N C.neighborhood hN
      C.neighborhood_manifold hWN hxW hnhds).mp hxB)

end RauzyN4.RelativeAnnulusCutIntersection
