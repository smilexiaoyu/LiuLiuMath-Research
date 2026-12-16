import RauzyN4.DisjointCoreComplexity

/-! Produce the entire untouched remainder of a finite actual core.

Removing one actual connected component leaves a finite PL three-manifold.
Every other component is retained with exactly the same carrier.  The result
includes the complete old-boundary partition and intrinsic cost identity.
No component complement, boundary partition, or numerical identity is input.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualComponentRemainder

open ActualBoundaryComplexityGoal ActualBoundaryComplexity
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every unselected component survives literally, including the possibility
that the remainder is empty.  No connectedness assumption is imposed on K. -/
theorem exists_actual_remainder
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (a : ConnectedComponents K.space) :
    ∃ B : Geometry.SimplicialComplex ℝ E, B.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 B ∧
      B.space = K.space \ (connectedComponentComplex K a).space ∧
      K.space = (connectedComponentComplex K a).space ∪ B.space ∧
      Disjoint (connectedComponentComplex K a).space B.space ∧
      (boundaryComplex 3 B).space =
        (boundaryComplex 3 K).space \ (connectedComponentComplex K a).space ∧
      (boundaryComplex 3 K).space =
        (boundaryComplex 3 (connectedComponentComplex K a)).space ∪
          (boundaryComplex 3 B).space ∧
      ∃ e : {c : ConnectedComponents K.space // c ≠ a} ≃ ConnectedComponents B.space,
        ∀ c, (connectedComponentComplex B (e c)).space =
          (connectedComponentComplex K c).space := by
  letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  letI : Fintype (ConnectedComponents K.space) := Fintype.ofFinite _
  letI (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  let J := {c : ConnectedComponents K.space // c ≠ a}
  let P : J → Set E := fun c => (connectedComponentComplex K c).space
  have hpoly : IsPolyhedron (K.space \ (connectedComponentComplex K a).space) := by
    rw [← iUnion_other_components K a]
    exact IsPolyhedron.iUnion fun c : J => isPolyhedron_space (connectedComponentComplex K c)
  obtain ⟨B, hBfin, hBspace⟩ := hpoly.exists_simplicialComplex
  letI : Finite B.faces := hBfin.to_subtype
  letI (c : ConnectedComponents B.space) : Finite (connectedComponentComplex B c).faces :=
    (connectedComponentComplex_faces_finite B c).to_subtype
  obtain ⟨e, he⟩ := exists_component_equiv_of_disjoint_connected_cover B P
    (fun c => isPolyhedron_space (connectedComponentComplex K c))
    (fun c => isConnected_connectedComponentComplex_space K c)
    (fun c d hcd => pairwise_disjoint_connectedComponentComplex_space K
      (fun h => hcd (Subtype.ext h)))
    ((iUnion_other_components K a).trans hBspace.symm)
  have hid (c : J) : IsPLHomeomorphOn (id : E → E)
      (connectedComponentComplex K c).space (connectedComponentComplex B (e c)).space := by
    rw [he c]
    exact (isPolyhedron_space (connectedComponentComplex K c)).isPLHomeomorphOn_id
  have hcc (c : J) : IsCombinatorialManifoldWithBoundary 3
      (connectedComponentComplex B (e c)) :=
    (hK.connectedComponentComplex c).of_isPLHomeomorphOn (hid c)
  have hB : IsCombinatorialManifoldWithBoundary 3 B := by
    intro v hv
    have hvB : v ∈ B.space := B.subset_space hv (Finset.mem_singleton_self v)
    let p : B.space := ⟨v, hvB⟩
    have hc : IsCombinatorialManifoldWithBoundary 3
        (connectedComponentComplex B (ConnectedComponents.mk p)) := by
      simpa only [e.apply_symm_apply] using hcc (e.symm (ConnectedComponents.mk p))
    rw [connectedComponentComplex_mk] at hc
    have hvc : v ∈ connectedComponentIn B.space v := mem_connectedComponentIn hvB
    have hvC : {v} ∈ (restrict B (connectedComponentIn B.space v)).faces := by
      refine ⟨hv, ?_⟩
      simpa only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff] using hvc
    have hlink := hc v hvC
    rwa [geometricLink_restrict_connectedComponentIn B hvc] at hlink
  have hbmem (x : E) (hxB : x ∈ B.space) :
      x ∈ (boundaryComplex 3 B).space ↔ x ∈ (boundaryComplex 3 K).space := by
    let p : B.space := ⟨x, hxB⟩
    let c := e.symm (ConnectedComponents.mk p)
    have hxC : x ∈ (connectedComponentComplex B (e c)).space := by
      dsimp only [c]
      rw [e.apply_symm_apply, connectedComponentComplex_mk, restrict_connectedComponentIn_space]
      exact mem_connectedComponentIn hxB
    have hxKc : x ∈ (connectedComponentComplex K c).space := (he c).subset hxC
    have hbd : (boundaryComplex 3 (connectedComponentComplex B (e c))).space =
        (boundaryComplex 3 (connectedComponentComplex K c)).space := by
      simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn
        (connectedComponentComplex K c) (connectedComponentComplex B (e c))
        (hK.connectedComponentComplex c) (hid c)
    rw [ActualCoreComponents.boundary_component_space,
      ActualCoreComponents.boundary_component_space] at hbd
    exact ⟨fun hx => (hbd.subset ⟨hx, hxC⟩).1,
      fun hx => (hbd.symm.subset ⟨hx, hxKc⟩).1⟩
  have hBboundary : (boundaryComplex 3 B).space =
      (boundaryComplex 3 K).space \ (connectedComponentComplex K a).space := by
    ext x
    constructor
    · intro hx
      have hxB := boundaryComplex_space_subset 3 B hx
      exact ⟨(hbmem x hxB).mp hx, (hBspace.subset hxB).2⟩
    · rintro ⟨hx, hxa⟩
      have hxB := hBspace.symm.subset ⟨boundaryComplex_space_subset 3 K hx, hxa⟩
      exact (hbmem x hxB).mpr hx
  have hcover : K.space = (connectedComponentComplex K a).space ∪ B.space := by
    rw [hBspace]
    ext x
    constructor
    · intro hx
      by_cases hxa : x ∈ (connectedComponentComplex K a).space
      · exact Or.inl hxa
      · exact Or.inr ⟨hx, hxa⟩
    · rintro (hx | hx)
      · exact ActualCoreComponents.component_subset K a hx
      · exact hx.1
  have hdis : Disjoint (connectedComponentComplex K a).space B.space := by
    apply disjoint_left.mpr
    intro x hxa hxB
    exact (hBspace.subset hxB).2 hxa
  have hboundary : (boundaryComplex 3 K).space =
      (boundaryComplex 3 (connectedComponentComplex K a)).space ∪
        (boundaryComplex 3 B).space := by
    rw [ActualCoreComponents.boundary_component_space, hBboundary]
    ext x
    simp only [mem_union, mem_inter_iff, mem_sdiff]
    tauto
  exact ⟨B, hBfin, hB, hBspace, hcover, hdis, hBboundary, hboundary, e, he⟩

/-- The actual component and the complete actual remainder have exactly the
old boundary cost.  This follows from their produced geometry. -/
theorem remainder_cost
    (K B : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite B.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (a : ConnectedComponents K.space)
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    (hBspace : B.space = K.space \ (connectedComponentComplex K a).space) :
    letI : Finite (connectedComponentComplex K a).faces :=
      (connectedComponentComplex_faces_finite K a).to_subtype
    boundaryComplexity K = boundaryComplexity (connectedComponentComplex K a) +
      boundaryComplexity B := by
  letI : Finite (connectedComponentComplex K a).faces :=
    (connectedComponentComplex_faces_finite K a).to_subtype
  apply DisjointCoreComplexity.boundaryComplexity_eq_add_of_disjoint_union
    K (connectedComponentComplex K a) B (hK.connectedComponentComplex a) hB
  · rw [hBspace]
    ext x
    constructor
    · intro hx
      by_cases hxa : x ∈ (connectedComponentComplex K a).space
      · exact Or.inl hxa
      · exact Or.inr ⟨hx, hxa⟩
    · rintro (hx | hx)
      · exact ActualCoreComponents.component_subset K a hx
      · exact hx.1
  · apply disjoint_left.mpr
    intro x hxa hxB
    exact (hBspace.subset hxB).2 hxa

end RauzyN4.ActualComponentRemainder
