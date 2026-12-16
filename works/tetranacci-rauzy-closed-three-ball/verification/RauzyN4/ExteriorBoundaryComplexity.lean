import RauzyN4.ExteriorBoundaryComponents

/-! Strict intrinsic all-boundary complexity decrease for actual exterior
two-handle addition. The entire new boundary is identified with its literal
capped components, including both descendants in the separating case.
The input disk is essential in its selected original boundary component.
No component identification or local Betti inequality is a premise. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorBoundaryComplexity

open ActualBoundaryComplexityGoal ActualBoundaryComplexity ExteriorBoundarySurgery
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Every actual essential exterior handle strictly lowers the squared Betti
complexity of the complete actual boundary of the same union. -/
theorem actual_exterior_boundary_complexity_strict
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hdim : Module.finrank ℝ E = 3)
    (D U : Set E) (r : (Fin 3 → ℝ) → E)
    (d : ExteriorHandleGoal.ActualExteriorHandleData N D U r)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hnon : ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic) :
    letI : Finite d.complex.faces := d.finite_faces.to_subtype
    boundaryComplexity d.complex < boundaryComplexity N := by
  letI : Finite d.complex.faces := d.finite_faces.to_subtype
  let F := boundaryComplex 3 N
  let G := boundaryComplex 3 d.complex
  letI : Finite F.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  letI : Finite G.faces := (boundaryComplex_faces_finite 3 d.complex).to_subtype
  have hFspace : frontier N.space = F.space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN
  have hGspace : frontier d.complex.space = G.space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim d.complex d.manifold
  obtain ⟨hcover, hapart⟩ :=
    actual_frontier_eq_unchanged_union_affected hN hdim d c hboundary
  have hcover' : G.space =
      (F.space \ (connectedComponentComplex F c).space) ∪ affectedSurface d c := by
    rw [← hGspace, ← hFspace]
    exact hcover
  have hapart' : Disjoint (F.space \ (connectedComponentComplex F c).space)
      (affectedSurface d c) := by
    rw [← hFspace]
    exact hapart
  change componentComplexity G < componentComplexity F
  rcases exists_actual_essential_capping_cases hN hdim d c hboundary hnon with ha | ha
  · obtain ⟨a⟩ := ha
    letI : Finite a.surface.faces := a.finite_faces.to_subtype
    let P : Unit → Set E := fun _ => a.surface.space
    have hunion : (⋃ i, P i) = affectedSurface d c := by
      rw [← a.space_eq]
      ext x
      constructor
      · intro hx
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
        exact hxi
      · intro hx
        exact mem_iUnion.mpr ⟨(), hx⟩
    have hdis : Pairwise fun i j => Disjoint (P i) (P j) := by
      intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim
    apply componentComplexity_lt_of_replacement F G c P
      (fun _ => isPolyhedron_space a.surface) (fun _ => a.connected) hdis
    · rw [hunion]
      exact hcover'
    · rw [hunion]
      exact hapart'
    · simpa only [P, Fintype.sum_unique, pieceCost] using a.square_lt
  · obtain ⟨a⟩ := ha
    letI : Finite a.left.faces := a.left_finite.to_subtype
    letI : Finite a.right.faces := a.right_finite.to_subtype
    let P : Bool → Set E
      | false => a.left.space
      | true => a.right.space
    have hunion : (⋃ i, P i) = affectedSurface d c := by
      rw [← a.space_eq]
      ext x
      constructor
      · intro hx
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
        cases i with
        | false => exact Or.inl hxi
        | true => exact Or.inr hxi
      · rintro (hx | hx)
        · exact mem_iUnion.mpr ⟨false, hx⟩
        · exact mem_iUnion.mpr ⟨true, hx⟩
    have hpoly : ∀ i, IsPolyhedron (P i) := by
      intro i
      cases i with
      | false => exact isPolyhedron_space a.left
      | true => exact isPolyhedron_space a.right
    have hconn : ∀ i, IsConnected (P i) := by
      intro i
      cases i with
      | false => exact a.left_connected
      | true => exact a.right_connected
    have hdis : Pairwise fun i j => Disjoint (P i) (P j) := by
      intro i j hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact a.disjoint
      · exact a.disjoint.symm
      · exact (hij rfl).elim
    apply componentComplexity_lt_of_replacement F G c P hpoly hconn hdis
    · rw [hunion]
      exact hcover'
    · rw [hunion]
      exact hapart'
    · rw [Fintype.sum_bool, Nat.add_comm]
      exact a.square_sum_lt

/-- Producer form: the exterior handle, all of its accepted source-group data,
and strict boundary progress are constructed from the actual essential disk.
The strict inequality is not an additional input to the handle constructor. -/
theorem exists_actual_exterior_handle_with_complexity_drop
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNc : IsConnected N.space)
    (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (D U : Set E) (r : (Fin 3 → ℝ) → E)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDN : D ∩ N.space = r '' stdSimplexBoundary 2)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hnon : ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic)
    (hU : IsOpen U) (hDU : D ⊆ U) (hNU : N.space ⊆ U) :
    ∃ d : ExteriorHandleGoal.ActualExteriorHandleData N D U r,
      letI : Finite d.complex.faces := d.finite_faces.to_subtype
      boundaryComplexity d.complex < boundaryComplexity N := by
  obtain ⟨d⟩ := ExteriorHandleCertified.actual_exterior_handle
    N hN hNc hdim c D U r hr hDN hboundary hU hDU hNU
  exact ⟨d, actual_exterior_boundary_complexity_strict
    N hN hdim D U r d c hboundary hnon⟩

end RauzyN4.ExteriorBoundaryComplexity

