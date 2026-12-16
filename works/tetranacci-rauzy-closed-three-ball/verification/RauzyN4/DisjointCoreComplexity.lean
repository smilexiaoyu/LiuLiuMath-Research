import RauzyN4.OriginalExteriorCoreCertified

/-! Intrinsic cost under actual disjoint unions and component replacement.

All boundary components of both summands are retained.  The cost identities
are consequences of their literal disjoint carriers, not caller-supplied
arithmetic equalities.  The final two lemmas extend the already paid local
compression drops to a whole core with every untouched component present.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.DisjointCoreComplexity

open ActualBoundaryComplexityGoal ActualBoundaryComplexity
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem componentComplexity_eq_of_space_eq
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hspace : K.space = L.space) : componentComplexity K = componentComplexity L := by
  letI : Finite (ConnectedComponents L.space) := finite_connectedComponents_space L
  letI : Fintype (ConnectedComponents L.space) := Fintype.ofFinite _
  let P := fun c : ConnectedComponents L.space => (connectedComponentComplex L c).space
  have hp (c : ConnectedComponents L.space) : IsPolyhedron (P c) := by
    letI : Finite (connectedComponentComplex L c).faces :=
      (connectedComponentComplex_faces_finite L c).to_subtype
    exact isPolyhedron_space _
  have hc := componentComplexity_eq_sum_of_cover K P hp
    (fun c => isConnected_connectedComponentComplex_space L c)
    (pairwise_disjoint_connectedComponentComplex_space L)
    ((iUnion_connectedComponentComplex_space L).trans hspace.symm)
  exact hc

theorem componentComplexity_eq_add_of_disjoint_union
    (N A B : Geometry.SimplicialComplex ℝ E)
    [Finite N.faces] [Finite A.faces] [Finite B.faces]
    (hspace : N.space = A.space ∪ B.space) (hdis : Disjoint A.space B.space) :
    componentComplexity N = componentComplexity A + componentComplexity B := by
  letI : Finite (ConnectedComponents A.space) := finite_connectedComponents_space A
  letI : Finite (ConnectedComponents B.space) := finite_connectedComponents_space B
  letI : Fintype (ConnectedComponents A.space) := Fintype.ofFinite _
  letI : Fintype (ConnectedComponents B.space) := Fintype.ofFinite _
  let Q : ConnectedComponents A.space ⊕ ConnectedComponents B.space → Set E :=
    Sum.elim (fun c => (connectedComponentComplex A c).space)
      (fun c => (connectedComponentComplex B c).space)
  have hpoly : ∀ i, IsPolyhedron (Q i) := by
    intro i
    rcases i with c | c
    · letI : Finite (connectedComponentComplex A c).faces :=
        (connectedComponentComplex_faces_finite A c).to_subtype
      exact isPolyhedron_space _
    · letI : Finite (connectedComponentComplex B c).faces :=
        (connectedComponentComplex_faces_finite B c).to_subtype
      exact isPolyhedron_space _
  have hconn : ∀ i, IsConnected (Q i) := by
    intro i
    rcases i with c | c
    · exact isConnected_connectedComponentComplex_space A c
    · exact isConnected_connectedComponentComplex_space B c
  have hQdis : Pairwise fun i j => Disjoint (Q i) (Q j) := by
    intro i j hne
    rcases i with i | i <;> rcases j with j | j
    · exact pairwise_disjoint_connectedComponentComplex_space A
        (fun h => hne (congrArg Sum.inl h))
    · exact hdis.mono (ActualCoreComponents.component_subset A i)
        (ActualCoreComponents.component_subset B j)
    · exact (hdis.mono (ActualCoreComponents.component_subset A j)
        (ActualCoreComponents.component_subset B i)).symm
    · exact pairwise_disjoint_connectedComponentComplex_space B
        (fun h => hne (congrArg Sum.inr h))
  have hcover : (⋃ i, Q i) = N.space := by
    rw [hspace]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rcases i with i | i
      · exact Or.inl (ActualCoreComponents.component_subset A i hxi)
      · exact Or.inr (ActualCoreComponents.component_subset B i hxi)
    · rintro (hx | hx)
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp
          ((iUnion_connectedComponentComplex_space A).symm.subset hx)
        exact mem_iUnion.mpr ⟨Sum.inl i, hxi⟩
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp
          ((iUnion_connectedComponentComplex_space B).symm.subset hx)
        exact mem_iUnion.mpr ⟨Sum.inr i, hxi⟩
  have hc := componentComplexity_eq_sum_of_cover N Q hpoly hconn hQdis hcover
  change componentComplexity N =
    (∑ c : ConnectedComponents A.space, pieceCost (connectedComponentComplex A c).space) +
    ∑ c : ConnectedComponents B.space, pieceCost (connectedComponentComplex B c).space
  simpa only [Fintype.sum_sum_type, Q, Sum.elim_inl, Sum.elim_inr] using hc

theorem boundaryComplexity_eq_add_of_boundary_union
    (N A B : Geometry.SimplicialComplex ℝ E)
    [Finite N.faces] [Finite A.faces] [Finite B.faces]
    (hboundary : (boundaryComplex 3 N).space =
      (boundaryComplex 3 A).space ∪ (boundaryComplex 3 B).space)
    (hdis : Disjoint A.space B.space) :
    boundaryComplexity N = boundaryComplexity A + boundaryComplexity B := by
  letI : Finite (boundaryComplex 3 N).faces := (boundaryComplex_faces_finite 3 N).to_subtype
  letI : Finite (boundaryComplex 3 A).faces := (boundaryComplex_faces_finite 3 A).to_subtype
  letI : Finite (boundaryComplex 3 B).faces := (boundaryComplex_faces_finite 3 B).to_subtype
  exact componentComplexity_eq_add_of_disjoint_union
    (boundaryComplex 3 N) (boundaryComplex 3 A) (boundaryComplex 3 B) hboundary
    (hdis.mono (boundaryComplex_space_subset 3 A) (boundaryComplex_space_subset 3 B))

/-- A literal disjoint union of genuine PL cores has the sum of their
intrinsic boundary costs, independently of the chosen union triangulation. -/
theorem boundaryComplexity_eq_add_of_disjoint_union
    (N A B : Geometry.SimplicialComplex ℝ E)
    [Finite N.faces] [Finite A.faces] [Finite B.faces]
    (hA : IsCombinatorialManifoldWithBoundary 3 A)
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    (hspace : N.space = A.space ∪ B.space) (hdis : Disjoint A.space B.space) :
    boundaryComplexity N = boundaryComplexity A + boundaryComplexity B := by
  obtain ⟨R, hRfin, hR, hRspace, hRboundary⟩ :=
    hA.exists_space_disjoint_union A B hB hdis
  letI : Finite R.faces := hRfin.to_subtype
  have heq : R.space = N.space := hRspace.trans hspace.symm
  have hid : IsPLHomeomorphOn (id : E → E) R.space N.space := by
    rw [← heq]
    exact (isPolyhedron_space R).isPLHomeomorphOn_id
  have hb : (boundaryComplex 3 N).space = (boundaryComplex 3 R).space := by
    simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn R N hR hid
  exact boundaryComplexity_eq_add_of_boundary_union N A B (hb.trans hRboundary) hdis

/-- The complete old and new carriers differ in one component only.  A real
local interior compression therefore strictly decreases the whole cost. -/
theorem actual_interior_replacement_strict
    (N L A B : Geometry.SimplicialComplex ℝ E)
    [Finite N.faces] [Finite L.faces] [Finite A.faces] [Finite B.faces]
    (hA : IsCombinatorialManifoldWithBoundary 3 A)
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    (hdim : Module.finrank ℝ E = 3)
    (D U : Set E) (r : (Fin 3 → ℝ) → E)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData A D U r)
    (c : ConnectedComponents (boundaryComplex 3 A).space)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 A) c).space)
    (hnon : ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic)
    (hNspace : N.space = A.space ∪ B.space) (hdis : Disjoint A.space B.space)
    (hLspace : L.space = d.cut.space ∪ B.space) :
    boundaryComplexity L < boundaryComplexity N := by
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  have hnewdis : Disjoint d.cut.space B.space := hdis.mono d.cut_in_core Subset.rfl
  have hold := boundaryComplexity_eq_add_of_disjoint_union N A B hA hB hNspace hdis
  have hnew := boundaryComplexity_eq_add_of_disjoint_union
    L d.cut B d.manifold hB hLspace hnewdis
  have hlt := ActualBoundaryComplexity.actual_boundary_complexity_strict
    A hA hdim D U r d c hboundary hnon
  omega

/-- The enlarged component avoids every untouched component, and the same
already paid exterior surgery drop is the whole-core strict decrease. -/
theorem actual_exterior_replacement_strict
    (N L A B : Geometry.SimplicialComplex ℝ E)
    [Finite N.faces] [Finite L.faces] [Finite A.faces] [Finite B.faces]
    (hA : IsCombinatorialManifoldWithBoundary 3 A)
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    (hdim : Module.finrank ℝ E = 3)
    (D U : Set E) (r : (Fin 3 → ℝ) → E)
    (d : ExteriorHandleGoal.ActualExteriorHandleData A D U r)
    (c : ConnectedComponents (boundaryComplex 3 A).space)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 A) c).space)
    (hnon : ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic)
    (hNspace : N.space = A.space ∪ B.space) (hdis : Disjoint A.space B.space)
    (hLspace : L.space = d.complex.space ∪ B.space)
    (hnewdis : Disjoint d.complex.space B.space) :
    boundaryComplexity L < boundaryComplexity N := by
  letI : Finite d.complex.faces := d.finite_faces.to_subtype
  have hold := boundaryComplexity_eq_add_of_disjoint_union N A B hA hB hNspace hdis
  have hnew := boundaryComplexity_eq_add_of_disjoint_union
    L d.complex B d.manifold hB hLspace hnewdis
  have hlt := ExteriorBoundaryComplexity.actual_exterior_boundary_complexity_strict
    A hA hdim D U r d c hboundary hnon
  omega

end RauzyN4.DisjointCoreComplexity
