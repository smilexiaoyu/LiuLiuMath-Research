import RauzyN4.FrozenCoreComponentGoal

/-!
# All actual core components and their boundary complexity

The boundary of a literal core component is identified with the original
boundary intersected with that same component.  The connected components of
all these boundaries form one exact disjoint connected cover of the whole
boundary.  Reindexing by that cover proves intrinsic complexity additivity.
No desired boundary decomposition or arithmetic equality is a premise.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualCoreComponents

open ActualBoundaryComplexityGoal ActualBoundaryComplexity
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The actual boundary of an actual connected component is the part of the
original boundary lying in that component. This is valid in every dimension,
without a manifold or ambient-dimension premise. -/
theorem boundary_component_space (n : ℕ) (K : Geometry.SimplicialComplex ℝ E)
    (c : ConnectedComponents K.space) :
    (boundaryComplex n (connectedComponentComplex K c)).space =
      (boundaryComplex n K).space ∩ (connectedComponentComplex K c).space := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponentComplex_mk,
    boundaryComplex_space_restrict_connectedComponentIn,
    restrict_connectedComponentIn_space]

theorem component_subset (K : Geometry.SimplicialComplex ℝ E)
    (c : ConnectedComponents K.space) :
    (connectedComponentComplex K c).space ⊆ K.space :=
  fun _ hx => (iUnion_connectedComponentComplex_space K).subset (mem_iUnion.mpr ⟨c, hx⟩)

/-- Every point of the old boundary lies in the boundary of one actual core
component. No original boundary component is omitted. -/
theorem iUnion_component_boundaries (n : ℕ) (K : Geometry.SimplicialComplex ℝ E) :
    (⋃ c : ConnectedComponents K.space,
      (boundaryComplex n (connectedComponentComplex K c)).space) =
      (boundaryComplex n K).space := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hxc⟩ := mem_iUnion.mp hx
    exact ((boundary_component_space n K c).subset hxc).1
  · intro hx
    have hxK : x ∈ K.space := boundaryComplex_space_subset n K hx
    obtain ⟨c, hxc⟩ := mem_iUnion.mp ((iUnion_connectedComponentComplex_space K).symm.subset hxK)
    exact mem_iUnion.mpr ⟨c, (boundary_component_space n K c).symm.subset ⟨hx, hxc⟩⟩

theorem pairwise_disjoint_component_boundaries (n : ℕ)
    (K : Geometry.SimplicialComplex ℝ E) :
    Pairwise fun c d : ConnectedComponents K.space =>
      Disjoint (boundaryComplex n (connectedComponentComplex K c)).space
        (boundaryComplex n (connectedComponentComplex K d)).space := by
  intro c d hcd
  exact (pairwise_disjoint_connectedComponentComplex_space K hcd).mono
    (boundaryComplex_space_subset n (connectedComponentComplex K c))
    (boundaryComplex_space_subset n (connectedComponentComplex K d))

/-- All original core components are genuine finite connected manifolds.
Their boundary identity is derived from the fixed geometric-link restriction
theorem, not from a caller-supplied partition. -/
theorem actual_components (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (c : ConnectedComponents K.space) :
    (connectedComponentComplex K c).faces.Finite ∧
    IsConnected (connectedComponentComplex K c).space ∧
    IsCombinatorialManifoldWithBoundary 3 (connectedComponentComplex K c) ∧
    (boundaryComplex 3 (connectedComponentComplex K c)).space =
      (boundaryComplex 3 K).space ∩ (connectedComponentComplex K c).space :=
  ⟨connectedComponentComplex_faces_finite K c,
    isConnected_connectedComponentComplex_space K c,
    hK.connectedComponentComplex c, boundary_component_space 3 K c⟩

/-- Intrinsic boundary complexity equals the sum of the intrinsic boundary
complexities of ALL actual core components. The proof uses the finite sigma
family of each component's own boundary components and identifies that family
with the actual connected components of the entire boundary. -/
theorem boundaryComplexity_eq_sum_components
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
    letI : Fintype (ConnectedComponents K.space) := Fintype.ofFinite _
    letI (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
      (connectedComponentComplex_faces_finite K c).to_subtype
    boundaryComplexity K =
      ∑ c : ConnectedComponents K.space, boundaryComplexity (connectedComponentComplex K c) := by
  letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  letI : Fintype (ConnectedComponents K.space) := Fintype.ofFinite _
  letI (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  let B (c : ConnectedComponents K.space) := boundaryComplex 3 (connectedComponentComplex K c)
  letI (c : ConnectedComponents K.space) : Finite (B c).faces :=
    (boundaryComplex_faces_finite 3 (connectedComponentComplex K c)).to_subtype
  letI (c : ConnectedComponents K.space) : Finite (ConnectedComponents (B c).space) :=
    finite_connectedComponents_space (B c)
  letI (c : ConnectedComponents K.space) : Fintype (ConnectedComponents (B c).space) :=
    Fintype.ofFinite _
  let I := Σ c : ConnectedComponents K.space, ConnectedComponents (B c).space
  let P : I → Set E := fun i => (connectedComponentComplex (B i.1) i.2).space
  have hpoly (i : I) : IsPolyhedron (P i) := by
    letI : Finite (connectedComponentComplex (B i.1) i.2).faces :=
      (connectedComponentComplex_faces_finite (B i.1) i.2).to_subtype
    exact isPolyhedron_space _
  have hconn (i : I) : IsConnected (P i) :=
    isConnected_connectedComponentComplex_space (B i.1) i.2
  have hsub (i : I) : P i ⊆
      (boundaryComplex 3 K).space ∩ (connectedComponentComplex K i.1).space := by
    exact (component_subset (B i.1) i.2).trans (boundary_component_space 3 K i.1).subset
  have hdis : Pairwise fun i j : I => Disjoint (P i) (P j) := by
    rintro ⟨c, b⟩ ⟨c', b'⟩ hne
    by_cases hc : c = c'
    · subst c'
      apply pairwise_disjoint_connectedComponentComplex_space (B c)
      intro hb
      apply hne
      cases hb
      rfl
    · exact (pairwise_disjoint_connectedComponentComplex_space K hc).mono
        (fun _ hx => (hsub ⟨c, b⟩ hx).2) (fun _ hx => (hsub ⟨c', b'⟩ hx).2)
  have hcover : (⋃ i : I, P i) = (boundaryComplex 3 K).space := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact (hsub i hxi).1
    · intro hx
      obtain ⟨c, hxc⟩ := mem_iUnion.mp ((iUnion_component_boundaries 3 K).symm.subset hx)
      obtain ⟨b, hxb⟩ := mem_iUnion.mp
        ((iUnion_connectedComponentComplex_space (B c)).symm.subset hxc)
      exact mem_iUnion.mpr ⟨⟨c, b⟩, hxb⟩
  letI : Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hcost := componentComplexity_eq_sum_of_cover (boundaryComplex 3 K) P
    hpoly hconn hdis hcover
  change componentComplexity (boundaryComplex 3 K) =
    ∑ c : ConnectedComponents K.space, componentComplexity (B c)
  rw [hcost, Fintype.sum_sigma]
  rfl

theorem component_space_eq_of_connected (K : Geometry.SimplicialComplex ℝ E)
    (hK : IsConnected K.space) (c : ConnectedComponents K.space) :
    (connectedComponentComplex K c).space = K.space := by
  obtain ⟨x, hxc⟩ := (isConnected_connectedComponentComplex_space K c).nonempty
  rw [connectedComponentComplex_space_eq_connectedComponentIn K c hxc]
  exact hK.isPreconnected.connectedComponentIn (component_subset K c hxc)

theorem component_eq_of_connected (K : Geometry.SimplicialComplex ℝ E)
    (hK : IsConnected K.space) (c d : ConnectedComponents K.space) : c = d := by
  by_contra hne
  obtain ⟨x, hxc⟩ := (isConnected_connectedComponentComplex_space K c).nonempty
  have hxd : x ∈ (connectedComponentComplex K d).space :=
    (component_space_eq_of_connected K hK d).symm.subset (component_subset K c hxc)
  exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space K hne) hxc hxd

/-- A connected actual cut can be retained as the whole cut, with exactly
the same boundary cost as its unique actual component. -/
theorem boundaryComplexity_component_eq_of_connected
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsConnected K.space) (c : ConnectedComponents K.space) :
    letI : Finite (connectedComponentComplex K c).faces :=
      (connectedComponentComplex_faces_finite K c).to_subtype
    boundaryComplexity (connectedComponentComplex K c) = boundaryComplexity K := by
  letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  letI : Fintype (ConnectedComponents K.space) := Fintype.ofFinite _
  letI (d : ConnectedComponents K.space) : Finite (connectedComponentComplex K d).faces :=
    (connectedComponentComplex_faces_finite K d).to_subtype
  have huniv : (Finset.univ : Finset (ConnectedComponents K.space)) = {c} := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_singleton]
    exact ⟨fun _ => component_eq_of_connected K hK d c, fun _ => trivial⟩
  have hcost := boundaryComplexity_eq_sum_components K
  rw [huniv, Finset.sum_singleton] at hcost
  exact hcost.symm

/-- When the two actual components exhaust the cut, their intrinsic costs
add to the whole cut's cost. Both components remain present. -/
theorem boundaryComplexity_eq_add_of_two_components
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c₀ c₁ : ConnectedComponents K.space) (hne : c₀ ≠ c₁)
    (hall : ∀ c : ConnectedComponents K.space, c = c₀ ∨ c = c₁) :
    letI : Finite (connectedComponentComplex K c₀).faces :=
      (connectedComponentComplex_faces_finite K c₀).to_subtype
    letI : Finite (connectedComponentComplex K c₁).faces :=
      (connectedComponentComplex_faces_finite K c₁).to_subtype
    boundaryComplexity K = boundaryComplexity (connectedComponentComplex K c₀) +
      boundaryComplexity (connectedComponentComplex K c₁) := by
  letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  letI : Fintype (ConnectedComponents K.space) := Fintype.ofFinite _
  letI (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  have huniv : (Finset.univ : Finset (ConnectedComponents K.space)) = {c₀, c₁} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun _ => hall c, fun _ => trivial⟩
  have hcost := boundaryComplexity_eq_sum_components K
  rw [huniv, Finset.sum_pair hne] at hcost
  exact hcost

/-- The independent component target is consumed with no added premise. -/
theorem original_frozen_goal : CoreComponentGoal.FrozenCoreComponentGoal (E := E) := by
  intro K instK hK
  refine ⟨actual_components K hK, iUnion_component_boundaries 3 K,
    pairwise_disjoint_component_boundaries 3 K,
    (boundaryComplexity_eq_sum_components K).symm, ?_, ?_⟩
  · exact fun hconn c => boundaryComplexity_component_eq_of_connected K hconn c
  · exact fun c₀ c₁ hne hall => boundaryComplexity_eq_add_of_two_components K c₀ c₁ hne hall

end RauzyN4.ActualCoreComponents
