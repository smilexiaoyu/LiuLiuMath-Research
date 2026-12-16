import RauzyN4.FrozenActualBoundaryComplexityGoal
import RauzyN4.ActualBoundaryComponents

/-! Intrinsic complexity of the entire actual boundary after one compression.

A finite disjoint connected polyhedral cover is first identified with the
actual connected components, by an equivalence preserving the exact carrier
of every component. The actual frontier formulas then replace precisely one
old boundary component by all of its actual capped descendants.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualBoundaryComplexity

open ActualBoundaryComplexityGoal ActualBoundarySurgery
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

def pieceCost (A : Set E) : ℕ :=
  DifferentialGeometry.Homology.bettiOne A * DifferentialGeometry.Homology.bettiOne A

/-- Every piece of a finite, pairwise disjoint, connected polyhedral cover is
an entire actual connected component. No component identification is assumed. -/
theorem exists_component_equiv_of_disjoint_connected_cover
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {ι : Type} [Fintype ι] (P : ι → Set E)
    (hpoly : ∀ i, IsPolyhedron (P i)) (hconn : ∀ i, IsConnected (P i))
    (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hcover : (⋃ i, P i) = K.space) :
    ∃ e : ι ≃ ConnectedComponents K.space,
      ∀ i, (connectedComponentComplex K (e i)).space = P i := by
  have hsub (i : ι) : P i ⊆ K.space :=
    (subset_iUnion P i).trans hcover.subset
  have hexact (i : ι) : ∃ c : ConnectedComponents K.space,
      (connectedComponentComplex K c).space = P i := by
    obtain ⟨c, hc⟩ := InteriorCutComponents.exists_component_containing_connected_subset
      K (hconn i) (hsub i)
    let R : Set E := ⋃ j : {j : ι // j ≠ i}, P j.val
    have hRclosed : IsClosed R :=
      (IsPolyhedron.iUnion fun j : {j : ι // j ≠ i} => hpoly j.val).isClosed
    have hPR : Disjoint (P i) R := by
      apply disjoint_left.mpr
      intro x hxi hxR
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxR
      exact disjoint_left.mp (hdis (Ne.symm j.property)) hxi hxj
    have hcompSub : (connectedComponentComplex K c).space ⊆ P i ∪ R := by
      intro x hx
      have hxK : x ∈ K.space :=
        (iUnion_connectedComponentComplex_space K).subset (mem_iUnion.mpr ⟨c, hx⟩)
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcover.symm.subset hxK)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hxj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩)
    rcases subset_or_subset_of_isPreconnected_of_isClosed
      (isConnected_connectedComponentComplex_space K c).isPreconnected
      (hpoly i).isClosed hRclosed hPR hcompSub with hleft | hright
    · exact ⟨c, Subset.antisymm hleft hc⟩
    · obtain ⟨x, hx⟩ := (hconn i).nonempty
      exact (disjoint_left.mp hPR hx (hright (hc hx))).elim
  choose f hf using hexact
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx⟩ := (hconn i).nonempty
    have hxj : x ∈ P j := by
      rw [← hf j, ← hij, hf i]
      exact hx
    exact disjoint_left.mp (hdis hne) hx hxj
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨x, hxc⟩ := (isConnected_connectedComponentComplex_space K c).nonempty
    have hxK : x ∈ K.space :=
      (iUnion_connectedComponentComplex_space K).subset (mem_iUnion.mpr ⟨c, hxc⟩)
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.symm.subset hxK)
    refine ⟨i, ?_⟩
    by_contra hne
    have hxfi : x ∈ (connectedComponentComplex K (f i)).space := (hf i).symm ▸ hxi
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space K hne)
      hxfi hxc
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

/-- Intrinsic component complexity can be computed from an actual finite
disjoint connected cover, because every carrier is identified exactly. -/
theorem componentComplexity_eq_sum_of_cover
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {ι : Type} [Fintype ι] (P : ι → Set E)
    (hpoly : ∀ i, IsPolyhedron (P i)) (hconn : ∀ i, IsConnected (P i))
    (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hcover : (⋃ i, P i) = K.space) :
    componentComplexity K = ∑ i, pieceCost (P i) := by
  letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  letI : Fintype (ConnectedComponents K.space) := Fintype.ofFinite _
  obtain ⟨e, he⟩ := exists_component_equiv_of_disjoint_connected_cover
    K P hpoly hconn hdis hcover
  change (∑ c : ConnectedComponents K.space,
    pieceCost (connectedComponentComplex K c).space) = ∑ i, pieceCost (P i)
  exact (Fintype.sum_equiv e (fun i => pieceCost (P i))
    (fun c => pieceCost (connectedComponentComplex K c).space)
    (fun i => congrArg pieceCost (he i).symm)).symm

def otherComponentComplexity (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c : ConnectedComponents K.space) : ℕ :=
  letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  letI : Fintype (ConnectedComponents K.space) := Fintype.ofFinite _
  ∑ j : {j : ConnectedComponents K.space // j ≠ c},
    pieceCost (connectedComponentComplex K j.val).space

/-- Exact carrier formula for every untouched old component. -/
theorem iUnion_other_components
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c : ConnectedComponents K.space) :
    (⋃ j : {j : ConnectedComponents K.space // j ≠ c},
      (connectedComponentComplex K j.val).space) =
        K.space \ (connectedComponentComplex K c).space := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    exact ⟨(iUnion_connectedComponentComplex_space K).subset
      (mem_iUnion.mpr ⟨j.val, hxj⟩),
      disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space K j.property) hxj⟩
  · rintro ⟨hxK, hxc⟩
    obtain ⟨j, hxj⟩ := mem_iUnion.mp
      ((iUnion_connectedComponentComplex_space K).symm.subset hxK)
    exact mem_iUnion.mpr ⟨⟨j, fun h => hxc (h ▸ hxj)⟩, hxj⟩

/-- A geometric replacement gives an exact intrinsic cost formula. The
untouched old components remain literal components of the new carrier. -/
theorem componentComplexity_eq_replacement
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (c : ConnectedComponents K.space)
    {ι : Type} [Fintype ι] (P : ι → Set E)
    (hpoly : ∀ i, IsPolyhedron (P i)) (hconn : ∀ i, IsConnected (P i))
    (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hcover : L.space = (K.space \ (connectedComponentComplex K c).space) ∪ ⋃ i, P i)
    (hapart : Disjoint (K.space \ (connectedComponentComplex K c).space) (⋃ i, P i)) :
    componentComplexity L = otherComponentComplexity K c + ∑ i, pieceCost (P i) := by
  letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  letI : Fintype (ConnectedComponents K.space) := Fintype.ofFinite _
  let J := {j : ConnectedComponents K.space // j ≠ c}
  let Q : J ⊕ ι → Set E := Sum.elim
    (fun j => (connectedComponentComplex K j.val).space) P
  have hQpoly : ∀ j, IsPolyhedron (Q j) := by
    intro j
    rcases j with j | i
    · letI : Finite (connectedComponentComplex K j.val).faces :=
        (connectedComponentComplex_faces_finite K j.val).to_subtype
      exact isPolyhedron_space (connectedComponentComplex K j.val)
    · exact hpoly i
  have hQconn : ∀ j, IsConnected (Q j) := by
    intro j
    rcases j with j | i
    · exact isConnected_connectedComponentComplex_space K j.val
    · exact hconn i
  have hother (j : J) : (connectedComponentComplex K j.val).space ⊆
      K.space \ (connectedComponentComplex K c).space :=
    (subset_iUnion (fun j : J => (connectedComponentComplex K j.val).space) j).trans
      (iUnion_other_components K c).subset
  have hQdis : Pairwise fun i j => Disjoint (Q i) (Q j) := by
    intro i j hne
    rcases i with i | i <;> rcases j with j | j
    · apply pairwise_disjoint_connectedComponentComplex_space K
      intro heq
      exact hne (congrArg Sum.inl (Subtype.ext heq))
    · exact hapart.mono (hother i) (subset_iUnion P j)
    · exact (hapart.mono (hother j) (subset_iUnion P i)).symm
    · exact hdis (fun heq => hne (congrArg Sum.inr heq))
  have hQcover : (⋃ j, Q j) = L.space := by
    rw [hcover, ← iUnion_other_components K c]
    ext x
    constructor
    · intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      rcases j with j | i
      · exact Or.inl (mem_iUnion.mpr ⟨j, hxj⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨i, hxj⟩)
    · rintro (hx | hx)
      · obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Sum.inl j, hxj⟩
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Sum.inr i, hxi⟩
  have hcost := componentComplexity_eq_sum_of_cover L Q hQpoly hQconn hQdis hQcover
  change componentComplexity L =
    (∑ j : J, pieceCost (connectedComponentComplex K j.val).space) + ∑ i, pieceCost (P i)
  simpa only [Fintype.sum_sum_type, Q, Sum.elim_inl, Sum.elim_inr] using hcost

/-- The same exact computation singles out one component of the old carrier. -/
theorem componentComplexity_split_selected
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c : ConnectedComponents K.space) :
    componentComplexity K = otherComponentComplexity K c +
      pieceCost (connectedComponentComplex K c).space := by
  letI : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  let P : Unit → Set E := fun _ => (connectedComponentComplex K c).space
  have hunion : (⋃ i, P i) = (connectedComponentComplex K c).space := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact hxi
    · intro hx
      exact mem_iUnion.mpr ⟨(), hx⟩
  have hsub : (connectedComponentComplex K c).space ⊆ K.space :=
    fun x hx => (iUnion_connectedComponentComplex_space K).subset (mem_iUnion.mpr ⟨c, hx⟩)
  have hcover : K.space = (K.space \ (connectedComponentComplex K c).space) ∪ ⋃ i, P i := by
    rw [hunion]
    ext x
    constructor
    · intro hx
      by_cases hxc : x ∈ (connectedComponentComplex K c).space
      · exact Or.inr hxc
      · exact Or.inl ⟨hx, hxc⟩
    · rintro (hx | hx)
      · exact hx.1
      · exact hsub hx
  have hapart : Disjoint (K.space \ (connectedComponentComplex K c).space) (⋃ i, P i) := by
    rw [hunion]
    exact disjoint_left.mpr fun _ hx hy => hx.2 hy
  have hdis : Pairwise fun i j => Disjoint (P i) (P j) := by
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  have hcost := componentComplexity_eq_replacement K K c P
    (fun _ => isPolyhedron_space _) (fun _ => isConnected_connectedComponentComplex_space K c)
    hdis hcover hapart
  simpa only [P, Fintype.sum_unique] using hcost

/-- The strict local replacement inequality now implies strict decrease of
the intrinsic cost of the entire actual carrier. -/
theorem componentComplexity_lt_of_replacement
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (c : ConnectedComponents K.space)
    {ι : Type} [Fintype ι] (P : ι → Set E)
    (hpoly : ∀ i, IsPolyhedron (P i)) (hconn : ∀ i, IsConnected (P i))
    (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hcover : L.space = (K.space \ (connectedComponentComplex K c).space) ∪ ⋃ i, P i)
    (hapart : Disjoint (K.space \ (connectedComponentComplex K c).space) (⋃ i, P i))
    (hlt : (∑ i, pieceCost (P i)) < pieceCost (connectedComponentComplex K c).space) :
    componentComplexity L < componentComplexity K := by
  rw [componentComplexity_eq_replacement K L c P hpoly hconn hdis hcover hapart,
    componentComplexity_split_selected K c]
  exact Nat.add_lt_add_left hlt _

/-- The whole actual boundary of the same three-dimensional cut has smaller
intrinsic squared Betti complexity. Both capped descendants and every old
untouched component are counted. No three-dimensional branch classification
is substituted for the two-dimensional surface classification. -/
theorem actual_boundary_complexity_strict
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hdim : Module.finrank ℝ E = 3)
    (D U : Set E) (r : (Fin 3 → ℝ) → E)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hnon : ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic) :
    letI : Finite d.cut.faces := d.finite_faces.to_subtype
    boundaryComplexity d.cut < boundaryComplexity N := by
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  let F := boundaryComplex 3 N
  let G := boundaryComplex 3 d.cut
  letI : Finite F.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  letI : Finite G.faces := (boundaryComplex_faces_finite 3 d.cut).to_subtype
  have hFspace : frontier N.space = F.space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN
  have hGspace : frontier d.cut.space = G.space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim d.cut d.manifold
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

/-- The independently frozen intrinsic all-boundary target, with no input
component matching or local Betti inequality. -/
theorem original_frozen_goal : FrozenActualBoundaryComplexityGoal (E := E) := by
  intro N instN hN hdim D U r d c hboundary hnon
  exact actual_boundary_complexity_strict N hN hdim D U r d c hboundary hnon

end RauzyN4.ActualBoundaryComplexity
