import RauzyN4.ActualBoundaryComponents
import RauzyN4.MixedCoreDiskGeometry

/-!
An essential interior disk whose SAME literal cut is disconnected leaves a
nonspherical actual boundary component on EVERY volume component of that cut.

The proof uses the actual two caps to rule out connected surface capping.
In the separating surface case, a cap point selects a nonspherical descendant.
A closed partition identifies that descendant with a whole actual boundary
component, and literal component ownership puts it in the requested volume.
No three-ball recognition, homology assumption, or new component matching is
an input to the main theorem.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualCutNonsphericalBoundary

open ActualBoundarySurgery
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A connected member of a disjoint closed partition is a whole actual
component of the finite complex. -/
private theorem component_eq_of_closed_partition
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (P R : Set E) (hP : IsConnected P) (hPcl : IsClosed P) (hRcl : IsClosed R)
    (hdis : Disjoint P R) (hcover : P ∪ R = K.space) :
    ∃ c : ConnectedComponents K.space,
      (connectedComponentComplex K c).space = P := by
  have hPK : P ⊆ K.space := subset_union_left.trans hcover.subset
  obtain ⟨c, hPc⟩ :=
    InteriorCutComponents.exists_component_containing_connected_subset K hP hPK
  have hcK : (connectedComponentComplex K c).space ⊆ P ∪ R :=
    (ActualCoreComponents.component_subset K c).trans hcover.symm.subset
  rcases subset_or_subset_of_isPreconnected_of_isClosed
      (isConnected_connectedComponentComplex_space K c).isPreconnected
      hPcl hRcl hdis hcK with hcP | hcR
  · exact ⟨c, Subset.antisymm hcP hPc⟩
  · obtain ⟨x, hx⟩ := hP.nonempty
    exact (disjoint_left.mp hdis hx (hcR (hPc hx))).elim

/-- Exact boundary ownership for a closed partition piece meeting a specified
actual volume component.  The output is equality of literal carriers. -/
theorem boundary_component_eq_of_closed_partition
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (a : ConnectedComponents K.space)
    (P R : Set E) (hP : IsConnected P) (hPcl : IsClosed P) (hRcl : IsClosed R)
    (hdis : Disjoint P R) (hcover : P ∪ R = (boundaryComplex 3 K).space)
    (hmeet : (P ∩ (connectedComponentComplex K a).space).Nonempty) :
    ∃ c : ConnectedComponents (boundaryComplex 3 (connectedComponentComplex K a)).space,
      (connectedComponentComplex
        (boundaryComplex 3 (connectedComponentComplex K a)) c).space = P := by
  letI : Finite (boundaryComplex 3 K).faces :=
    (boundaryComplex_faces_finite 3 K).to_subtype
  obtain ⟨b, hb⟩ := component_eq_of_closed_partition
    (boundaryComplex 3 K) P R hP hPcl hRcl hdis hcover
  obtain ⟨a', c, hc, howner⟩ := MixedCoreDiskGeometry.exists_boundary_component_owner K b
  have haa : a' = a := by
    obtain ⟨x, hxP, hxa⟩ := hmeet
    by_contra hne
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space K hne)
      (howner (hb.symm.subset hxP)) hxa
  subst a'
  exact ⟨c, hc.trans hb⟩

variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
  {D U : Set E} {r : (Fin 3 → ℝ) → E}

/-- Every component of the SAME disconnected essential cut has a
nonspherical actual boundary component.  Thus in particular the non-root
factor selected by the actual separating free-product theorem has one. -/
theorem exists_nonspherical_boundary_of_disconnected_cut
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3) (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hnon : ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic)
    (hsep : ¬ IsConnected d.cut.space) (a : ConnectedComponents d.cut.space) :
    ∃ j : ConnectedComponents
        (boundaryComplex 3 (connectedComponentComplex d.cut a)).space,
      ¬ IsPLSphere 2 (connectedComponentComplex
        (boundaryComplex 3 (connectedComponentComplex d.cut a)) j).space := by
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  letI : Finite (boundaryComplex 3 N).faces :=
    (boundaryComplex_faces_finite 3 N).to_subtype
  have hFspace : frontier N.space = (boundaryComplex 3 N).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN
  have hGspace : frontier d.cut.space = (boundaryComplex 3 d.cut).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim d.cut d.manifold
  let rest := frontier N.space \
    (connectedComponentComplex (boundaryComplex 3 N) c).space
  have hrest : IsClosed rest := by
    dsimp only [rest]
    rw [hFspace]
    exact ExteriorCompressionGeometry.isClosed_sdiff_connectedComponentComplex
      (boundaryComplex 3 N) c
  obtain ⟨hfront, hapart⟩ :=
    actual_frontier_eq_unchanged_union_affected hN hdim d c hboundary
  have hcover : (boundaryComplex 3 d.cut).space = rest ∪ affectedSurface d c :=
    hGspace.symm.trans hfront
  have hAff : affectedSurface d c ⊆ d.cut.space := by
    intro x hx
    exact boundaryComplex_space_subset 3 d.cut (hcover.symm.subset (Or.inr hx))
  have hMinus : cap d (-1) ⊆ affectedSurface d c :=
    fun _ hx => Or.inl (Or.inr hx)
  have hPlus : cap d 1 ⊆ affectedSurface d c := fun _ hx => Or.inr hx
  have hMinusConn : IsConnected (cap d (-1)) :=
    InteriorCutComponents.isConnected_actual_prism_slice d.prism_homeomorph (by norm_num)
  have hPlusConn : IsConnected (cap d 1) :=
    InteriorCutComponents.isConnected_actual_prism_slice d.prism_homeomorph (by norm_num)
  obtain ⟨aMinus, aPlus, hMinusA, hPlusA, hall⟩ :=
    InteriorCutComponents.exists_two_components_of_actual_prism
      d.cut hNc d.restoration.symm d.prism_homeomorph d.intersection_eq
  have hne : aMinus ≠ aPlus := by
    intro he
    subst aPlus
    have heq : d.cut.space = (connectedComponentComplex d.cut aMinus).space := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨b, hxb⟩ := mem_iUnion.mp
          ((iUnion_connectedComponentComplex_space d.cut).symm.subset hx)
        rcases hall b with hb | hb <;> simpa only [hb] using hxb
      · exact ActualCoreComponents.component_subset d.cut aMinus
    apply hsep
    rw [heq]
    exact isConnected_connectedComponentComplex_space d.cut aMinus
  have hmeet : (affectedSurface d c ∩
      (connectedComponentComplex d.cut a).space).Nonempty := by
    rcases hall a with rfl | rfl
    · obtain ⟨x, hx⟩ := hMinusConn.nonempty
      exact ⟨x, hMinus hx, hMinusA hx⟩
    · obtain ⟨x, hx⟩ := hPlusConn.nonempty
      exact ⟨x, hPlus hx, hPlusA hx⟩
  rcases exists_actual_essential_capping_cases hN hdim d c hboundary hnon with hs | hs
  · obtain ⟨s⟩ := hs
    have hconn : IsConnected (affectedSurface d c) := s.space_eq ▸ s.connected
    obtain ⟨x, hx⟩ := hMinusConn.nonempty
    have hsub : affectedSurface d c ⊆
        (connectedComponentComplex d.cut aMinus).space :=
      MixedCoreDiskGeometry.connected_subset_component_of_meets
        d.cut aMinus hconn hAff ⟨x, hMinus hx, hMinusA hx⟩
    obtain ⟨y, hy⟩ := hPlusConn.nonempty
    exact (disjoint_left.mp
      (pairwise_disjoint_connectedComponentComplex_space d.cut hne)
      (hsub (hPlus hy)) (hPlusA hy)).elim
  · obtain ⟨s⟩ := hs
    letI : Finite s.left.faces := s.left_finite.to_subtype
    letI : Finite s.right.faces := s.right_finite.to_subtype
    have finish (P Q : Set E)
        (hPc : IsConnected P) (hPcl : IsClosed P) (hQcl : IsClosed Q)
        (hPQ : P ∪ Q = affectedSurface d c) (hdis : Disjoint P Q)
        (hnot : ¬ IsPLSphere 2 P)
        (hx : (P ∩ (connectedComponentComplex d.cut a).space).Nonempty) :
        ∃ j : ConnectedComponents
            (boundaryComplex 3 (connectedComponentComplex d.cut a)).space,
          ¬ IsPLSphere 2 (connectedComponentComplex
            (boundaryComplex 3 (connectedComponentComplex d.cut a)) j).space := by
      have hPR : Disjoint P (rest ∪ Q) := by
        apply disjoint_left.mpr
        rintro x hxP (hxR | hxQ)
        · exact disjoint_left.mp hapart hxR (hPQ.subset (Or.inl hxP))
        · exact disjoint_left.mp hdis hxP hxQ
      have hpartition : P ∪ (rest ∪ Q) = (boundaryComplex 3 d.cut).space := by
        rw [union_left_comm, hPQ]
        exact hcover.symm
      obtain ⟨j, hj⟩ := boundary_component_eq_of_closed_partition d.cut a
        P (rest ∪ Q) hPc hPcl (hrest.union hQcl) hPR hpartition hx
      refine ⟨j, ?_⟩
      rw [hj]
      exact hnot
    obtain ⟨x, hxAff, hxa⟩ := hmeet
    rcases s.space_eq.symm.subset hxAff with hxL | hxR
    · exact finish s.left.space s.right.space s.left_connected
        (isPolyhedron_space s.left).isClosed (isPolyhedron_space s.right).isClosed
        s.space_eq s.disjoint s.left_nonsphere ⟨x, hxL, hxa⟩
    · have hswap : s.right.space ∪ s.left.space = affectedSurface d c := by
        rw [union_comm]
        exact s.space_eq
      exact finish s.right.space s.left.space s.right_connected
        (isPolyhedron_space s.right).isClosed (isPolyhedron_space s.left).isClosed
        hswap s.disjoint.symm s.right_nonsphere ⟨x, hxR, hxa⟩

end RauzyN4.ActualCutNonsphericalBoundary
