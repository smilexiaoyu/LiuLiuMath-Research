import RauzyN4.PinnedLoopCompatible

/-!
Finite three-manifolds may be glued along an actual two-dimensional
boundary subsurface.  At an interior vertex of that subsurface two disk
links glue along their whole boundary circle; at a boundary vertex they
glue along an actual boundary arc.  No manifold conclusion for the union
is supplied as an input.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PartialBoundaryGluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem geometricLink_space_mono
    {K L : Geometry.SimplicialComplex ℝ E}
    (hKL : K.faces ⊆ L.faces) (s : Finset E) :
    (SimplicialComplex.geometricLink K s).space ⊆
      (SimplicialComplex.geometricLink L s).space := by
  apply space_mono_of_faces_subset
  intro t ht
  obtain ⟨hne, hdisj, hmem⟩ := (mem_geometricLink_faces_iff K).mp ht
  exact (mem_geometricLink_faces_iff L).mpr ⟨hne, hdisj, hKL hmem⟩

private theorem empty_link_of_not_vertex
    (K : Geometry.SimplicialComplex ℝ E) {v : E} (hv : {v} ∉ K.faces) :
    (SimplicialComplex.geometricLink K {v}).space = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨s, hs, -⟩ := (SimplicialComplex.geometricLink K {v}).mem_space_iff.mp hx
  exact hv (mem_faces_of_mem_geometricLink K (Finset.singleton_nonempty v) hs)

theorem manifold_union_of_boundary_surface
    (K L B : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite L.faces] [Finite B.faces]
    (hcompat : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)))
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hB : IsCombinatorialManifoldWithBoundary 2 B)
    (hBK : B.faces ⊆ (boundaryComplex 3 K).faces)
    (hBL : B.faces ⊆ (boundaryComplex 3 L).faces)
    (hinter : K.space ∩ L.space = B.space) :
    IsCombinatorialManifoldWithBoundary 3 (unionComplex K L hcompat) := by
  have hIB : intersectionComplex K L = B :=
    eq_of_faces_subset_of_space_eq _ _ K (fun _ hs => hs.1)
      (hBK.trans (boundaryComplex_faces_subset 3 K))
      ((intersectionComplex_space K L hcompat).trans hinter)
  intro v hv
  change {v} ∈ K.faces ∪ L.faces at hv
  rw [geometricLink_space_unionComplex]
  by_cases hvK : {v} ∈ K.faces
  · by_cases hvL : {v} ∈ L.faces
    · have hvB : {v} ∈ B.faces := hIB ▸ ⟨hvK, hvL⟩
      have hballK : IsPLBall 2 (SimplicialComplex.geometricLink K {v}).space := by
        simpa only [Finset.card_singleton, Nat.reduceSub] using
          ((hK.mem_boundaryComplex_faces_iff K).mp (hBK hvB)).2.2
      have hballL : IsPLBall 2 (SimplicialComplex.geometricLink L {v}).space := by
        simpa only [Finset.card_singleton, Nat.reduceSub] using
          ((hL.mem_boundaryComplex_faces_iff L).mp (hBL hvB)).2.2
      letI : Finite (SimplicialComplex.geometricLink K {v}).faces :=
        ((Set.toFinite K.faces).subset (geometricLink_faces_subset K {v})).to_subtype
      letI : Finite (SimplicialComplex.geometricLink L {v}).faces :=
        ((Set.toFinite L.faces).subset (geometricLink_faces_subset L {v})).to_subtype
      have hlinkCompat : ∀ s ∈ (SimplicialComplex.geometricLink K {v}).faces,
          ∀ t ∈ (SimplicialComplex.geometricLink L {v}).faces,
          convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
            convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
        intro s hs t ht
        exact hcompat s (geometricLink_faces_subset K {v} hs)
          t (geometricLink_faces_subset L {v} ht)
      have hlinkInter : (SimplicialComplex.geometricLink K {v}).space ∩
          (SimplicialComplex.geometricLink L {v}).space =
            (SimplicialComplex.geometricLink B {v}).space := by
        rw [← hIB, geometricLink_intersectionComplex]
        exact (intersectionComplex_space _ _ hlinkCompat).symm
      have hlinkBK : (SimplicialComplex.geometricLink B {v}).space ⊆
          (boundaryComplex 2 (SimplicialComplex.geometricLink K {v})).space := by
        rw [← geometricLink_boundaryComplex]
        exact geometricLink_space_mono hBK {v}
      have hlinkBL : (SimplicialComplex.geometricLink B {v}).space ⊆
          (boundaryComplex 2 (SimplicialComplex.geometricLink L {v})).space := by
        rw [← geometricLink_boundaryComplex]
        exact geometricLink_space_mono hBL {v}
      rcases hB v hvB with hsphere | harc
      · have heqK := eq_of_subset_of_isPLSphere_one hsphere
          (isPLSphere_boundaryComplex_space_of_isPLBall _ hballK) hlinkBK
        have heqL := eq_of_subset_of_isPLSphere_one hsphere
          (isPLSphere_boundaryComplex_space_of_isPLBall _ hballL) hlinkBL
        exact Or.inl (isPLSphere_union_of_isPLBall _ _ hballK hballL
          (hlinkInter.trans heqK) (hlinkInter.trans heqL))
      · have harc' : IsPLBall 1 ((SimplicialComplex.geometricLink K {v}).space ∩
            (SimplicialComplex.geometricLink L {v}).space) := hlinkInter.symm ▸ harc
        exact Or.inr (isPLBall_union_of_boundary_arc_of_ambient _ _ hballK hballL
          harc' (hlinkInter.subset.trans hlinkBK) (hlinkInter.subset.trans hlinkBL))
    · rw [empty_link_of_not_vertex L hvL, union_empty]
      exact hK v hvK
  · have hvL : {v} ∈ L.faces := hv.resolve_left hvK
    rw [empty_link_of_not_vertex K hvK, empty_union]
    exact hL v hvL

end RauzyN4.PartialBoundaryGluing
