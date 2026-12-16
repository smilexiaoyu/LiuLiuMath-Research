import RauzyN4.PinnedLoopCompatible

/-!
# The actual union of a PL three-manifold and an exterior two-handle

This module uses the fixed library already loaded by `PinnedLoopCompatible`.
The gluing argument is a partial-boundary version of the vertex-link proof in
`DifferentialGeometry/Topology/PiecewiseLinear/BoundaryGluing.lean`.
At a seam vertex, two PL two-balls meet along either a PL circle or a PL arc.
The existing sphere-gluing and boundary-arc-gluing theorems settle those cases.

The final statements concern the literal set `N.space ∪ B`.  They consume the
actual prism and whole-core intersection returned by exterior disk thickening;
they do not assume that the union is already a manifold.

Scratch candidate: native Lean checking is performed by the checkpoint owner.
-/

open Set
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorHandleUnionGeometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Inclusion of carriers of two subcomplexes of one complex gives inclusion of
their faces.  The interior point of a simplex detects its unique carrier face. -/
private theorem faces_subset_of_common_ambient
    (A B K : Geometry.SimplicialComplex ℝ E)
    (hAK : A.faces ⊆ K.faces) (hBK : B.faces ⊆ K.faces)
    (hAB : A.space ⊆ B.space) : A.faces ⊆ B.faces := by
  intro s hs
  have hcent := centroid_mem_openSimplex_of_mem_faces K s (hAK hs)
  exact mem_faces_of_mem_openSimplex_of_mem_space hBK (hAK hs) hcent
    (hAB (A.convexHull_subset_space hs (openSimplex_subset_convexHull s hcent)))

open Classical in
/-- Glue two PL three-manifolds along a PL surface with boundary contained in
both boundaries.  This theorem proves the union-manifold obligation by links. -/
theorem isCombinatorialManifoldWithBoundary_unionComplex_three
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (h : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)))
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hI : IsCombinatorialManifoldWithBoundary 2 (intersectionComplex K L))
    (hIK : K.space ∩ L.space ⊆ (boundaryComplex 3 K).space)
    (hIL : K.space ∩ L.space ⊆ (boundaryComplex 3 L).space) :
    IsCombinatorialManifoldWithBoundary 3 (unionComplex K L h) := by
  classical
  have hIfK : (intersectionComplex K L).faces ⊆ (boundaryComplex 3 K).faces :=
    faces_subset_of_common_ambient (intersectionComplex K L) (boundaryComplex 3 K) K
      (fun _ hs => hs.1) (boundaryComplex_faces_subset 3 K)
      (by rw [intersectionComplex_space K L h]; exact hIK)
  have hIfL : (intersectionComplex K L).faces ⊆ (boundaryComplex 3 L).faces :=
    faces_subset_of_common_ambient (intersectionComplex K L) (boundaryComplex 3 L) L
      (fun _ hs => hs.2) (boundaryComplex_faces_subset 3 L)
      (by rw [intersectionComplex_space K L h]; exact hIL)
  intro v hv
  change {v} ∈ K.faces ∪ L.faces at hv
  by_cases hvK : {v} ∈ K.faces
  · by_cases hvL : {v} ∈ L.faces
    · have hvI : {v} ∈ (intersectionComplex K L).faces := ⟨hvK, hvL⟩
      have hballK : IsPLBall 2 (SimplicialComplex.geometricLink K {v}).space := by
        simpa using ((hK.mem_boundaryComplex_faces_iff K).mp (hIfK hvI)).2.2
      have hballL : IsPLBall 2 (SimplicialComplex.geometricLink L {v}).space := by
        simpa using ((hL.mem_boundaryComplex_faces_iff L).mp (hIfL hvI)).2.2
      have hlinkCompat : ∀ s ∈ (SimplicialComplex.geometricLink K {v}).faces,
          ∀ t ∈ (SimplicialComplex.geometricLink L {v}).faces,
          convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
            convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
        intro s hs t ht
        exact h s (geometricLink_faces_subset K {v} hs)
          t (geometricLink_faces_subset L {v} ht)
      have hinter : (SimplicialComplex.geometricLink K {v}).space ∩
          (SimplicialComplex.geometricLink L {v}).space =
            (SimplicialComplex.geometricLink (intersectionComplex K L) {v}).space := by
        rw [geometricLink_intersectionComplex]
        exact (intersectionComplex_space _ _ hlinkCompat).symm
      have hlinkIK :
          (SimplicialComplex.geometricLink (intersectionComplex K L) {v}).space ⊆
            (boundaryComplex 2 (SimplicialComplex.geometricLink K {v})).space := by
        rw [← geometricLink_boundaryComplex 2 K v]
        exact space_mono_of_faces_subset
          (fun _ hs => ⟨hs.1, hs.2.1, hIfK hs.2.2⟩)
      have hlinkIL :
          (SimplicialComplex.geometricLink (intersectionComplex K L) {v}).space ⊆
            (boundaryComplex 2 (SimplicialComplex.geometricLink L {v})).space := by
        rw [← geometricLink_boundaryComplex 2 L v]
        exact space_mono_of_faces_subset
          (fun _ hs => ⟨hs.1, hs.2.1, hIfL hs.2.2⟩)
      change IsPLSphere 2 (SimplicialComplex.geometricLink (unionComplex K L h) {v}).space ∨
        IsPLBall 2 (SimplicialComplex.geometricLink (unionComplex K L h) {v}).space
      rw [geometricLink_space_unionComplex]
      rcases hI v hvI with hcircle | harc
      · left
        apply isPLSphere_union_of_isPLBall _ _ hballK hballL
        · exact hinter.trans (eq_of_subset_of_isPLSphere hcircle
            (isPLSphere_boundaryComplex_space_of_isPLBall _ hballK) hlinkIK)
        · exact hinter.trans (eq_of_subset_of_isPLSphere hcircle
            (isPLSphere_boundaryComplex_space_of_isPLBall _ hballL) hlinkIL)
      · right
        apply isPLBall_union_of_boundary_arc_of_ambient _ _ hballK hballL
        · rw [hinter]
          exact harc
        · rw [hinter]
          exact hlinkIK
        · rw [hinter]
          exact hlinkIL
    · rw [geometricLink_unionComplex_of_notMem_right K L h
        (Finset.singleton_nonempty v) hvL]
      exact hK v hvK
  · have hvL : {v} ∈ L.faces := hv.resolve_left hvK
    rw [geometricLink_unionComplex_of_notMem_left K L h
      (Finset.singleton_nonempty v) hvK]
    exact hL v hvL

open Classical in
/-- The gluing result is independent of the initially chosen triangulations.
`I` triangulates the actual intersection and `R` the actual union. -/
theorem isCombinatorialManifoldWithBoundary_of_space_eq_union_three
    (K L I R : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite L.faces] [Finite I.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hI : IsCombinatorialManifoldWithBoundary 2 I)
    (hIspace : I.space = K.space ∩ L.space)
    (hIK : K.space ∩ L.space ⊆ (boundaryComplex 3 K).space)
    (hIL : K.space ∩ L.space ⊆ (boundaryComplex 3 L).space)
    (hR : R.space = K.space ∪ L.space) :
    IsCombinatorialManifoldWithBoundary 3 R := by
  classical
  obtain ⟨T, hTfin, -, hTK, hTL⟩ := exists_simplicialComplex_space_union K L
  letI : Finite T.faces := hTfin.to_subtype
  let A := restrict T K.space
  let B := restrict T L.space
  letI : Finite A.faces := (restrict_faces_finite T K.space).to_subtype
  letI : Finite B.faces := (restrict_faces_finite T L.space).to_subtype
  letI : Finite (intersectionComplex A B).faces :=
    ((Set.toFinite A.faces).subset (fun _ hs => hs.1)).to_subtype
  have hA : IsCombinatorialManifoldWithBoundary 3 A := hK.of_isSubdivision hTK
  have hB : IsCombinatorialManifoldWithBoundary 3 B := hL.of_isSubdivision hTL
  have hcompat : ∀ s ∈ A.faces, ∀ t ∈ B.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    intro s hs t ht
    exact T.inter_subset_convexHull hs.1 ht.1
  have hABspace : (intersectionComplex A B).space = I.space := by
    rw [intersectionComplex_space A B hcompat, hTK.space_eq, hTL.space_eq, hIspace]
  have hAB : IsCombinatorialManifoldWithBoundary 2 (intersectionComplex A B) := by
    apply hI.of_isPLHomeomorphOn (f := id)
    rw [hABspace]
    exact (isPolyhedron_space I).isPLHomeomorphOn_id
  have hAbd : A.space ∩ B.space ⊆ (boundaryComplex 3 A).space := by
    rw [hTK.space_eq, hTL.space_eq, boundaryComplex_space_of_isSubdivision K A hK hTK]
    exact hIK
  have hBbd : A.space ∩ B.space ⊆ (boundaryComplex 3 B).space := by
    rw [hTK.space_eq, hTL.space_eq, boundaryComplex_space_of_isSubdivision L B hL hTL]
    exact hIL
  have hU := isCombinatorialManifoldWithBoundary_unionComplex_three
    A B hcompat hA hB hAB hAbd hBbd
  have hid : IsPLHomeomorphOn (id : E → E) (unionComplex A B hcompat).space R.space := by
    rw [unionComplex_space, hTK.space_eq, hTL.space_eq, ← hR]
    exact (isPolyhedron_space R).isPLHomeomorphOn_id
  exact hU.of_isPLHomeomorphOn hid

/-- A PL image of a circle times a nondegenerate closed interval is a PL
surface with boundary, for any finite triangulation of that actual image. -/
theorem isCombinatorialManifoldWithBoundary_two_of_pl_circle_prism
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set F} (hS : IsPLSphere 1 S) {a b : ℝ} (hab : a < b)
    {W : Set E} {f : F × ℝ → E}
    (hf : IsPLHomeomorphOn f (S ×ˢ Icc a b) W)
    (A : Geometry.SimplicialComplex ℝ E) [Finite A.faces]
    (hAspace : A.space = W) : IsCombinatorialManifoldWithBoundary 2 A := by
  classical
  obtain ⟨K, hKfin, hKspace⟩ := hS.isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hKsphere : IsPLSphere 1 K.space := hKspace.symm ▸ hS
  have hK : IsCombinatorialManifoldWithBoundary 1 K :=
    hKsphere.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
  obtain ⟨T, hTfin, hTspace⟩ :=
    ((isPolyhedron_space K).prod (isPLBall_Icc hab).isPolyhedron).exists_simplicialComplex
  letI : Finite T.faces := hTfin.to_subtype
  have hT : IsCombinatorialManifoldWithBoundary 2 T := hK.prod_Icc_one K hab T hTspace
  apply hT.of_isPLHomeomorphOn (f := f)
  rw [hTspace, hKspace, hAspace]
  exact hf

open Classical in
/-- The complete union-manifold conclusion for the actual exterior prism.
Every premise is supplied by the accepted exterior disk thickening theorem,
apart from the freely chosen finite triangulation `R` of the union. -/
theorem isCombinatorialManifoldWithBoundary_three_of_exterior_prism
    (N R : Geometry.SimplicialComplex ℝ E) [Finite N.faces] [Finite R.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3)
    {B W : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hB : IsPLBall 3 B) (hBN : B ∩ N.space = W)
    (hWN : W ⊆ frontier N.space) (hWB : W ⊆ frontier B)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hR : R.space = N.space ∪ B) : IsCombinatorialManifoldWithBoundary 3 R := by
  classical
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  have hinterval : IsPLBall 1 (Icc (-1 : ℝ) 1) := isPLBall_Icc (by norm_num)
  have hsidepoly := hcircle.isPolyhedron.prod hinterval.isPolyhedron
  have hsideSub : stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1 ⊆
      stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (fun _ hx => hx.1) Subset.rfl
  have hfW : IsPLHomeomorphOn f (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) W := by
    rw [hW]
    exact hf.restrict hsidepoly hsideSub
  have hWpoly : IsPolyhedron W := by
    rw [hW]
    exact hsidepoly.image_of_isPiecewiseAffineOn hfW.isPiecewiseAffineOn hfW.bijOn.injOn
  obtain ⟨L, hLfin, hLspace⟩ := hB.isPolyhedron.exists_simplicialComplex
  letI : Finite L.faces := hLfin.to_subtype
  have hLball : IsPLBall 3 L.space := hLspace.symm ▸ hB
  have hL : IsCombinatorialManifoldWithBoundary 3 L :=
    hLball.isCombinatorialManifoldWithBoundary
  obtain ⟨I, hIfin, hIspace⟩ := hWpoly.exists_simplicialComplex
  letI : Finite I.faces := hIfin.to_subtype
  have hI : IsCombinatorialManifoldWithBoundary 2 I :=
    isCombinatorialManifoldWithBoundary_two_of_pl_circle_prism hcircle
      (by norm_num) hfW I hIspace
  have hmeet : N.space ∩ L.space = W := by
    rw [hLspace, inter_comm, hBN]
  apply isCombinatorialManifoldWithBoundary_of_space_eq_union_three N L I R hN hL hI
  · exact hIspace.trans hmeet.symm
  · rw [hmeet, ← frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
    exact hWN
  · rw [hmeet, ← frontier_space_eq_boundaryComplex_space_of_finrank hdim L hL, hLspace]
    exact hWB
  · simpa only [hLspace] using hR

open Classical in
/-- In particular the literal union admits a finite PL three-manifold
triangulation, without an additional manifold or attachment hypothesis. -/
theorem exists_isCombinatorialManifoldWithBoundary_space_union_exterior_prism
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3)
    {B W : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hB : IsPLBall 3 B) (hBN : B ∩ N.space = W)
    (hWN : W ⊆ frontier N.space) (hWB : W ⊆ frontier B)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 R ∧ R.space = N.space ∪ B := by
  obtain ⟨R, hRfin, hRspace⟩ :=
    ((isPolyhedron_space N).union hB.isPolyhedron).exists_simplicialComplex
  letI : Finite R.faces := hRfin.to_subtype
  exact ⟨R, hRfin,
    isCombinatorialManifoldWithBoundary_three_of_exterior_prism N R hN hdim
      hB hBN hWN hWB hf hW hRspace, hRspace⟩

end RauzyN4.ExteriorHandleUnionGeometry
