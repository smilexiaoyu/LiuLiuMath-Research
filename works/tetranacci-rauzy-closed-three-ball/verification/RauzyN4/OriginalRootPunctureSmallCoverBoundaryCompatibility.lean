import RauzyN4.OriginalRootPunctureSmallCoverChainMaps
import DifferentialGeometry.Topology.Homology.HurewiczOneKernel
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SmallChains
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexBoundary

/-! Boundary compatibility for actual selected-cover-small singular chains.
The maps need not commute with boundaries outside the small subcomplex.
All vertices and faces belong to the unchanged original punctured root. -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Module
open scoped Simplicial
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
namespace SmallCoverBoundary
set_option autoImplicit false
set_option maxHeartbeats 8000000

private theorem face_range_subset {X : Type} [TopologicalSpace X]
    (n : ℕ) (σ : integralSingularSimplex (n + 1) X) (i : Fin (n + 2)) :
    range (integralSingularSimplexEquiv n X
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) ⊆
        range (integralSingularSimplexEquiv (n + 1) X σ) := by
  rintro y ⟨s, rfl⟩
  refine ⟨stdSimplex.map (Fin.succAbove i) s, ?_⟩
  change
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌) σ)
        (stdSimplex.map (Fin.succAbove i) s) =
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
        ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) s
  rw [TopCat.toSSetObjEquiv_δ_apply]

variable {r : Fin 12} {x : rootContact r} {K : Set (Puncture r x)}
variable (D : CompactAvoidingCofaceCover K)

theorem face_mem_cover (n : ℕ)
    (σ : integralSingularSimplex (n + 1) (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv (n + 1) (Puncture r x) σ) ⊆ D.openSet B)
    (i : Fin (n + 2)) :
    range (integralSingularSimplexEquiv n (Puncture r x)
      ((TopCat.toSSet.obj (TopCat.of (Puncture r x))).δ i σ)) ⊆ D.openSet B :=
  (face_range_subset n σ i).trans hσ

private theorem same_point_vertex (a b : Puncture r x) (hab : a = b)
    (B C : D.Vertex) (ha : a ∈ D.openSet B) (hb : b ∈ D.openSet C) :
    D.pointVertex a B ha = D.pointVertex b C hb := by
  subst b
  exact D.pointVertex_eq_of_same_point a B C ha hb

private theorem zero_face0_point (σ : integralSingularSimplex 1 (Puncture r x)) :
    CompactAvoidingCofaceCover.zeroPoint
        ((TopCat.toSSet.obj (TopCat.of (Puncture r x))).δ 0 σ) =
      CompactAvoidingCofaceCover.simplexOnePathPoint σ 1 :=
  (integralSimplexPath σ).target.symm

private theorem zero_face1_point (σ : integralSingularSimplex 1 (Puncture r x)) :
    CompactAvoidingCofaceCover.zeroPoint
        ((TopCat.toSSet.obj (TopCat.of (Puncture r x))).δ 1 σ) =
      CompactAvoidingCofaceCover.simplexOnePathPoint σ 0 :=
  (integralSimplexPath σ).source.symm

private theorem vertex_map_face0
    (σ : integralSingularSimplex 1 (Puncture r x)) (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B) :
    D.vertexChainMap (integralSimplexChain 0
      ((TopCat.toSSet.obj (TopCat.of (Puncture r x))).δ 0 σ)) =
        Finsupp.single (D.simplexTargetVertex σ B hσ) 1 := by
  rw [D.vertexChainMap_simplex_of_small _ B (face_mem_cover D 0 σ B hσ 0)]
  apply congrArg (fun v : HitVertex r x D.HitDepth => Finsupp.single v (1 : ℤ))
  change D.pointVertex _ B _ = D.pointVertex _ B _
  exact same_point_vertex D _ _ (zero_face0_point σ) B B _ _

private theorem vertex_map_face1
    (σ : integralSingularSimplex 1 (Puncture r x)) (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B) :
    D.vertexChainMap (integralSimplexChain 0
      ((TopCat.toSSet.obj (TopCat.of (Puncture r x))).δ 1 σ)) =
        Finsupp.single (D.simplexSourceVertex σ B hσ) 1 := by
  rw [D.vertexChainMap_simplex_of_small _ B (face_mem_cover D 0 σ B hσ 1)]
  apply congrArg (fun v : HitVertex r x D.HitDepth => Finsupp.single v (1 : ℤ))
  change D.pointVertex _ B _ = D.pointVertex _ B _
  exact same_point_vertex D _ _ (zero_face1_point σ) B B _ _

theorem edge_square_on_simplex
    (σ : integralSingularSimplex 1 (Puncture r x)) (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B) :
    DowkerOne.d1 (HitRelation r x D.HitDepth)
        (D.edgeChainMap (integralSimplexChain 1 σ)) =
      D.vertexChainMap ((integralSingularChains (Puncture r x)).d 1 0
        (integralSimplexChain 1 σ)) := by
  rw [D.edgeChainMap_simplex_of_small σ B hσ,
    integralSimplexChain_boundary_one, map_sub,
    vertex_map_face0 D σ B hσ, vertex_map_face1 D σ B hσ]
  exact linearCombination_single_one_int _ _

private theorem one_source_point (σ : integralSingularSimplex 1 (Puncture r x)) :
    CompactAvoidingCofaceCover.simplexOnePathPoint σ 0 =
      DifferentialGeometry.Topology.simplexSourceVertex σ :=
  (integralSimplexPath σ).source

private theorem one_target_point (σ : integralSingularSimplex 1 (Puncture r x)) :
    CompactAvoidingCofaceCover.simplexOnePathPoint σ 1 =
      DifferentialGeometry.Topology.simplexTargetVertex σ :=
  (integralSimplexPath σ).target

private theorem relation_edge_ext {A B : Type} {R : A → B → Prop}
    (e f : DowkerOne.Edge R) (ha : e.a = f.a) (hb : e.b = f.b) : e = f := by
  cases e
  cases f
  cases ha
  cases hb
  rfl

private theorem finite_face0
    (σ : integralSingularSimplex 2 (Puncture r x)) (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆ D.openSet B) :
    D.simplexEdge ((TopCat.toSSet.obj (TopCat.of (Puncture r x))).δ 0 σ)
        B (face_mem_cover D 1 σ B hσ 0) =
      (D.simplexTriangle σ B hσ).bc (HitRelation r x D.HitDepth) := by
  apply relation_edge_ext
  · change D.pointVertex _ B _ = D.pointVertex _ B _
    apply same_point_vertex D
    exact (one_source_point _).trans
      (DifferentialGeometry.Topology.simplexSourceVertex_delta_zero σ)
  · change D.pointVertex _ B _ = D.pointVertex _ B _
    apply same_point_vertex D
    exact (one_target_point _).trans
      (DifferentialGeometry.Topology.simplexTargetVertex_delta_zero σ)

private theorem finite_face1
    (σ : integralSingularSimplex 2 (Puncture r x)) (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆ D.openSet B) :
    D.simplexEdge ((TopCat.toSSet.obj (TopCat.of (Puncture r x))).δ 1 σ)
        B (face_mem_cover D 1 σ B hσ 1) =
      (D.simplexTriangle σ B hσ).ac (HitRelation r x D.HitDepth) := by
  apply relation_edge_ext
  · change D.pointVertex _ B _ = D.pointVertex _ B _
    apply same_point_vertex D
    exact (one_source_point _).trans
      (DifferentialGeometry.Topology.simplexSourceVertex_delta_one σ)
  · change D.pointVertex _ B _ = D.pointVertex _ B _
    apply same_point_vertex D
    exact (one_target_point _).trans
      (DifferentialGeometry.Topology.simplexTargetVertex_delta_one σ)

private theorem finite_face2
    (σ : integralSingularSimplex 2 (Puncture r x)) (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆ D.openSet B) :
    D.simplexEdge ((TopCat.toSSet.obj (TopCat.of (Puncture r x))).δ 2 σ)
        B (face_mem_cover D 1 σ B hσ 2) =
      (D.simplexTriangle σ B hσ).ab (HitRelation r x D.HitDepth) := by
  apply relation_edge_ext
  · change D.pointVertex _ B _ = D.pointVertex _ B _
    apply same_point_vertex D
    exact (one_source_point _).trans
      (DifferentialGeometry.Topology.simplexSourceVertex_delta_two σ)
  · change D.pointVertex _ B _ = D.pointVertex _ B _
    apply same_point_vertex D
    exact (one_target_point _).trans
      (DifferentialGeometry.Topology.simplexTargetVertex_delta_two σ)

theorem triangle_square_on_simplex
    (σ : integralSingularSimplex 2 (Puncture r x)) (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆ D.openSet B) :
    DowkerOne.d2 (HitRelation r x D.HitDepth)
        (D.triangleChainMap (integralSimplexChain 2 σ)) =
      D.edgeChainMap ((integralSingularChains (Puncture r x)).d 2 1
        (integralSimplexChain 2 σ)) := by
  rw [D.triangleChainMap_simplex_of_small σ B hσ,
    integralSimplexChain_boundary_two, map_add, map_sub,
    D.edgeChainMap_simplex_of_small _ B (face_mem_cover D 1 σ B hσ 0),
    D.edgeChainMap_simplex_of_small _ B (face_mem_cover D 1 σ B hσ 1),
    D.edgeChainMap_simplex_of_small _ B (face_mem_cover D 1 σ B hσ 2),
    finite_face0 D σ B hσ, finite_face1 D σ B hσ, finite_face2 D σ B hσ]
  exact linearCombination_single_one_int _ _

/-- The small submodule is generated by small basis simplices; no arbitrary
chain presentation or coefficient cancellation is used as a hypothesis. -/
theorem linear_maps_agree_on_small {M : Type} [AddCommGroup M] [Module ℤ M]
    (n : ℕ)
    (f g : (integralSingularChains (Puncture r x)).X n →ₗ[ℤ] M)
    (hfg : ∀ (σ : integralSingularSimplex n (Puncture r x)) (B : D.Vertex),
      range (integralSingularSimplexEquiv n (Puncture r x) σ) ⊆ D.openSet B →
      f (integralSimplexChain n σ) = g (integralSimplexChain n σ))
    (c : (integralSingularChains (Puncture r x)).X n)
    (hc : c ∈ integralSingularSmallChains n D.openSet) : f c = g c := by
  have hle : integralSingularSmallChains n D.openSet ≤ LinearMap.ker (f - g) := by
    rw [integralSingularSmallChains_eq_span_basis]
    apply Submodule.span_le.mpr
    rintro z ⟨σ, hσ, rfl⟩
    obtain ⟨B, hB⟩ := hσ
    change f (integralSingularChainBasis n (Puncture r x) σ) -
      g (integralSingularChainBasis n (Puncture r x) σ) = 0
    rw [integralSingularChainBasis_apply, sub_eq_zero]
    exact hfg σ B hB
  have he : (f - g) c = 0 := hle hc
  exact sub_eq_zero.mp he

theorem edge_square_on_small
    (c : (integralSingularChains (Puncture r x)).X 1)
    (hc : c ∈ integralSingularSmallChains 1 D.openSet) :
    DowkerOne.d1 (HitRelation r x D.HitDepth) (D.edgeChainMap c) =
      D.vertexChainMap ((integralSingularChains (Puncture r x)).d 1 0 c) := by
  exact linear_maps_agree_on_small D 1
    ((DowkerOne.d1 (HitRelation r x D.HitDepth)).comp D.edgeChainMap)
    (D.vertexChainMap.comp ((integralSingularChains (Puncture r x)).d 1 0).hom)
    (fun σ B hσ => edge_square_on_simplex D σ B hσ) c hc

theorem triangle_square_on_small
    (c : (integralSingularChains (Puncture r x)).X 2)
    (hc : c ∈ integralSingularSmallChains 2 D.openSet) :
    DowkerOne.d2 (HitRelation r x D.HitDepth) (D.triangleChainMap c) =
      D.edgeChainMap ((integralSingularChains (Puncture r x)).d 2 1 c) := by
  exact linear_maps_agree_on_small D 2
    ((DowkerOne.d2 (HitRelation r x D.HitDepth)).comp D.triangleChainMap)
    (D.edgeChainMap.comp ((integralSingularChains (Puncture r x)).d 2 1).hom)
    (fun σ B hσ => triangle_square_on_simplex D σ B hσ) c hc

def smallCycleToHitCycle
    (z : integralSingularCycles 0 (Puncture r x))
    (hz : z.val ∈ integralSingularSmallChains 1 D.openSet) :
    HitRelationCycles r x D.HitDepth :=
  ⟨D.edgeChainMap z.val, by
    change DowkerOne.d1 (HitRelation r x D.HitDepth) (D.edgeChainMap z.val) = 0
    rw [edge_square_on_small D z.val hz]
    have h0 : (integralSingularChains (Puncture r x)).d 1 0 z.val = 0 := z.property
    rw [h0, map_zero]⟩

def smallCycleToHitClass
    (z : integralSingularCycles 0 (Puncture r x))
    (hz : z.val ∈ integralSingularSmallChains 1 D.openSet) :
    hitSimplicialH1 r x D.HitDepth :=
  (DowkerOne.cycleBoundaries (HitRelation r x D.HitDepth)).mkQ
    (smallCycleToHitCycle D z hz)

theorem finite_comparison_boundary
    (b : (integralSingularChains (Puncture r x)).X 2)
    (hb : b ∈ integralSingularSmallChains 2 D.openSet)
    (cold cnew : (integralSingularChains (Puncture r x)).X 1)
    (hboundary : (integralSingularChains (Puncture r x)).d 2 1 b = cnew - cold) :
    DowkerOne.d2 (HitRelation r x D.HitDepth) (D.triangleChainMap b) =
      D.edgeChainMap cnew - D.edgeChainMap cold := by
  rw [triangle_square_on_small D b hb, hboundary, map_sub]

theorem small_comparison_classes_equal
    (b : (integralSingularChains (Puncture r x)).X 2)
    (hb : b ∈ integralSingularSmallChains 2 D.openSet)
    (zold znew : integralSingularCycles 0 (Puncture r x))
    (hold : zold.val ∈ integralSingularSmallChains 1 D.openSet)
    (hnew : znew.val ∈ integralSingularSmallChains 1 D.openSet)
    (hboundary : (integralSingularChains (Puncture r x)).d 2 1 b =
      znew.val - zold.val) :
    smallCycleToHitClass D znew hnew = smallCycleToHitClass D zold hold := by
  unfold smallCycleToHitClass
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero
    (DowkerOne.cycleBoundaries (HitRelation r x D.HitDepth))).mpr
  change D.edgeChainMap znew.val - D.edgeChainMap zold.val ∈
    LinearMap.range (DowkerOne.d2 (HitRelation r x D.HitDepth))
  exact ⟨D.triangleChainMap b,
    finite_comparison_boundary D b hb zold.val znew.val hboundary⟩

end SmallCoverBoundary
end RauzyN4.PunctureGeometry
