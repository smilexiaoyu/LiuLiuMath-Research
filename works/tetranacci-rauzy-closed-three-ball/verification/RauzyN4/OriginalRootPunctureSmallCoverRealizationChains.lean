import RauzyN4.OriginalRootPunctureSmallCoverRealizationGeometry

/-! An actual degree-one chain homotopy on selected-cover-small chains:
  boundary(correction(c)) = R(F(c)) - c - connectorMap(boundary(c)).
The connector is selected once per ACTUAL point, so all face terms agree. -/
noncomputable section
open Set CategoryTheory AlgebraicTopology ContinuousMap Module
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
namespace SmallCoverRealization
set_option autoImplicit false
set_option maxHeartbeats 10000000
variable {r : Fin 12} {x : rootContact r} {K : Set (Puncture r x)}
variable (D : CompactAvoidingCofaceCover K)

abbrev sourcePoint (σ : integralSingularSimplex 1 (Puncture r x)) :=
  DifferentialGeometry.Topology.simplexSourceVertex σ
abbrev targetPoint (σ : integralSingularSimplex 1 (Puncture r x)) :=
  DifferentialGeometry.Topology.simplexTargetVertex σ

def connectorMap : (integralSingularChains (Puncture r x)).X 0 →ₗ[ℤ]
    (integralSingularChains (Puncture r x)).X 1 :=
  (integralSingularChainBasis 0 (Puncture r x)).constr
    (M' := (integralSingularChains (Puncture r x)).X 1) ℕ
    (fun σ => connectorValue D (CompactAvoidingCofaceCover.zeroPoint σ))

theorem connectorMap_simplex (σ : integralSingularSimplex 0 (Puncture r x)) :
    connectorMap D (integralSimplexChain 0 σ) =
      connectorValue D (CompactAvoidingCofaceCover.zeroPoint σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 0 (Puncture r x)).constr_basis ℕ _ σ

theorem connectorMap_simplex_boundary (σ : integralSingularSimplex 1 (Puncture r x)) :
    connectorMap D ((integralSingularChains (Puncture r x)).d 1 0
      (integralSimplexChain 1 σ)) =
      connectorValue D (targetPoint σ) - connectorValue D (sourcePoint σ) := by
  rw [integralSimplexChain_boundary_one, map_sub, connectorMap_simplex, connectorMap_simplex]
  rfl

variable (σ : integralSingularSimplex 1 (Puncture r x)) (B : D.Vertex)
variable (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B)

include hσ in
theorem sourcePoint_mem : sourcePoint σ ∈ D.openSet B := by
  have h := D.simplexOnePathPoint_mem σ B hσ 0
  change integralSimplexPath σ 0 ∈ D.openSet B at h
  rw [(integralSimplexPath σ).source] at h
  exact h

include hσ in
theorem targetPoint_mem : targetPoint σ ∈ D.openSet B := by
  have h := D.simplexOnePathPoint_mem σ B hσ 1
  change integralSimplexPath σ 1 ∈ D.openSet B at h
  rw [(integralSimplexPath σ).target] at h
  exact h

theorem canonicalVertex_eq_of_point_eq (y z : Puncture r x)
    (hy : Covered D y) (hz : z ∈ D.openSet B) (h : y = z) :
    canonicalVertex D y hy = D.pointVertex z B hz := by
  subst z
  exact canonicalVertex_eq D y hy B hz

theorem canonicalVertex_source (hy : Covered D (sourcePoint σ)) :
    canonicalVertex D (sourcePoint σ) hy = (D.simplexEdge σ B hσ).a := by
  apply canonicalVertex_eq_of_point_eq D B
  exact (integralSimplexPath σ).source.symm

theorem canonicalVertex_target (hy : Covered D (targetPoint σ)) :
    canonicalVertex D (targetPoint σ) hy = (D.simplexEdge σ B hσ).b := by
  apply canonicalVertex_eq_of_point_eq D B
  exact (integralSimplexPath σ).target.symm

include hσ in
theorem realized_edge_carried :
    hitEdgeChainMap r x D.HitDepth (D.edgeChainMap (integralSimplexChain 1 σ)) ∈
      integralSingularChainsIn 1 (D.envelope B) := by
  rw [D.edgeChainMap_simplex_of_small σ B hσ]
  rw [show hitEdgeChainMap r x D.HitDepth (Finsupp.single (D.simplexEdge σ B hσ) 1) =
    hitEdgeChainValue (D.simplexEdge σ B hσ) from linearCombination_single_one_int _ _]
  apply pathChain_carried
  intro t
  have hsub : (hitEdgeJoinRootLabel (D.simplexEdge σ B hσ)).val ⊆ B.val.val :=
    Finset.union_subset (D.simplexSourceBelow σ B hσ) (D.simplexTargetBelow σ B hσ)
  exact envelope_mono hsub (hitEdgeRootPath_mem (D.simplexEdge σ B hσ) t)

def edgeDefect : (integralSingularChains (Puncture r x)).X 1 :=
  hitEdgeChainMap r x D.HitDepth (D.edgeChainMap (integralSimplexChain 1 σ)) -
    integralSimplexChain 1 σ - connectorMap D
      ((integralSingularChains (Puncture r x)).d 1 0 (integralSimplexChain 1 σ))

include hσ in
theorem edgeDefect_carried : edgeDefect D σ ∈ integralSingularChainsIn 1 (D.envelope B) := by
  have hs : integralSimplexChain 1 σ ∈ integralSingularChainsIn 1 (D.envelope B) :=
    Submodule.subset_span ⟨σ, hσ.trans (D.openSet_subset_envelope B), rfl⟩
  unfold edgeDefect
  rw [connectorMap_simplex_boundary]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (realized_edge_carried D σ B hσ) hs)
    (Submodule.sub_mem _ (connectorValue_carried D _ B (targetPoint_mem D σ B hσ))
      (connectorValue_carried D _ B (sourcePoint_mem D σ B hσ)))

include hσ in
theorem edgeDefect_cycle :
    (integralSingularChains (Puncture r x)).d 1 0 (edgeDefect D σ) = 0 := by
  have hs : Covered D (sourcePoint σ) := ⟨B, sourcePoint_mem D σ B hσ⟩
  have ht : Covered D (targetPoint σ) := ⟨B, targetPoint_mem D σ B hσ⟩
  have hr : (integralSingularChains (Puncture r x)).d 1 0
      (hitEdgeChainMap r x D.HitDepth (D.edgeChainMap (integralSimplexChain 1 σ))) =
        integralVertexChain (hitVertexAnchor (D.simplexEdge σ B hσ).b) -
          integralVertexChain (hitVertexAnchor (D.simplexEdge σ B hσ).a) := by
    rw [D.edgeChainMap_simplex_of_small σ B hσ]
    rw [show hitEdgeChainMap r x D.HitDepth (Finsupp.single (D.simplexEdge σ B hσ) 1) =
      hitEdgeChainValue (D.simplexEdge σ B hσ) from linearCombination_single_one_int _ _]
    exact integralPathChain_boundary (hitEdgePath (D.simplexEdge σ B hσ))
  have hb : (integralSingularChains (Puncture r x)).d 1 0 (integralSimplexChain 1 σ) =
      integralVertexChain (targetPoint σ) - integralVertexChain (sourcePoint σ) := by
    rw [← integralPathChain_simplexPath σ, integralPathChain_boundary]
    rfl
  unfold edgeDefect
  rw [map_sub, map_sub, hr, hb]
  rw [← hb, connectorMap_simplex_boundary, map_sub,
    connectorValue_boundary D _ ht, connectorValue_boundary D _ hs,
    canonicalVertex_target D σ B hσ ht, canonicalVertex_source D σ B hσ hs]
  rw [hb]
  abel

include hσ in
theorem edgeDefect_bounds :
    ∃ b : (integralSingularChains (Puncture r x)).X 2,
      (integralSingularChains (Puncture r x)).d 2 1 b = edgeDefect D σ := by
  letI : SimplyConnectedSpace (D.envelope B) :=
    avoidingEnvelope_simplyConnected D.HitDepth B.val (D.envelope_avoids_deleted B)
  exact carried_cycle_bounds (D.envelope B) _ (edgeDefect_carried D σ B hσ)
    (edgeDefect_cycle D σ B hσ)


def simplexCorrection : (integralSingularChains (Puncture r x)).X 2 := by
  classical
  exact if hs : D.SimplexSmall 1 σ then
    Classical.choose (edgeDefect_bounds D σ (D.simplexUpper σ hs) (D.simplexUpper_spec σ hs))
  else 0

include hσ in
theorem simplexCorrection_boundary :
    (integralSingularChains (Puncture r x)).d 2 1 (simplexCorrection D σ) = edgeDefect D σ := by
  classical
  have hs : D.SimplexSmall 1 σ := ⟨B,hσ⟩
  simp only [simplexCorrection, dif_pos hs]
  exact Classical.choose_spec
    (edgeDefect_bounds D σ (D.simplexUpper σ hs) (D.simplexUpper_spec σ hs))

def correctionMap : (integralSingularChains (Puncture r x)).X 1 →ₗ[ℤ]
    (integralSingularChains (Puncture r x)).X 2 :=
  (integralSingularChainBasis 1 (Puncture r x)).constr
    (M' := (integralSingularChains (Puncture r x)).X 2) ℕ (simplexCorrection D)

theorem correctionMap_simplex :
    correctionMap D (integralSimplexChain 1 σ) = simplexCorrection D σ := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 1 (Puncture r x)).constr_basis ℕ _ σ

/-- The actual degree-one homotopy equation. Smallness is retained explicitly. -/
theorem chain_homotopy_on_small (c : (integralSingularChains (Puncture r x)).X 1)
    (hc : c ∈ integralSingularSmallChains 1 D.openSet) :
    (integralSingularChains (Puncture r x)).d 2 1 (correctionMap D c) =
      hitEdgeChainMap r x D.HitDepth (D.edgeChainMap c) - c -
        connectorMap D ((integralSingularChains (Puncture r x)).d 1 0 c) := by
  exact SmallCoverBoundary.linear_maps_agree_on_small D 1
    (((integralSingularChains (Puncture r x)).d 2 1).hom.comp (correctionMap D))
    (((hitEdgeChainMap r x D.HitDepth).comp D.edgeChainMap - LinearMap.id) -
      (connectorMap D).comp ((integralSingularChains (Puncture r x)).d 1 0).hom)
    (fun τ C hτ => by
      change (integralSingularChains (Puncture r x)).d 2 1
        (correctionMap D (integralSimplexChain 1 τ)) = edgeDefect D τ
      rw [correctionMap_simplex]
      exact simplexCorrection_boundary D τ C hτ) c hc

theorem cycle_comparison_boundary (z : integralSingularCycles 0 (Puncture r x))
    (hz : z.val ∈ integralSingularSmallChains 1 D.openSet) :
    (integralSingularChains (Puncture r x)).d 2 1 (correctionMap D z.val) =
      hitEdgeChainMap r x D.HitDepth (D.edgeChainMap z.val) - z.val := by
  have h := chain_homotopy_on_small D z.val hz
  rw [show (integralSingularChains (Puncture r x)).d 1 0 z.val = 0 from z.property,
    map_zero, sub_zero] at h
  exact h

/-- Realizing the exact-hit discretization of ANY small original cycle
recovers its SAME original singular H1 class. No point-type assumption. -/
theorem smallCycle_realization_class (z : integralSingularCycles 0 (Puncture r x))
    (hz : z.val ∈ integralSingularSmallChains 1 D.openSet) :
    integralSingularCycleClass 0 (Puncture r x)
      (hitCycleMap r x D.HitDepth (SmallCoverBoundary.smallCycleToHitCycle D z hz)) =
      integralSingularCycleClass 0 (Puncture r x) z := by
  apply integralSingularCycleClass_eq_of_sub_mem_range 0
  exact ⟨correctionMap D z.val, cycle_comparison_boundary D z hz⟩

theorem smallCycleToHitClass_realization (z : integralSingularCycles 0 (Puncture r x))
    (hz : z.val ∈ integralSingularSmallChains 1 D.openSet) :
    hitNerveToSingularH1 r x D.HitDepth (SmallCoverBoundary.smallCycleToHitClass D z hz) =
      integralSingularCycleClass 0 (Puncture r x) z := by
  exact smallCycle_realization_class D z hz

end SmallCoverRealization
end RauzyN4.PunctureGeometry
