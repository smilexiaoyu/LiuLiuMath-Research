import RauzyN4.OriginalRootPunctureSmallSimplexHitTriangle
import RauzyN4.OriginalRootPunctureNerveKernelCompactFill
import DifferentialGeometry.Topology.Homology.HurewiczOneAbelianization

/-! A selected-cover-small actual singular 2-chain determines a finite
realized-hit triangle chain at that same original coface scale. Its literal
nerve boundary has an actual punctured-root realization homologous to the
original singular boundary. This is not yet a refinement map from an older
finite stage, nor eventual kernel killing. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.DowkerOne
set_option maxHeartbeats 10000000

namespace SmallChainHitTriangles
variable {r : Fin 12} {x : rootContact r}
variable {c : (integralSingularChains (Puncture r x)).X 2}
variable (D : ChainAvoidingCofaceCarrier 2 c)
variable (hc : c ∈ integralSingularSmallChains 2 D.ambientOpenSet)

abbrev supportSimplex := {σ : integralSingularSimplex 2 (Puncture r x) //
  σ ∈ (integralSingularChainRepr 2 (Puncture r x) c).support}

def supportingVertex (s : supportSimplex (c := c)) : D.Vertex := by
  have hs : integralSingularChainRepr 2 (Puncture r x) c s.val ≠ 0 :=
    Finsupp.mem_support_iff.mp s.property
  exact Classical.choose
    ((integralSingularSmallChains_mem_iff 2 D.ambientOpenSet c).1 hc s.val hs)

theorem supportingVertex_spec (s : supportSimplex (c := c)) :
    range (integralSingularSimplexEquiv 2 (Puncture r x) s.val) ⊆
      D.ambientOpenSet (supportingVertex D hc s) :=
  Classical.choose_spec
    ((integralSingularSmallChains_mem_iff 2 D.ambientOpenSet c).1 hc s.val
      (Finsupp.mem_support_iff.mp s.property))

def supportTriangle (s : supportSimplex (c := c)) :
    DowkerOne.Triangle
      (HitRelation r x (SmallSimplexHitTriangle.selectedDepth D)) :=
  SmallSimplexHitTriangle.smallSimplexTriangle D s.val
    (supportingVertex D hc s) (supportingVertex_spec D hc s)

def triangleChain :
    HitC2 r x (SmallSimplexHitTriangle.selectedDepth D) :=
  (integralSingularChainRepr 2 (Puncture r x) c).support.attach.sum
    (fun s => Finsupp.single (supportTriangle D hc s)
      (integralSingularChainRepr 2 (Puncture r x) c s.val))

def triangleBoundaryCycle :
    HitRelationCycles r x (SmallSimplexHitTriangle.selectedDepth D) :=
  ⟨DowkerOne.d2 (HitRelation r x (SmallSimplexHitTriangle.selectedDepth D))
      (triangleChain D hc),by
    have h := LinearMap.congr_fun
      (DowkerOne.d1_comp_d2 (HitRelation r x
        (SmallSimplexHitTriangle.selectedDepth D))) (triangleChain D hc)
    simpa using h⟩

def triangleFillChain :
    (integralSingularChains (Puncture r x)).X 2 :=
  hitTriangleFillMap r x (SmallSimplexHitTriangle.selectedDepth D)
    (triangleChain D hc)

def comparisonChain :
    (integralSingularChains (Puncture r x)).X 2 :=
  triangleFillChain D hc - c

theorem comparisonChain_boundary :
    (integralSingularChains (Puncture r x)).d 2 1
        (comparisonChain D hc) =
      hitEdgeChainMap r x (SmallSimplexHitTriangle.selectedDepth D)
          (DowkerOne.d2
            (HitRelation r x (SmallSimplexHitTriangle.selectedDepth D))
            (triangleChain D hc)) -
        (integralSingularChains (Puncture r x)).d 2 1 c := by
  rw [comparisonChain,map_sub]
  have h := LinearMap.congr_fun
    (hitTriangleFillMap_boundary r x
      (SmallSimplexHitTriangle.selectedDepth D)) (triangleChain D hc)
  exact congrArg
    (fun q => q - (integralSingularChains (Puncture r x)).d 2 1 c) h

theorem triangleBoundaryCycle_coe :
    (hitCycleMap r x (SmallSimplexHitTriangle.selectedDepth D)
      (triangleBoundaryCycle D hc)).val =
      hitEdgeChainMap r x (SmallSimplexHitTriangle.selectedDepth D)
        (DowkerOne.d2
          (HitRelation r x (SmallSimplexHitTriangle.selectedDepth D))
          (triangleChain D hc)) :=
  rfl

def originalBoundaryCycle : integralSingularCycles 0 (Puncture r x) :=
  integralSingularBoundaryToCycles 0 (Puncture r x) c

theorem triangleBoundaryClass_eq_originalBoundary :
    integralSingularCycleClass 0 (Puncture r x)
        (hitCycleMap r x (SmallSimplexHitTriangle.selectedDepth D)
          (triangleBoundaryCycle D hc)) =
      integralSingularCycleClass 0 (Puncture r x)
        (originalBoundaryCycle (c := c)) := by
  apply integralSingularCycleClass_eq_of_sub_mem_range 0
  refine ⟨comparisonChain D hc,?_⟩
  change (integralSingularChains (Puncture r x)).d 2 1
      (comparisonChain D hc) = _
  rw [triangleBoundaryCycle_coe]
  exact comparisonChain_boundary D hc

theorem triangleBoundaryClass_eq_zero :
    Submodule.Quotient.mk (triangleBoundaryCycle D hc) =
      (0 : hitSimplicialH1 r x (SmallSimplexHitTriangle.selectedDepth D)) := by
  apply (Submodule.Quotient.mk_eq_zero
    (DowkerOne.cycleBoundaries
      (HitRelation r x (SmallSimplexHitTriangle.selectedDepth D)))).2
  change (triangleBoundaryCycle D hc).val ∈
    LinearMap.range
      (DowkerOne.d2 (HitRelation r x (SmallSimplexHitTriangle.selectedDepth D)))
  exact ⟨triangleChain D hc,rfl⟩

theorem triangleBoundary_actual_class_zero :
    integralSingularCycleClass 0 (Puncture r x)
      (hitCycleMap r x (SmallSimplexHitTriangle.selectedDepth D)
        (triangleBoundaryCycle D hc)) = 0 := by
  rw [triangleBoundaryClass_eq_originalBoundary]
  exact integralSingularCycleClass_boundary 0 (Puncture r x) c

end SmallChainHitTriangles
end RauzyN4.PunctureGeometry
