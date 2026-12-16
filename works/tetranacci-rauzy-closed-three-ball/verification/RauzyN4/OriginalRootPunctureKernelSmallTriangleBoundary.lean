import RauzyN4.OriginalRootPunctureSmallChainHitTriangles

/-! A zero finite-nerve class has a compact small singular fill. Turn that
same subdivided fill into a literal realized-hit triangle chain at the selected
avoiding-coface scale. Its finite boundary is zero in finite H1, while its
actual singular realization is homologous to the original kernel cycle.
No cross-scale refinement map or eventual kernel killing is claimed. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.DowkerOne
set_option maxHeartbeats 10000000

namespace HitNerveKernelCompactFill
variable {r : Fin 12} {x : rootContact r} {n : ℕ}
variable {a : hitSimplicialH1 r x n}
variable (D : HitNerveKernelCompactFill r x n a)

def smallSubdivisionCount : ℕ :=
  Classical.choose D.exists_actual_small_fill

theorem smallSubdivisionCount_spec :
    integralSingularSubdivisionIterate 2 D.smallSubdivisionCount
        D.fillData.fill ∈
      integralSingularSmallChains 2 D.fillData.carrierData.ambientOpenSet ∧
    (integralSingularChains (Puncture r x)).d 2 1
        (integralSingularSubdivisionIterate 2 D.smallSubdivisionCount
          D.fillData.fill) =
      integralSingularSubdivisionIterate 1 D.smallSubdivisionCount
        (hitCycleMap r x n D.representative).val :=
  (Classical.choose_spec D.exists_actual_small_fill)
    D.smallSubdivisionCount le_rfl

def subdividedFill :
    (integralSingularChains (Puncture r x)).X 2 :=
  integralSingularSubdivisionIterate 2 D.smallSubdivisionCount
    D.fillData.fill

theorem subdividedFill_boundary :
    (integralSingularChains (Puncture r x)).d 2 1 D.subdividedFill =
      integralSingularSubdivisionIterate 1 D.smallSubdivisionCount
        (hitCycleMap r x n D.representative).val :=
  D.smallSubdivisionCount_spec.2

def subdividedCarrierData :
    ChainAvoidingCofaceCarrier 2 D.subdividedFill where
  carrier := D.fillData.carrierData.carrier
  compact := D.fillData.carrierData.compact
  carried := by
    simpa [subdividedFill] using
      integralSingularSubdivisionIterate_mem 2 D.smallSubdivisionCount
        D.fillData.carrierData.carrier D.fillData.carrierData.carried
  coverData := D.fillData.carrierData.coverData

theorem subdividedFill_small :
    D.subdividedFill ∈ integralSingularSmallChains 2
      D.subdividedCarrierData.ambientOpenSet := by
  simpa [subdividedFill,subdividedCarrierData] using
    D.smallSubdivisionCount_spec.1

abbrev newDepth : ℕ :=
  SmallSimplexHitTriangle.selectedDepth D.subdividedCarrierData

def newTriangleChain : HitC2 r x D.newDepth :=
  SmallChainHitTriangles.triangleChain D.subdividedCarrierData
    D.subdividedFill_small

def newTriangleBoundaryCycle : HitRelationCycles r x D.newDepth :=
  SmallChainHitTriangles.triangleBoundaryCycle D.subdividedCarrierData
    D.subdividedFill_small

theorem newTriangleBoundaryClass_eq_zero :
    Submodule.Quotient.mk D.newTriangleBoundaryCycle =
      (0 : hitSimplicialH1 r x D.newDepth) :=
  SmallChainHitTriangles.triangleBoundaryClass_eq_zero
    D.subdividedCarrierData D.subdividedFill_small

def subdividedOriginalCycle : integralSingularCycles 0 (Puncture r x) :=
  ⟨integralSingularSubdivisionIterate 1 D.smallSubdivisionCount
      (hitCycleMap r x n D.representative).val,by
    change (integralSingularChains (Puncture r x)).d 1 0
      (integralSingularSubdivisionIterate 1 D.smallSubdivisionCount
        (hitCycleMap r x n D.representative).val) = 0
    rw [integralSingularSubdivisionIterate_boundary]
    rw [(hitCycleMap r x n D.representative).property,map_zero]⟩

theorem subdividedFillBoundaryCycle_eq :
    SmallChainHitTriangles.originalBoundaryCycle (c := D.subdividedFill) =
      D.subdividedOriginalCycle := by
  apply Subtype.ext
  exact D.subdividedFill_boundary

theorem newTriangle_actual_class_eq_subdividedOriginal :
    integralSingularCycleClass 0 (Puncture r x)
        (hitCycleMap r x D.newDepth D.newTriangleBoundaryCycle) =
      integralSingularCycleClass 0 (Puncture r x)
        D.subdividedOriginalCycle := by
  rw [← D.subdividedFillBoundaryCycle_eq]
  exact SmallChainHitTriangles.triangleBoundaryClass_eq_originalBoundary
    D.subdividedCarrierData D.subdividedFill_small

theorem originalCycleClass_eq_subdivided :
    integralSingularCycleClass 0 (Puncture r x)
        (hitCycleMap r x n D.representative) =
      integralSingularCycleClass 0 (Puncture r x)
        D.subdividedOriginalCycle := by
  apply integralSingularCycleClass_eq_of_sub_mem_range 0
  refine ⟨integralSingularSubdivisionIterateHomotopy 1
    D.smallSubdivisionCount (hitCycleMap r x n D.representative).val,?_⟩
  change (integralSingularChains (Puncture r x)).d 2 1
      (integralSingularSubdivisionIterateHomotopy 1
        D.smallSubdivisionCount (hitCycleMap r x n D.representative).val) =
    (hitCycleMap r x n D.representative).val -
      integralSingularSubdivisionIterate 1 D.smallSubdivisionCount
        (hitCycleMap r x n D.representative).val
  exact integralSingularSubdivisionIterateHomotopy_cycle 0
    D.smallSubdivisionCount (hitCycleMap r x n D.representative).val
    (hitCycleMap r x n D.representative).property

theorem newTriangle_actual_class_eq_originalKernelCycle :
    integralSingularCycleClass 0 (Puncture r x)
        (hitCycleMap r x D.newDepth D.newTriangleBoundaryCycle) =
      integralSingularCycleClass 0 (Puncture r x)
        (hitCycleMap r x n D.representative) :=
  D.newTriangle_actual_class_eq_subdividedOriginal.trans
    D.originalCycleClass_eq_subdivided.symm

end HitNerveKernelCompactFill
end RauzyN4.PunctureGeometry
