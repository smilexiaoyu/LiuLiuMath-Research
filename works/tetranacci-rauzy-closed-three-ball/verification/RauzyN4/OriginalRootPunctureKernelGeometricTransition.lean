import RauzyN4.OriginalRootPunctureKernelSmallTriangleBoundary

/-! A kernel class now has an explicit geometric transition witness from its
old realized-hit cycle to the later literal triangle boundary.  The comparison
is an equality of actual singular boundaries in the unchanged punctured root,
not merely an equality of homology classes.  This is still a class-dependent
cycle transition, not a global linear refinement map between finite stages. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits
open AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.DowkerOne
set_option maxHeartbeats 10000000

namespace HitNerveKernelCompactFill
variable {r : Fin 12} {x : rootContact r} {n : ℕ}
variable {a : hitSimplicialH1 r x n}
variable (D : HitNerveKernelCompactFill r x n a)

def crossScaleComparisonChain :
    (integralSingularChains (Puncture r x)).X 2 :=
  SmallChainHitTriangles.comparisonChain D.subdividedCarrierData
      D.subdividedFill_small -
    integralSingularSubdivisionIterateHomotopy 1 D.smallSubdivisionCount
      (hitCycleMap r x n D.representative).val
theorem crossScaleComparisonChain_boundary :
    (integralSingularChains (Puncture r x)).d 2 1
        D.crossScaleComparisonChain =
      (hitCycleMap r x D.newDepth D.newTriangleBoundaryCycle).val -
        (hitCycleMap r x n D.representative).val := by
  rw [crossScaleComparisonChain, map_sub]
  have hnew := SmallChainHitTriangles.comparisonChain_boundary
    D.subdividedCarrierData D.subdividedFill_small
  have hsub := integralSingularSubdivisionIterateHomotopy_cycle 0
    D.smallSubdivisionCount (hitCycleMap r x n D.representative).val
    (hitCycleMap r x n D.representative).property
  change
    (integralSingularChains (Puncture r x)).d 2 1
        (SmallChainHitTriangles.comparisonChain D.subdividedCarrierData
          D.subdividedFill_small) -
      (integralSingularChains (Puncture r x)).d 2 1
        (integralSingularSubdivisionIterateHomotopy 1
          D.smallSubdivisionCount (hitCycleMap r x n D.representative).val) =
    hitEdgeChainMap r x D.newDepth
        (DowkerOne.d2 (HitRelation r x D.newDepth) D.newTriangleChain) -
      (hitCycleMap r x n D.representative).val
  rw [hnew, hsub, D.subdividedFill_boundary]
  simp [newDepth,newTriangleChain]

structure GeometricKernelTransition where
  targetDepth : ℕ
  targetCycle : HitRelationCycles r x targetDepth
  targetTriangle : HitC2 r x targetDepth
  target_boundary :
    DowkerOne.d2 (HitRelation r x targetDepth) targetTriangle = targetCycle.val
  comparisonChain : (integralSingularChains (Puncture r x)).X 2
  comparison_boundary :
    (integralSingularChains (Puncture r x)).d 2 1 comparisonChain =
      (hitCycleMap r x targetDepth targetCycle).val -
        (hitCycleMap r x n D.representative).val

noncomputable def geometricKernelTransition :
    GeometricKernelTransition D where
  targetDepth := D.newDepth
  targetCycle := D.newTriangleBoundaryCycle
  targetTriangle := D.newTriangleChain
  target_boundary := rfl
  comparisonChain := D.crossScaleComparisonChain
  comparison_boundary := D.crossScaleComparisonChain_boundary

theorem geometricKernelTransition_target_class_zero :
    Submodule.Quotient.mk D.geometricKernelTransition.targetCycle =
      (0 : hitSimplicialH1 r x D.geometricKernelTransition.targetDepth) := by
  apply (Submodule.Quotient.mk_eq_zero
    (DowkerOne.cycleBoundaries
      (HitRelation r x D.geometricKernelTransition.targetDepth))).2
  change D.geometricKernelTransition.targetCycle.val ∈
    LinearMap.range
      (DowkerOne.d2 (HitRelation r x D.geometricKernelTransition.targetDepth))
  exact ⟨D.geometricKernelTransition.targetTriangle,
    D.geometricKernelTransition.target_boundary.symm⟩

theorem geometricKernelTransition_actual_classes_equal :
    integralSingularCycleClass 0 (Puncture r x)
      (hitCycleMap r x D.geometricKernelTransition.targetDepth
        D.geometricKernelTransition.targetCycle) =
    integralSingularCycleClass 0 (Puncture r x)
      (hitCycleMap r x n D.representative) := by
  apply integralSingularCycleClass_eq_of_sub_mem_range 0
  exact ⟨D.geometricKernelTransition.comparisonChain,
    D.geometricKernelTransition.comparison_boundary⟩

end HitNerveKernelCompactFill

structure HitKernelGeometricZeroWitness
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (a : hitSimplicialH1 r x n) where
  oldCycle : HitRelationCycles r x n
  old_class : Submodule.Quotient.mk oldCycle = a
  targetDepth : ℕ
  targetCycle : HitRelationCycles r x targetDepth
  targetTriangle : HitC2 r x targetDepth
  target_boundary :
    DowkerOne.d2 (HitRelation r x targetDepth) targetTriangle = targetCycle.val
  comparisonChain : (integralSingularChains (Puncture r x)).X 2
  comparison_boundary :
    (integralSingularChains (Puncture r x)).d 2 1 comparisonChain =
      (hitCycleMap r x targetDepth targetCycle).val -
        (hitCycleMap r x n oldCycle).val

noncomputable def hitKernelGeometricZeroWitness
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (a : hitSimplicialH1 r x n)
    (ha : hitNerveToSingularH1 r x n a = 0) :
    HitKernelGeometricZeroWitness r x n a := by
  let D := hitNerveKernelCompactFill r x n a ha
  exact ⟨D.representative,D.representative_class,
    D.geometricKernelTransition.targetDepth,
    D.geometricKernelTransition.targetCycle,
    D.geometricKernelTransition.targetTriangle,
    D.geometricKernelTransition.target_boundary,
    D.geometricKernelTransition.comparisonChain,
    D.geometricKernelTransition.comparison_boundary⟩
theorem HitKernelGeometricZeroWitness.target_class_zero
    {r : Fin 12} {x : rootContact r} {n : ℕ}
    {a : hitSimplicialH1 r x n}
    (W : HitKernelGeometricZeroWitness r x n a) :
    Submodule.Quotient.mk W.targetCycle =
      (0 : hitSimplicialH1 r x W.targetDepth) := by
  apply (Submodule.Quotient.mk_eq_zero
    (DowkerOne.cycleBoundaries (HitRelation r x W.targetDepth))).2
  change W.targetCycle.val ∈
    LinearMap.range (DowkerOne.d2 (HitRelation r x W.targetDepth))
  exact ⟨W.targetTriangle,W.target_boundary⟩

theorem HitKernelGeometricZeroWitness.actual_classes_equal
    {r : Fin 12} {x : rootContact r} {n : ℕ}
    {a : hitSimplicialH1 r x n}
    (W : HitKernelGeometricZeroWitness r x n a) :
    integralSingularCycleClass 0 (Puncture r x)
        (hitCycleMap r x W.targetDepth W.targetCycle) =
      integralSingularCycleClass 0 (Puncture r x)
        (hitCycleMap r x n W.oldCycle) := by
  apply integralSingularCycleClass_eq_of_sub_mem_range 0
  exact ⟨W.comparisonChain,W.comparison_boundary⟩

noncomputable def avoidingKernelHitGeometricZeroWitness
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (a : avoidingSimplicialH1 r x n)
    (ha : avoidingNerveToSingularH1 r x n a = 0) :
    HitKernelGeometricZeroWitness r x n
      (originalAvoidingHitH1Equiv r x n a) :=
  hitKernelGeometricZeroWitness r x n _ ha

end RauzyN4.PunctureGeometry
