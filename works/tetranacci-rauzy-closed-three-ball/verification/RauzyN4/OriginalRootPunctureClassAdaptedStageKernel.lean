import RauzyN4.OriginalRootPunctureFiniteStageTransition
import RauzyN4.OriginalRootPunctureKernelGeometricTransition

/-! Choose an entire-stage chain map together with an actual filling of a
specified kernel class. The map is linear on the whole source stage, and the
image of the chosen cycle is a literal finite triangle boundary. No coherent
refinement system or realization compatibility is assumed or asserted. -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.UniformStage
set_option autoImplicit false
set_option maxHeartbeats 8000000
variable {r : Fin 12} {x : rootContact r} {n : ℕ}
variable {a : hitSimplicialH1 r x n}
variable (W : HitKernelGeometricZeroWitness r x n a)

def oldRealizedFill : (integralSingularChains (Puncture r x)).X 2 :=
  hitTriangleFillMap r x W.targetDepth W.targetTriangle - W.comparisonChain

theorem oldRealizedFill_boundary :
    (integralSingularChains (Puncture r x)).d 2 1 (oldRealizedFill W) =
      (hitCycleMap r x n W.oldCycle).val := by
  have ht := LinearMap.congr_fun
    (hitTriangleFillMap_boundary r x W.targetDepth) W.targetTriangle
  change (integralSingularChains (Puncture r x)).d 2 1
      (hitTriangleFillMap r x W.targetDepth W.targetTriangle) =
    hitEdgeChainMap r x W.targetDepth
      (DowkerOne.d2 (HitRelation r x W.targetDepth) W.targetTriangle) at ht
  rw [W.target_boundary] at ht
  change (integralSingularChains (Puncture r x)).d 2 1
      (hitTriangleFillMap r x W.targetDepth W.targetTriangle) =
    (hitCycleMap r x W.targetDepth W.targetCycle).val at ht
  rw [oldRealizedFill, map_sub, ht, W.comparison_boundary]
  abel

def kernelFamily (lower : ℕ) :=
  stageDataWithExtras r x n (max n lower)
    (fun _ : Unit => 2) (fun _ : Unit => oldRealizedFill W)

def kernelStageData (lower : ℕ) : StageData r x n (max n lower) :=
  forgetStageExtras r x n (max n lower)
    (fun _ : Unit => 2) (fun _ : Unit => oldRealizedFill W)
    (kernelFamily W lower)

def kernelTargetDepth (lower : ℕ) : ℕ := targetDepth (kernelStageData W lower)
def kernelCount (lower : ℕ) : ℕ := (kernelFamily W lower).threshold

theorem kernelTargetDepth_ge (lower : ℕ) :
    n ≤ kernelTargetDepth W lower ∧ lower ≤ kernelTargetDepth W lower := by
  have h := (kernelFamily W lower).depth_ge
  change n ≤ 16 * (kernelFamily W lower).coverData.depth ∧
    lower ≤ 16 * (kernelFamily W lower).coverData.depth
  omega

def kernelStageMap (lower : ℕ) :
    hitSimplicialH1 r x n →ₗ[ℤ] hitSimplicialH1 r x (kernelTargetDepth W lower) :=
  transitionH1 (kernelStageData W lower) (kernelCount W lower) le_rfl

def kernelFiniteFill (lower : ℕ) : HitC2 r x (kernelTargetDepth W lower) :=
  (kernelFamily W lower).coverData.triangleChainMap
    (integralSingularSubdivisionIterate 2 (kernelCount W lower) (oldRealizedFill W))

theorem kernelFiniteFill_boundary (lower : ℕ) :
    DowkerOne.d2 (HitRelation r x (kernelTargetDepth W lower))
        (kernelFiniteFill W lower) =
      transition1 (kernelStageData W lower) (kernelCount W lower) W.oldCycle.val := by
  have hb := (kernelFamily W lower).small (kernelCount W lower) le_rfl (Sum.inr ())
  have hs := SmallCoverBoundary.triangle_square_on_small
    (kernelFamily W lower).coverData
    (integralSingularSubdivisionIterate 2 (kernelCount W lower) (oldRealizedFill W)) hb
  change DowkerOne.d2 (HitRelation r x (kernelTargetDepth W lower))
      (kernelFiniteFill W lower) =
    (kernelFamily W lower).coverData.edgeChainMap
      (integralSingularSubdivisionIterate 1 (kernelCount W lower)
        (hitEdgeChainMap r x n W.oldCycle.val))
  apply hs.trans
  rw [integralSingularSubdivisionIterate_boundary, oldRealizedFill_boundary]
  rfl

theorem kernelStageMap_kills (lower : ℕ) : kernelStageMap W lower a = 0 := by
  have hz : kernelStageMap W lower (Submodule.Quotient.mk W.oldCycle) = 0 := by
    change transitionH1 (kernelStageData W lower) (kernelCount W lower) le_rfl
      (Submodule.Quotient.mk W.oldCycle) = 0
    change (DowkerOne.cycleBoundaries (HitRelation r x (kernelTargetDepth W lower))).mkQ
      (transitionCycles (kernelStageData W lower) (kernelCount W lower) le_rfl W.oldCycle) = 0
    apply (Submodule.Quotient.mk_eq_zero
      (DowkerOne.cycleBoundaries (HitRelation r x (kernelTargetDepth W lower)))).mpr
    change transition1 (kernelStageData W lower) (kernelCount W lower) W.oldCycle.val ∈
      LinearMap.range (DowkerOne.d2 (HitRelation r x (kernelTargetDepth W lower)))
    exact ⟨kernelFiniteFill W lower, kernelFiniteFill_boundary W lower⟩
  exact (congrArg (kernelStageMap W lower) W.old_class).symm.trans hz

def kernelAdaptedMap (r : Fin 12) (x : rootContact r) (n lower : ℕ)
    (a : hitSimplicialH1 r x n) (ha : hitNerveToSingularH1 r x n a = 0) :=
  kernelStageMap (hitKernelGeometricZeroWitness r x n a ha) lower

theorem kernelAdaptedMap_kills (r : Fin 12) (x : rootContact r) (n lower : ℕ)
    (a : hitSimplicialH1 r x n) (ha : hitNerveToSingularH1 r x n a = 0) :
    kernelAdaptedMap r x n lower a ha a = 0 :=
  kernelStageMap_kills (hitKernelGeometricZeroWitness r x n a ha) lower

/-- The witness belongs to the explicitly constructed entire-stage family.
The conclusion is stronger than the bare existence of a zero linear map. -/
theorem exists_stage_data_killing_kernel (r : Fin 12) (x : rootContact r)
    (n lower : ℕ) (a : hitSimplicialH1 r x n)
    (ha : hitNerveToSingularH1 r x n a = 0) :
    ∃ D : StageData r x n (max n lower), ∃ k : ℕ, ∃ hk : D.threshold ≤ k,
      transitionH1 D k hk a = 0 := by
  let W := hitKernelGeometricZeroWitness r x n a ha
  exact ⟨kernelStageData W lower, kernelCount W lower, le_rfl, kernelStageMap_kills W lower⟩

end RauzyN4.PunctureGeometry.UniformStage
