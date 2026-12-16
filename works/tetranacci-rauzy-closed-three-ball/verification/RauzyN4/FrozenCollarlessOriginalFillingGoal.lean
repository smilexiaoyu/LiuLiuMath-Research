import RauzyN4.FrozenCompletionSurfaceFactorGoal

/-! Exact same-original-kernel consumer of the constructed surface geometry.
Only completion existence and the actual surface-group property remain input;
no product collar, retraction, factorization or disk witness is supplied. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.CollarlessOriginalFillingGoal
open CompletionGluing CompletionBoundaryCharts CompletionBoundaryDecompositionGoal
open CompletionSurfaceFactorGoal R148ActualEuclideanBoundarySphere
open SameKernelHomotopyGoal EndImageFillingGoal
set_option autoImplicit false
set_option Elab.async false

def FrozenCollarlessOriginalFillingGoal : Prop :=
  ∀ (inside : Bool) (O U : Set Space3), U ⊆ openSide inside ∩ O →
    ∀ c : Completion ↥U, BoundaryCharts halfInterior c →
    ∀ i : ComponentIndex c,
      (∀ s : ↥(componentSet c i), NoPerfectSubgroups (FundamentalGroup ↥(componentSet c i) s)) →
      ∃ D : SurfaceNeighborhood c i,
        ∀ (V : Set Space3), IsOpen V → ∀ (hVO : V ⊆ O)
          (hAU : openSide inside ∩ V ⊆ U),
          (∀ a : ↥(openSide inside ∩ V), c.inclusion (Set.inclusion hAU a) ∈ D.domain) →
          KernelImageZero inside hVO ∧
          ∀ p : ↥(closedSide inside ∩ V), ∃ delta : ℝ, 0 < delta ∧
            ∀ f : C(PathDisk.Sphere,Space3),
              Set.range f ⊆ openSide inside ∩ Metric.ball (p : Space3) delta →
              ∃ F : C(PathDisk.Disk,Space3),
                F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
                Set.range F ⊆ openSide inside ∩ O

end RauzyN4.CollarlessOriginalFillingGoal
