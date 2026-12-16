import RauzyN4.FrozenCollarlessOriginalFillingGoal
import RauzyN4.ActualCompletionSurfaceFactorization

/-! Geometry, original kernel perfection and actual OPEN-side disk filling
are joined without replacing the kernel or assuming a product-end witness. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.CollarlessOriginalFilling
open CompletionGluing CompletionBoundaryCharts CompletionBoundaryDecompositionGoal
open CompletionSurfaceFactorGoal R148ActualEuclideanBoundarySphere
open SameKernelHomotopyGoal SameKernelCommutatorGoal EndImageFillingGoal
open OriginalKernelImageDetection CollarlessOriginalFillingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem original_frozen_goal : FrozenCollarlessOriginalFillingGoal := by
  intro inside O U hU c bc i hgood
  obtain ⟨D⟩ := ActualSurfaceNeighborhood.exists_actual_surface_neighborhood c bc i
  refine ⟨D,?_⟩
  intro V hV hVO hAU hcap
  let f : C(↥(openSide inside ∩ V),↥U) := ContinuousMap.inclusion hAU
  let upper : C(↥U,↥(openSide inside ∩ O)) := ContinuousMap.inclusion hU
  have hz : KernelImageZero inside hVO := by
    intro a k
    obtain ⟨psi,hpsi⟩ := ActualCompletionSurfaceFactorization.factor_through_actual_surface
      c bc i D f hcap a
    have htheta : FundamentalGroup.map (surfaceLift D f hcap) a k.val = 1 :=
      original_kernel_image_element inside V hV a (hgood _)
        (FundamentalGroup.map (surfaceLift D f hcap) a) k
    have he : psi (FundamentalGroup.map (surfaceLift D f hcap) a k.val) =
        FundamentalGroup.map f a k.val :=
      congrArg (fun phi : FundamentalGroup ↥(openSide inside ∩ V) a →* FundamentalGroup ↥U (f a) =>
        phi k.val) hpsi
    rw [htheta,map_one] at he
    have hcomp : upper.comp f = sideInclusion inside hVO := rfl
    rw [← hcomp,← map_comp_apply,← he,map_one]
  exact ⟨hz,UniformOriginalOpenSideFilling.uniform_original_open_filling inside V O hV hVO hz⟩

end RauzyN4.CollarlessOriginalFilling
