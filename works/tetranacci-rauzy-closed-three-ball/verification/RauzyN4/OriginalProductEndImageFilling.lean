import RauzyN4.FrozenProductEndImageGoal
import RauzyN4.UniformOriginalOpenSideFilling

/-! The existing ACTUAL product-end coordinate map now consumes the original
perfect-kernel theorem and produces original open-side disk fillings.
Product coordinates and the target-group property remain explicit inputs;
no terminal compactification or surface-classification instance is invented. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalProductEndImageFilling
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open EndImageFillingGoal CompletionGluing OriginalKernelImageDetection
open UniformOriginalOpenSideFilling ProductEndImageGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

/-- The FIRST map is the actual projection in the supplied end coordinates. -/
theorem actual_product_projection_kills_kernel
    (inside : Bool) (V O : Set Space3) (hV : IsOpen V) (hVO : V ⊆ O)
    (c : Completion ↥(openSide inside ∩ O)) (Eend : Set c.Carrier)
    (hcapture : ∀ a : ↥(openSide inside ∩ V),
      c.inclusion (sideInclusion inside hVO a) ∈ Eend)
    {S : Type} [TopologicalSpace S]
    (e : ↥(c.inclusion ⁻¹' Eend) ≃ₜ (ℝ × S))
    (hS : ∀ s : S, NoPerfectSubgroups (FundamentalGroup S s))
    (a : ↥(openSide inside ∩ V)) :
    let lift := EndInclusionFactorization.liftToEnd
      (inter_subset_inter_right (openSide inside) hVO) c Eend hcapture
    (FundamentalGroup.map
      (ContinuousMap.snd.comp ((⟨e,e.continuous⟩ : C(_,ℝ × S)).comp lift)) a).comp
        (localKernel inside V a).subtype = 1 := by
  dsimp only
  apply original_kernel_image_eq_one inside V hV a
  exact hS _

/-- The SECOND map and the exact original-inclusion equation come from the
already proved inverse end-coordinate / product-homotopy construction. -/
theorem actual_product_good_factorization
    (inside : Bool) (V O : Set Space3) (hVO : V ⊆ O)
    (c : Completion ↥(openSide inside ∩ O)) (Eend : Set c.Carrier)
    (hcapture : ∀ a : ↥(openSide inside ∩ V),
      c.inclusion (sideInclusion inside hVO a) ∈ Eend)
    {S : Type} [TopologicalSpace S]
    (e : ↥(c.inclusion ⁻¹' Eend) ≃ₜ (ℝ × S))
    (hS : ∀ s : S, NoPerfectSubgroups (FundamentalGroup S s)) :
    ActualGoodFactorization inside hVO := by
  intro a
  let hAU := inter_subset_inter_right (openSide inside) hVO
  let lift := EndInclusionFactorization.liftToEnd hAU c Eend hcapture
  let s : S := (e (lift a)).2
  let theta : FundamentalGroup ↥(openSide inside ∩ V) a →*
      FundamentalGroup S s :=
    FundamentalGroup.map
      (ContinuousMap.snd.comp ((⟨e,e.continuous⟩ : C(_,ℝ × S)).comp lift)) a
  obtain ⟨psi,hpsi⟩ := EndInclusionFactorization.product_end_pi1_factorization
    hAU c Eend hcapture e a
  exact ⟨FundamentalGroup S s, inferInstance, hS s, theta, psi, hpsi⟩

/-- Actual end image vanishing AND uniform exact open-side disk extension. -/
theorem original_frozen_goal : FrozenProductEndImageFillingGoal := by
  intro inside V O hV hVO c Eend hcapture S _ e hS
  have hf := actual_product_good_factorization inside V O hVO c Eend hcapture e hS
  have hk := kernel_image_zero_of_factorization inside hV hVO hf
  exact ⟨hk, uniform_original_open_filling inside V O hV hVO hk⟩

end RauzyN4.OriginalProductEndImageFilling
