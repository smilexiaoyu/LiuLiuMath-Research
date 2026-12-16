import RauzyN4.FrozenOriginalCollarlessFactorGoal
import RauzyN4.ActualCompletionSurfaceFactorization

/-! The already canonical original surface germ now yields a literal local
pi1 factorization through that actual compact surface. No product end,
collar, neighborhood retraction or group factorization is supplied. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.OriginalCollarlessSurfaceFactorization
open CompletionGluing CompletionBoundaryCharts CompletionBoundaryDecompositionGoal
open CompletionSurfaceFactorGoal GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
open OriginalSurfaceGermGoal OriginalCollarlessFactorGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem original_frozen_goal : FrozenOriginalCollarlessSurfaceFactorGoal := by
  intro central hc inside p hp U hU r hr hcap c bc
  obtain ⟨i,hi,hunique⟩ := OriginalSurfaceGermCertified.original_canonical_surface_germ
    central hc inside p hp U hU r hr hcap c bc
  obtain ⟨D,hD⟩ := ActualCompletionSurfaceFactorization.original_frozen_goal ↥U c bc i
  obtain ⟨eta,heta,hnear⟩ := hi D.domain D.domain_open D.contains_surface
  let delta : ℝ := min eta r
  have hd : 0 < delta := lt_min heta hr
  have hAU : side central inside ∩ Metric.ball p delta ⊆ U := by
    intro x hx
    exact hcap ⟨hx.1,Metric.ball_subset_ball (min_le_right eta r) hx.2⟩
  have hf (a : ↥(side central inside ∩ Metric.ball p delta)) :
      c.inclusion (Set.inclusion hAU a) ∈ D.domain :=
    hnear (Set.inclusion hAU a) (Metric.ball_subset_ball (min_le_left eta r) a.property.2)
  refine ⟨i,hi,D,delta,hd,min_le_right eta r,hAU,hf,?_⟩
  intro a
  exact hD ↥(side central inside ∩ Metric.ball p delta)
    (EndInclusionFactorization.localInclusion hAU) hf a

end RauzyN4.OriginalCollarlessSurfaceFactorization
