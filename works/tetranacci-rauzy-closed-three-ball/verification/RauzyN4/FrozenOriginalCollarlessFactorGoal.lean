import RauzyN4.FrozenCompletionSurfaceFactorGoal

/-! Entire original side germ, not a sampled loop or selected path component.
The intermediate group is the fundamental group of the ACTUAL surface
component of the SAME supplied completion. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.OriginalCollarlessFactorGoal
open CompletionGluing CompletionBoundaryCharts CompletionBoundaryDecompositionGoal
open CompletionSurfaceFactorGoal GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
open OriginalSurfaceGermGoal
set_option autoImplicit false
set_option Elab.async false

def FrozenOriginalCollarlessSurfaceFactorGoal : Prop :=
  ∀ (central : Z4), IsA3 central → ∀ (inside : Bool) (p : stablePlane),
    p ∈ frontier (planeTranslate central) →
    ∀ (U : Set stablePlane), U ⊆ side central inside →
    ∀ r : ℝ, 0 < r → side central inside ∩ Metric.ball p r ⊆ U →
    ∀ c : Completion ↥U, BoundaryCharts halfInterior c →
      ∃ i : ComponentIndex c, SurfaceGerm U p c i ∧
        ∃ D : SurfaceNeighborhood c i, ∃ delta : ℝ, 0 < delta ∧ delta ≤ r ∧
          ∃ hAU : side central inside ∩ Metric.ball p delta ⊆ U,
            ∃ hf : ∀ a : ↥(side central inside ∩ Metric.ball p delta),
              c.inclusion (Set.inclusion hAU a) ∈ D.domain,
              ∀ a : ↥(side central inside ∩ Metric.ball p delta),
                ∃ psi : FundamentalGroup ↥(componentSet c i)
                    (surfaceLift D (EndInclusionFactorization.localInclusion hAU) hf a) →*
                    FundamentalGroup ↥U (Set.inclusion hAU a),
                  psi.comp (FundamentalGroup.map
                    (surfaceLift D (EndInclusionFactorization.localInclusion hAU) hf) a) =
                    FundamentalGroup.map (EndInclusionFactorization.localInclusion hAU) a

end RauzyN4.OriginalCollarlessFactorGoal
