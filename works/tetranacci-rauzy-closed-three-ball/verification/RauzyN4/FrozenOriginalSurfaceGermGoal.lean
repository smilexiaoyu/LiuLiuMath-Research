import RauzyN4.CompletionBoundarySurfaceCertified

/-! One fixed ACTUAL surface component for the ENTIRE original side germ,
chosen before every boundary-neighborhood refinement. -/
noncomputable section
open Set Topology
namespace RauzyN4.OriginalSurfaceGermGoal
open CompletionGluing CompletionBoundaryCharts CompletionBoundaryDecompositionGoal
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture OriginalEndUniqueness
set_option autoImplicit false
set_option Elab.async false

def SurfaceGerm (U : Set stablePlane) (p : stablePlane) (c : Completion ↥U)
    (i : ComponentIndex c) : Prop :=
  ∀ N : Set c.Carrier, IsOpen N → componentImage c i ⊆ N → CapturesAt U p c N

def FrozenOriginalSurfaceGermGoal : Prop :=
  ∀ (central : Z4), IsA3 central → ∀ (inside : Bool) (p : stablePlane),
    p ∈ frontier (planeTranslate central) →
    ∀ (U : Set stablePlane), U ⊆ side central inside →
    ∀ r : ℝ, 0 < r → side central inside ∩ Metric.ball p r ⊆ U →
    ∀ c : Completion ↥U, BoundaryCharts halfInterior c →
      ∃! i : ComponentIndex c, SurfaceGerm U p c i

end RauzyN4.OriginalSurfaceGermGoal
