import RauzyN4.FrozenMixedCoreGoal

/-! Independently frozen target: every actual component of the whole finite
PL terminal injects into the same ambient open set.  The target uses the
literal inclusion, all basepoints, and no connected-overlap, collar,
factorization, or already-injective ambient map as an extra hypothesis. -/

noncomputable section
open Set
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.TerminalAmbientGoal

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def FrozenTerminalAmbientInjection : Prop :=
  ∀ (U : Set E), IsOpen U →
  ∀ (hdim : Module.finrank ℝ E = 3) (C : MixedCoreGoal.MultiCoreIn U),
    MixedCoreGoal.BiIncompressible hdim C →
    ∀ b : C.carrier,
      Function.Injective
        (FundamentalGroup.map (ContinuousMap.inclusion C.inside) b)

end RauzyN4.TerminalAmbientGoal
