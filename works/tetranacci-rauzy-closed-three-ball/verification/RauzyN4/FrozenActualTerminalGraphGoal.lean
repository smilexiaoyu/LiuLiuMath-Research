import RauzyN4.TerminalBoundaryGraphData

/-! Independent original geometric graph-cover production target. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualTerminalGraphGoal

set_option autoImplicit false
set_option Elab.async false

/-- The complete actual boundary collar and both literal closed pieces are
retained.  Neither an arbitrary cover nor an ambient injection is input. -/
def FrozenActualTerminalGraphGoal : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (hdim : Module.finrank ℝ E = 3), IsOpen U →
    ∀ T : MixedCoreGoal.MultiCoreIn U, MixedCoreGoal.BiIncompressible hdim T →
      Nonempty (TerminalBoundaryGraphData.ActualTerminalGraphCover T)

end RauzyN4.ActualTerminalGraphGoal
