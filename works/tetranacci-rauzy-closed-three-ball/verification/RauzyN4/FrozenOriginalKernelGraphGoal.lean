import RauzyN4.ActualTerminalGraphDetector

/-! A literal original-kernel graph-detection goal, fixed before production.

The prescribed terminal and its entire boundary determine the cover data.
The same original kernel injects into this actual group, and every relation
of every source map into the same based ambient group is preserved exactly.
This is not a trivial-kernel or free-product faithfulness statement.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelGraphGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open TerminalBoundaryGraphData ActualTerminalGraphDetector

set_option autoImplicit false
set_option Elab.async false

def FrozenOriginalKernelGraphDetection : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ (a : ↥(openSide inside ∩ O)) (T : MixedCoreGoal.MultiCoreIn (openSide inside ∩ O)),
    MixedCoreGoal.BiIncompressible (by simp) T →
      ∃ D : ActualTerminalGraphCover T,
        Function.Injective (ambientMap D a) ∧
        Function.Injective (originalKernelMap inside O a D) ∧
        ∀ (G : Type) [Group G] (f : G →* FundamentalGroup ↥(openSide inside ∩ O) a),
          ((ambientMap D a).comp f).ker = f.ker

end RauzyN4.OriginalKernelGraphGoal
