import RauzyN4.FrozenOriginalKernelTerminalCoverageGoal
import RauzyN4.FrozenOriginalKernelGraphGoal

/-! Independent original target joining the actual source, terminal,
commutator and whole-ambient graph stages.

Only the original open set, basepoint, positive scale and finite part of
the literal kernel are input.  Every small core, whole-source nullhomotopy,
actual mixed trace, terminal factor map, supplementary loop, actual boundary
graph and all faithfulness conclusions are outputs.  No finite stage is
asserted perfect and no elimination-sufficient vertex-intersection claim
is included.
-/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelPhaseBridgeGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open MixedCoreGoal MixedTraceCarriedLoops
open OriginalKernelTerminalCoverageGoal TerminalBoundaryGraphData ActualTerminalGraphDetector

set_option autoImplicit false
set_option Elab.async false

/-- One produced family simultaneously pays actual terminal coverage of
the requested finite kernel part, internal commutator refinement, and
faithful graph detection of the entire unchanged ambient group and κ. -/
def FrozenOriginalKernelPhaseBridgeGoal : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ (a : ↥(openSide inside ∩ O)) (ε : ℝ), 0 < ε →
  ∀ S : Finset (localKernel inside O a),
    ∃ (m : ℕ) (C : Fin m → MultiCoreIn (openSide inside ∩ O))
      (centers : Fin m → ↥(closedSide inside ∩ O))
      (anchors : ∀ i, (C i).carrier)
      (connectors : ∀ i, Path a (ContinuousMap.inclusion (C i).inside (anchors i)))
      (d : ∀ i, ActualNullCoreTerminalData inside O a (C i) (anchors i) (connectors i))
      (D : ∀ i, ActualTerminalGraphCover (d i).terminal),
      (∀ i, IsConnected (C i).carrier ∧
        (∀ z : (C i).carrier, dist (z : Space3) (centers i : Space3) < ε) ∧
        ((localInclusion inside O).comp (ContinuousMap.inclusion (C i).inside)).Nullhomotopic) ∧
      (let J : Subgroup (localKernel inside O a) :=
          Subgroup.closure {h | ∃ i : Fin m, h ∈ (d i).generators};
        (∀ g ∈ S, g ∈ J) ∧
        Subgroup.closure (↑S : Set (localKernel inside O a)) ≤
          (commutator J).map J.subtype ∧
        ∃ hSJ : Subgroup.closure (↑S : Set (localKernel inside O a)) ≤ J,
          (Abelianization.of (G := J)).comp (Subgroup.inclusion hSJ) = 1) ∧
      ∀ i : Fin m,
        Function.Injective (ambientMap (D i) a) ∧
        Function.Injective (originalKernelMap inside O a (D i)) ∧
        ∀ (G : Type) [Group G] (f : G →* FundamentalGroup ↥(openSide inside ∩ O) a),
          ((ambientMap (D i) a).comp f).ker = f.ker

end RauzyN4.OriginalKernelPhaseBridgeGoal
