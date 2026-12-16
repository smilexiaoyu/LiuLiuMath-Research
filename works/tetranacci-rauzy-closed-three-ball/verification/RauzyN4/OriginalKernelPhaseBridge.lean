import RauzyN4.FrozenOriginalKernelPhaseBridgeGoal
import RauzyN4.OriginalKernelCommutatorSupport
import RauzyN4.OriginalKernelTerminalCoverage
import RauzyN4.OriginalKernelGraphDetection

/-! One actual family joins the original-kernel source, terminal,
commutator and global graph stages.

The finite witnesses, all small PL sources, actual mixed terminal data and
each terminal's actual boundary graph are constructed internally.  The
ordinary terminal image contains the requested finite kernel part in its
own commutator, while every produced graph faithfully represents the
unchanged whole ambient group and the same original kernel.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelPhaseBridge
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open MixedCoreGoal MixedTraceCarriedLoops
open OriginalKernelTerminalCoverageGoal TerminalBoundaryGraphData ActualTerminalGraphDetector
open OriginalKernelPhaseBridgeGoal OriginalKernelCommutatorSupport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Close the independently fixed original goal with one and the same
produced source/terminal/graph family.  In particular, the finite support
selected by the commutator proof is geometrically covered before any
terminal or detector is selected. -/
theorem original_phase_bridge : FrozenOriginalKernelPhaseBridgeGoal := by
  intro inside O hO a ε hε S
  obtain ⟨support, hSsupport, hcommutator⟩ :=
    original_finite_support_for_all_covers inside O hO a S
  obtain ⟨m, C, centers, anchors, connectors, d, hgeometry, hcovered⟩ :=
    OriginalKernelTerminalCoverage.original_finite_terminal_coverage
      inside O hO a ε hε support
  have hgraphs (i : Fin m) :=
    OriginalKernelGraphDetection.original_frozen_goal
      inside O hO a (d i).terminal (d i).incompressible
  choose D hD using hgraphs
  let J : Subgroup (localKernel inside O a) :=
    Subgroup.closure {h | ∃ i : Fin m, h ∈ (d i).generators}
  have hsupport : (↑support : Set (localKernel inside O a)) ⊆ J :=
    fun g hg => hcovered g hg
  have hcomm : Subgroup.closure (↑S : Set (localKernel inside O a)) ≤
      (commutator J).map J.subtype := hcommutator J hsupport
  have hSJ : Subgroup.closure (↑S : Set (localKernel inside O a)) ≤ J := by
    apply hcomm.trans
    rw [Subgroup.map_subtype_commutator]
    exact Subgroup.commutator_le_self J
  refine ⟨m, C, centers, anchors, connectors, d, D, hgeometry, ?_, hD⟩
  exact ⟨fun g hg => hSJ (Subgroup.subset_closure hg), hcomm, hSJ,
    inclusion_abelianized_eq_one_of_le_commutator hSJ hcomm⟩

theorem original_frozen_goal : FrozenOriginalKernelPhaseBridgeGoal :=
  original_phase_bridge

end RauzyN4.OriginalKernelPhaseBridge
