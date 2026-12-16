import RauzyN4.OriginalKernelPhaseBridge
import RauzyN4.OriginalKernelGeometricCommutator

/-! Canonical entrance for actual geometry of the unchanged original kernel.

The original cofinal ordinary-source entrance remains intact. The new chain
adds all-scale ordinary coverage of the entire original kernel, finite actual
core and terminal coverage, internal commutator refinement, and faithful
actual boundary graph detection. The phase bridge produces one family paying
all these finite-stage requirements together. Kernel elimination and the
original closed-three-ball theorem remain separate obligations.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelGeometryCertified

set_option autoImplicit false
set_option Elab.async false

universe u

theorem original_frozen_core_coverage :
    OriginalKernelCoverageGoal.FrozenOriginalKernelCoverageGoal :=
  OriginalKernelFiniteCoverage.original_frozen_goal

theorem original_frozen_finite_commutator :
    FiniteKernelCommutatorGoal.FrozenFiniteKernelCommutatorSupport :=
  OriginalKernelCommutatorSupport.original_frozen_goal

theorem original_frozen_global_hnn_detection :
    GlobalHNNDetectionGoal.FrozenGlobalHNNDetectionGoal.{u} :=
  GlobalHNNFaithful.original_frozen_goal

theorem original_frozen_actual_boundary_graph :
    ActualTerminalGraphGoal.FrozenActualTerminalGraphGoal :=
  ActualTerminalBoundaryGraph.actual_terminal_boundary_graph

theorem original_frozen_graph_detection :
    OriginalKernelGraphGoal.FrozenOriginalKernelGraphDetection :=
  OriginalKernelGraphDetection.original_frozen_goal

theorem original_frozen_terminal_coverage :
    OriginalKernelTerminalCoverageGoal.FrozenOriginalKernelTerminalCoverageGoal :=
  OriginalKernelTerminalCoverage.original_frozen_goal

theorem original_frozen_phase_bridge :
    OriginalKernelPhaseBridgeGoal.FrozenOriginalKernelPhaseBridgeGoal :=
  OriginalKernelPhaseBridge.original_frozen_goal

open OrdinaryPLCore RelativeSurfaceGeometry ExteriorGeneratorExhaustion
open OriginalCofinalCoreCertified GeneratorCoreAmbientBridge
open OriginalOrdinarySourceCertified
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

/-- Preserve the original two-sided, all-scale cofinal ordinary-source
entrance with its original quantifiers and actual common ambient. -/
theorem original_both_sides_cofinal_ordinary_source
    (central : Z4) (hc : IsA3 central) (inside : Bool)
    (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ),
      0 < δ ∧ (∀ c ∈ A, GlobalStops q c) ∧
      ∃ ha : a ∈ interior (carrier A),
        side central inside ∩ Metric.ball p δ ⊆
          pathComponentIn (interior (carrier A)) a ∧
        pathComponentIn (interior (carrier A)) a ⊆
          side central inside ∩ Metric.ball p ε ∧
        let U : Set stablePlane := pathComponentIn (interior (carrier A)) a
        let b : U := ⟨a, mem_pathComponentIn_self ha⟩
        ∃ (C₀ : GeneratorCore U b) (F : SaturatedExhaustion U b),
          plCarrier C₀.complex ⊆ interior (F.carrier 0) ∧
          ∀ i, CertifiedOrdinaryTerminalAt F i :=
  OriginalOrdinarySourceCertified.original_both_sides_cofinal_ordinary_source
    central hc inside p hp ε hε

end RauzyN4.OriginalKernelGeometryCertified
