import RauzyN4.FrozenOriginalSmallTerminalKernelGoal
import RauzyN4.OriginalSmallSourceKernel
import RauzyN4.OrdinaryTraceReconstruction

/-! Actual mixed compression of a small source in the unchanged original
open side produces terminal component groups embedded in the same κ.

The terminal need not stay close to the original boundary point.  Exact
ordinary image reconstruction, rather than terminal containment in a ball,
puts every produced component image and supplementary loop in κ.  Actual
ambient terminal injectivity is applied in that same unchanged open set.
This does not identify the initial source image with all of κ.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalSmallTerminalKernel
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open OriginalSmallTerminalKernelGoal
open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction MixedTraceComponentSources

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The same original source, ambient open set, basepoint and actual path
are retained through all stages.  The terminal and all factor embeddings
are produced; neither is requested from the caller. -/
theorem original_small_terminal_kernel : FrozenOriginalSmallTerminalKernelGoal := by
  intro inside O hO p
  obtain ⟨δ, hδ, hsmall⟩ :=
    OriginalSmallSourceKernel.original_small_source_kernel inside O hO p
  refine ⟨δ, hδ, ?_⟩
  intro C hC hdist x a β
  have hside : IsOpen (openSide inside) := by
    cases inside
    · exact euclideanOutside_isOpen
    · exact euclideanInside_isOpen
  have hA : IsOpen (openSide inside ∩ O) := hside.inter hO
  obtain ⟨n, T, htrace, hterminal, hcost⟩ :=
    MixedCoreSaturationCertified.original_frozen_goal
      (openSide inside ∩ O) hA (by simp) C
  obtain ⟨anchors, connectors, L, hsupplement, hlen, himage⟩ :=
    OrdinaryTraceReconstruction.from_connected_source_exact a hC x β htrace
  obtain ⟨hn, hmaps⟩ := hsmall C.carrier (ContinuousMap.inclusion C.inside) hdist
  obtain ⟨σ, hσ, hinjective⟩ := hmaps x a β
  have hσactual : (localKernel inside O a).subtype.comp σ =
      transportedMap (ContinuousMap.inclusion C.inside) x β := hσ
  have hsource : (transportedMap (ContinuousMap.inclusion C.inside) x β).range ≤
      localKernel inside O a := by
    rw [← hσactual]
    rintro g ⟨z, rfl⟩
    exact (σ z).property
  have hcomponent (c : ConnectedComponents T.carrier)
      (γ : FundamentalGroup (connectedComponentComplex T.complex c).space (anchors c)) :
      transportedMap (componentToAmbient T c) (anchors c) (connectors c) γ ∈
        localKernel inside O a := by
    apply hsource
    rw [himage]
    exact Subgroup.subset_closure (Or.inl ⟨c, γ, rfl⟩)
  let φ : ∀ c : ConnectedComponents T.carrier,
      FundamentalGroup (connectedComponentComplex T.complex c).space (anchors c) →*
        localKernel inside O a := fun c =>
    (transportedMap (componentToAmbient T c) (anchors c) (connectors c)).codRestrict
      (localKernel inside O a) (hcomponent c)
  refine ⟨n, T, anchors, connectors, L, φ, htrace, hsupplement, hterminal,
    hcost, hlen, by omega, hsource, himage, ?_, ?_, ?_⟩
  · intro c
    rfl
  · intro c
    have hi : Function.Injective
        (transportedMap (componentToAmbient T c) (anchors c) (connectors c)) :=
      (fundamentalGroupChangeBasepoint (connectors c)).injective.comp
        (ActualTerminalAmbientInjectivity.component_injective
          (by simp) hA T hterminal c (anchors c))
    intro u v huv
    apply hi
    exact congrArg (fun z : localKernel inside O a => z.val) huv
  · intro g hg
    refine ⟨?_, hsupplement.actual_origin g hg⟩
    apply hsource
    rw [himage]
    exact Subgroup.subset_closure (Or.inr hg)

theorem original_frozen_goal : FrozenOriginalSmallTerminalKernelGoal :=
  original_small_terminal_kernel

end RauzyN4.OriginalSmallTerminalKernel
