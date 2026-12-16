import RauzyN4.OriginalOrdinaryPresentation
import RauzyN4.OriginalSmallTerminalKernel
import RauzyN4.FrozenOrdinarySourceGoal
import RauzyN4.FrozenOriginalSmallSourceKernelGoal
import RauzyN4.FrozenOriginalSmallTerminalKernelGoal

/-! The original cofinal entrance now has a literal ordinary source map.

One actual terminal, one fixed marking of every actual component, and one
actual supplementary list simultaneously give ordinary generation, a
surjective finite free-product evaluation, and faithful terminal factors in
the unchanged original ambient group.  Separately, a sufficiently small
initial core can be saturated in the original large open-side ambient;
its terminal factors then embed in the same original local kernel.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalOrdinarySourceCertified

open OrdinaryPLCore RelativeSurfaceGeometry ExteriorGeneratorExhaustion
open OriginalCofinalCoreCertified GeneratorCoreAmbientBridge
open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction MixedTraceComponentSources MixedTraceOriginalSources
open OrdinaryComponentMarking OriginalOrdinaryTerminal OriginalOrdinaryPresentation
open OriginalTerminalAmbientCertified

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Close the independently frozen ordinary-image target with all its
original quantifiers and no additional geometric or algebraic premise. -/
theorem original_frozen_ordinary_goal
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    OrdinarySourceGoal.FrozenConnectedTraceOrdinaryImage (E := E) := by
  intro U b A T n hA x p h
  exact OrdinaryTraceReconstruction.from_connected_source_exact b hA x p h

theorem original_frozen_small_source_kernel_goal :
    OriginalSmallSourceKernelGoal.FrozenOriginalSmallSourceKernelGoal :=
  OriginalSmallSourceKernel.original_frozen_goal

theorem original_frozen_small_terminal_kernel_goal :
    OriginalSmallTerminalKernelGoal.FrozenOriginalSmallTerminalKernelGoal :=
  OriginalSmallTerminalKernel.original_frozen_goal

variable {U : Set stablePlane} {b : U}

/-- All conclusions use the very same actual trace, terminal, fixed
component paths, supplementary list, original U, and original b. -/
def CertifiedOrdinaryTerminalAt (F : SaturatedExhaustion U b) (i : ℕ) : Prop :=
  ∃ (n : ℕ) (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b))
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))),
    ActualMixedTrace (coordinateMultiCore (F.core i)) T n ∧
    SupplementedTrace (coordinateAnchor b) (coordinateMultiCore (F.core i)) T n L ∧
    BiIncompressible (by simp [R3Coordinates]) T ∧
    n + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
    L.length ≤ n ∧ L.length + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
    Finite (ConnectedComponents T.carrier ⊕ Fin L.length) ∧
    (∀ x : T.carrier,
      Function.Injective (FundamentalGroup.map (terminalToOriginal T) x)) ∧
    Subgroup.closure (originalMarkedLoops b T M ∪ loopSet (L.map (chartBackMap b))) = ⊤ ∧
    Function.Surjective (evaluation b T M L) ∧
    ∀ c : ConnectedComponents T.carrier,
      Function.Injective ((evaluation b T M L).comp
        (OrdinarySourcePresentation.componentOf (ComponentGroup T M) L.length c))

theorem actual_certified_ordinary_terminal_at_stage
    (F : SaturatedExhaustion U b) (hU : IsOpen U) (i : ℕ) :
    CertifiedOrdinaryTerminalAt F i := by
  obtain ⟨n, T, M, L, ht, hs, hbi, hc, hl, hlc, hg, hsurj, hfactor⟩ :=
    actual_original_stage_presentation F hU i
  exact ⟨n, T, M, L, ht, hs, hbi, hc, hl, hlc,
    finite_actual_factor_index T L,
    actual_terminal_to_original_injective hU T hbi, hg, hsurj, hfactor⟩

open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

/-- The original n4 entrance, on either side and at every requested scale,
produces a cofinal saturated family whose every stage has this ordinary
source certificate.  No terminal-generation or source-surjectivity premise
is requested from the caller. -/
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
          ∀ i, CertifiedOrdinaryTerminalAt F i := by
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall, C₀, F, h₀, _hinj⟩ :=
    OriginalCofinalExteriorCertified.original_both_sides_cofinal_saturated
      central hc inside p hp ε hε
  exact ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall, C₀, F, h₀,
    fun i => actual_certified_ordinary_terminal_at_stage F
      (GlobalFiniteComponents.global_open_component_isOpen A a) i⟩

end RauzyN4.OriginalOrdinarySourceCertified
