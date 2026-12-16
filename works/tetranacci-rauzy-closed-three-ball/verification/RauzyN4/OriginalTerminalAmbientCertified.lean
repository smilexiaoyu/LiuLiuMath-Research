import RauzyN4.ActualTerminalAmbientInjectivity
import RauzyN4.MixedTraceOriginalSources
import RauzyN4.MixedTraceExactNormalImage
import RauzyN4.FrozenTerminalAmbientGoal

/-! The actual original cofinal family reaches an ambient-injective terminal.

The same terminal and the same actual mixed trace supply both the injection
and the finite normal-generation statement.  The ambient basepoint remains
the original b even when b does not lie in the terminal carrier.  The finite
supplementary list records actual inner-surgery origins.  Normal generation
is not ordinary generation, and no source-to-terminal inclusion is asserted.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalTerminalAmbientCertified

open OrdinaryPLCore RelativeSurfaceGeometry ExteriorGeneratorExhaustion
open OriginalCofinalCoreCertified GeneratorCoreAmbientBridge
open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction MixedTraceComponentSources MixedTraceOriginalSources

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- The independently frozen goal has no additional geometric or algebraic
premise.  The map is the literal inclusion at every actual core basepoint. -/
theorem original_terminal_ambient_goal
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    TerminalAmbientGoal.FrozenTerminalAmbientInjection (E := E) := by
  intro U hU hdim C h b
  exact ActualTerminalAmbientInjectivity.biIncompressible_injective hdim hU C h b

variable {U : Set stablePlane} {b : U}

def terminalToOriginal (T : MultiCoreIn (stableChart '' U)) : C(T.carrier, U) :=
  (chartImageToOriginal U).comp (ContinuousMap.inclusion T.inside)

/-- The terminal is injected into the actual original ambient U, using the
fixed chart inverse and the actual carrier inclusion, at all basepoints. -/
theorem actual_terminal_to_original_injective (hU : IsOpen U)
    (T : MultiCoreIn (stableChart '' U))
    (hT : BiIncompressible (by simp [R3Coordinates]) T) (x : T.carrier) :
    Function.Injective (FundamentalGroup.map (terminalToOriginal T) x) := by
  have hterminal := ActualTerminalAmbientInjectivity.biIncompressible_injective
    (by simp [R3Coordinates]) (stableChart.isOpenMap U hU) T hT x
  have hback := (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
    (stableChart.image U).toHomotopyEquiv (chartImageToOriginal U)
    (fun z => Subtype.ext (stableChart.apply_symm_apply z.val))
    (ContinuousMap.inclusion T.inside x)).1
  intro p q hpq
  apply hterminal
  apply hback
  change (Path.Homotopic.Quotient.map p (ContinuousMap.inclusion T.inside)).map
      (chartImageToOriginal U) =
    (Path.Homotopic.Quotient.map q (ContinuousMap.inclusion T.inside)).map
      (chartImageToOriginal U)
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  exact hpq

/-- Every actual terminal component group embeds by its literal composite
map into the original U; the finite clopen retraction is paid internally. -/
theorem actual_component_to_original_injective (hU : IsOpen U)
    (T : MultiCoreIn (stableChart '' U))
    (hT : BiIncompressible (by simp [R3Coordinates]) T)
    (a : ConnectedComponents T.carrier)
    (x : (connectedComponentComplex T.complex a).space) :
    Function.Injective (FundamentalGroup.map
      ((chartImageToOriginal U).comp (componentToAmbient T a)) x) := by
  have hcomponent : Function.Injective (FundamentalGroup.map (componentToAmbient T a) x) :=
    ActualTerminalAmbientInjectivity.component_injective
      (by simp [R3Coordinates]) (stableChart.isOpenMap U hU) T hT a x
  have hback := (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
    (stableChart.image U).toHomotopyEquiv (chartImageToOriginal U)
    (fun z => Subtype.ext (stableChart.apply_symm_apply z.val))
    (componentToAmbient T a x)).1
  intro p q hpq
  apply hcomponent
  apply hback
  change (Path.Homotopic.Quotient.map p (componentToAmbient T a)).map
      (chartImageToOriginal U) =
    (Path.Homotopic.Quotient.map q (componentToAmbient T a)).map
      (chartImageToOriginal U)
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  exact hpq

theorem original_component_transport_injective (hU : IsOpen U)
    (T : MultiCoreIn (stableChart '' U))
    (hT : BiIncompressible (by simp [R3Coordinates]) T)
    (a : ConnectedComponents T.carrier)
    (x : (connectedComponentComplex T.complex a).space)
    (p : Path b (((chartImageToOriginal U).comp (componentToAmbient T a)) x)) :
    Function.Injective
      (transportedMap ((chartImageToOriginal U).comp (componentToAmbient T a)) x p) :=
  (fundamentalGroupChangeBasepoint p).injective.comp
    (actual_component_to_original_injective hU T hT a x)

/-- Every actual stage pays for both properties with one and the same T.
The list is measured after returning to the original group at original b. -/
def CertifiedTerminalAt (F : SaturatedExhaustion U b) (i : ℕ) : Prop :=
  ∃ (n : ℕ) (T : MultiCoreIn (stableChart '' U))
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))),
    ActualMixedTrace (coordinateMultiCore (F.core i)) T n ∧
    SupplementedTrace (coordinateAnchor b) (coordinateMultiCore (F.core i)) T n L ∧
    BiIncompressible (by simp [R3Coordinates]) T ∧
    n + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
    (L.map (chartBackMap b)).length ≤ n ∧
    (L.map (chartBackMap b)).length + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
    (∀ x : T.carrier,
      Function.Injective (FundamentalGroup.map (terminalToOriginal T) x)) ∧
    Subgroup.normalClosure
      (originalComponentLoops b T ∪ loopSet (L.map (chartBackMap b))) = ⊤

theorem actual_certified_terminal_at_stage
    (F : SaturatedExhaustion U b) (hU : IsOpen U) (i : ℕ) :
    CertifiedTerminalAt F i := by
  obtain ⟨n, T, L, ht, hs, hbi, hc, hl, hlc, hg⟩ :=
    actual_original_cofinal_stage_normal_reconstruction b F hU i
  exact ⟨n, T, L, ht, hs, hbi, hc, hl, hlc,
    actual_terminal_to_original_injective hU T hbi, hg⟩

/-- A supplementary loop in the original group retains an actual recorded
step in the very same supplemented trace and its genuine geometric origin. -/
theorem original_supplement_has_actual_origin
    {A T : MultiCoreIn (stableChart '' U)} {n : ℕ}
    {L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))}
    (h : SupplementedTrace (coordinateAnchor b) A T n L)
    {g : FundamentalGroup U b} (hg : g ∈ L.map (chartBackMap b)) :
    ∃ (a : FundamentalGroup (stableChart '' U) (coordinateAnchor b))
      (current next : MultiCoreIn (stableChart '' U)),
      a ∈ L ∧ chartBackMap b a = g ∧
      ActualComponentMixedStep next current ∧
      ActualStepLoop next current (coordinateAnchor b) a := by
  obtain ⟨a, ha, hag⟩ := List.mem_map.mp hg
  obtain ⟨current, next, hs, ho⟩ := h.actual_origin a ha
  exact ⟨a, current, next, ha, hag, hs, ho⟩

open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

/-- The original n4 entrance, on either side and at every requested scale,
produces one original U, one original b, a cofinal saturated family, and the
enriched actual terminal certificate at every stage of that same family. -/
theorem original_both_sides_cofinal_certified_terminal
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
          ∀ i, CertifiedTerminalAt F i := by
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall, C₀, F, h₀, _hinj⟩ :=
    OriginalCofinalExteriorCertified.original_both_sides_cofinal_saturated
      central hc inside p hp ε hε
  exact ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall, C₀, F, h₀,
    fun i => actual_certified_terminal_at_stage F
      (GlobalFiniteComponents.global_open_component_isOpen A a) i⟩

end RauzyN4.OriginalTerminalAmbientCertified
