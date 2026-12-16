import RauzyN4.OriginalCofinalExteriorCertified
import RauzyN4.CoreDirectedLimit
import RauzyN4.MixedCoreSaturationCertified
import RauzyN4.InjectiveOpenCoverGluing

/-! Canonical cofinal-core and actual mixed-compression checkpoint.

The saturated family is nested in one original U and uses one original b.
Its ordinary tail captures retain their own tail-component anchors.
At each stage the actual mixed producer gives a two-sided terminal with its
whole trace; those terminals are not asserted nested or generator-preserving.
TerminalCompletion and the original closed-ball theorem remain unproved.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalCofinalCoreCertified
open OrdinaryPLCore RelativeSurfaceGeometry OriginalExteriorSaturation
open ExteriorGeneratorExhaustion
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {U : Set stablePlane} {b : U}

def baseMembership (F : SaturatedExhaustion U b) :
    ∀ i, b.val ∈ F.toExhaustion.carrier i := fun i => (F.core i).base_mem

abbrev StageGroup (F : SaturatedExhaustion U b) (i : ℕ) :=
  BasedCoreRelations.StageGroup F.toExhaustion b (baseMembership F) i

abbrev stageMap (F : SaturatedExhaustion U b) (i j : ℕ) (hij : i ≤ j) :
    StageGroup F i →* StageGroup F j :=
  BasedCoreRelations.stageMap F.toExhaustion b (baseMembership F) i j hij

abbrev ambientMap (F : SaturatedExhaustion U b) (i : ℕ) :
    StageGroup F i →* FundamentalGroup ↥U b :=
  BasedCoreRelations.ambientMap F.toExhaustion b (baseMembership F) i

/-- Generation belongs to each actual constructed core at the original b. -/
theorem ambient_surjective (F : SaturatedExhaustion U b) (i : ℕ) :
    Function.Surjective (ambientMap F i) := (F.core i).generates

theorem exact_source_kernel (F : SaturatedExhaustion U b) (i : ℕ) :
    (ambientMap F i).ker =
      ⨆ j : {j : ℕ // i ≤ j}, (stageMap F i j.val j.property).ker :=
  BasedCoreRelations.kernel_eq_iSup F.toExhaustion b (baseMembership F) i

theorem finite_original_relations (F : SaturatedExhaustion U b) (i : ℕ)
    (S : Set (StageGroup F i)) (hS : S.Finite) (hSK : S ⊆ (ambientMap F i).ker) :
    ∃ j : ℕ, ∃ hij : i ≤ j, ∀ g ∈ S, stageMap F i j hij g = 1 :=
  BasedCoreRelations.finite_kernel_relations F.toExhaustion b (baseMembership F) i S hS hSK

/-- The actual original ambient group is the group colimit by its universal
property. All generation assumptions of the generic theorem are discharged. -/
theorem original_ambient_universal_property (F : SaturatedExhaustion U b)
    {G : Type*} [Group G] (f : ∀ i, StageGroup F i →* G)
    (hf : ∀ i j (hij : i ≤ j), (f j).comp (stageMap F i j hij) = f i) :
    ∃! φ : FundamentalGroup ↥U b →* G,
      ∀ i, φ.comp (ambientMap F i) = f i :=
  CoreDirectedLimit.ambient_universal_property F.toExhaustion b (baseMembership F)
    (ambient_surjective F 0) f hf

/-- Every recorded local saturation has its actual finite meridian lifts.
Their source is explicitly the recorded input coordinate complex. -/
theorem recorded_local_relations (F : SaturatedExhaustion U b) (i : ℕ)
    (x : (F.input i).complex.space) :
    ∃ L : List (FundamentalGroup (F.input i).complex.space x),
      L.length = F.steps i ∧
      ActualExteriorRelations.MeridianLiftRecord (F.trace i) x L ∧
      (FundamentalGroup.map (ContinuousMap.inclusion
        (ExteriorSaturationCertified.actual_trace_mono (F.trace i))) x).ker =
        Subgroup.normalClosure (FiniteQuotientRelations.relationSet L) ∧
      ∀ g ∈ L, FundamentalGroup.map (ContinuousMap.inclusion
        (GeneratorCoreAmbientBridge.coordinateInside (F.input i))) x g = 1 :=
  OriginalExteriorCoreCertified.actual_generator_core_relations_from_trace
    (F.input i) (coordinateCore (F.core i)) (F.trace i) x

def coordinateMultiCore (C : GeneratorCore U b) : MixedCoreGoal.MultiCoreIn (stableChart '' U) where
  complex := C.complex
  finite_faces := C.finite_faces
  manifold := C.manifold
  inside := GeneratorCoreAmbientBridge.coordinateInside C

/-- A mixed terminal is an output from the very actual stage, with all
components retained through its recorded surgeries. No nesting between
different mixed terminals and no terminal generation claim is included. -/
def MixedTerminalAt (F : SaturatedExhaustion U b) (i : ℕ) : Prop :=
  ∃ (n : ℕ) (T : MixedCoreGoal.MultiCoreIn (stableChart '' U)),
    MixedCoreGoal.ActualMixedTrace (coordinateMultiCore (F.core i)) T n ∧
    MixedCoreGoal.BiIncompressible (by simp [R3Coordinates]) T ∧
    n + MixedCoreGoal.cost T ≤ MixedCoreGoal.cost (coordinateMultiCore (F.core i))

theorem actual_mixed_terminal_at_stage
    (F : SaturatedExhaustion U b) (hU : IsOpen U) (i : ℕ) : MixedTerminalAt F i :=
  MixedCoreSaturationCertified.original_frozen_goal
    (stableChart '' U) (stableChart.isOpenMap U hU) (by simp [R3Coordinates])
    (coordinateMultiCore (F.core i))

theorem original_cofinal_goal : CofinalExteriorGoal.FrozenCofinalExteriorGoal :=
  OriginalCofinalExteriorCertified.original_cofinal_exterior_goal

theorem original_mixed_goal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : MixedCoreGoal.FrozenMixedCoreGoal (E := E) :=
  MixedCoreSaturationCertified.original_frozen_goal

open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

/-- Full original n4 instance: one captured U, one original anchor, one
cofinal saturated family, and an actual two-sided mixed terminal produced
from every stage of that same family. -/
theorem original_both_sides_cofinal_mixed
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
          ∀ i, MixedTerminalAt F i := by
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall, C₀, F, h₀, _hinj⟩ :=
    OriginalCofinalExteriorCertified.original_both_sides_cofinal_saturated
      central hc inside p hp ε hε
  exact ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall, C₀, F, h₀,
    fun i => actual_mixed_terminal_at_stage F
      (GlobalFiniteComponents.global_open_component_isOpen A a) i⟩

end RauzyN4.OriginalCofinalCoreCertified
