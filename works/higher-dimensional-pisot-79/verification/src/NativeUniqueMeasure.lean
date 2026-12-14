/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Existence and uniqueness of the invariant probability on the original
twelve-letter physical tiling space.  Every combinatorial and geometric
hypothesis of the primitive-substitution theorem is proved for this space.
-/
import NativeSymbolicRecognition
import NativeRoofBridge
import FiniteAlphabetErgodicity
import MeasureTransport

noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.Pisot79.NativeMeasure

open MeasureTheory Function
open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open SymbolicDynamics.FullShift
open LiuLiuMath.Pisot79.SpectralBridge

section Transport

variable {Z W : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
  [TopologicalSpace W] [MeasurableSpace W]

/-- Exact real-time measurable conjugacy preserves unique flow probability. -/
theorem flow_unique_of_conjugacy (v : Flow ℝ Z) (w : Flow ℝ W)
    (e : Z ≃ᵐ W) (he : ∀ t z, e (v t z) = w t (e z))
    (hw : w.IsUniquelyErgodic) : v.IsUniquelyErgodic := by
  obtain ⟨ν, ⟨hνinv, hνprob⟩, hνunique⟩ := hw
  letI : IsProbabilityMeasure ν := hνprob
  let μ := inverseTransportMeasure e ν
  have hback : MeasurePreserving e.symm ν μ := inverseTransport_inverse_preserving e ν
  have hfwd : MeasurePreserving e μ ν := inverseTransport_forward_preserving e ν
  have hμinv (t : ℝ) : MeasurePreserving (v t) μ μ := by
    have h := hback.comp ((hνinv t).comp hfwd)
    have heq : e.symm ∘ (w t ∘ e) = v t := by
      funext z
      change e.symm (w t (e z)) = v t z
      rw [← he, e.symm_apply_apply]
    rwa [heq] at h
  refine ⟨μ, ⟨hμinv, inferInstance⟩, ?_⟩
  rintro η ⟨hηinv, hηprob⟩
  letI : IsProbabilityMeasure η := hηprob
  have hpush (t : ℝ) : MeasurePreserving (w t) (η.map e) (η.map e) := by
    refine ⟨(hνinv t).measurable, ?_⟩
    rw [Measure.map_map (hνinv t).measurable e.measurable]
    have heq : w t ∘ e = e ∘ v t := by
      funext z
      exact (he t z).symm
    rw [heq, ← Measure.map_map e.measurable (hηinv t).measurable,
      (hηinv t).map_eq]
  have hην : η.map e = ν := hνunique _ ⟨hpush, inferInstance⟩
  calc
    η = (η.map e).map e.symm := by
      rw [Measure.map_map e.symm.measurable e.measurable,
        e.symm_comp_self, Measure.map_id]
    _ = μ := by rw [hην]; rfl

end Transport

open _root_.Pisot79.Rule _root_.Pisot79.Rule.Letter _root_.Pisot79.Native

local instance : Nontrivial CoverLetter :=
  ⟨⟨(A, 1), (B, 1), by intro h; cases congrArg Prod.fst h⟩⟩

local instance : MeasurableSpace CoverSequence := borel CoverSequence
local instance : BorelSpace CoverSequence := ⟨rfl⟩
local instance : MeasurableSpace (substSubshift cover.σ continuous_of_discreteTopology) :=
  borel (substSubshift cover.σ continuous_of_discreteTopology)
local instance : BorelSpace (substSubshift cover.σ continuous_of_discreteTopology) := ⟨rfl⟩

theorem cover_shift_unique : IsUniquelyErgodic (symbolic cover.σ).shift := by
  have h := Ergodicity.finiteAlphabet_uniqueErgodic cover.σ
    NativeBridge.native_cover_nonempty (NativeBridge.primitive_of_native _ cover_primitive)
    NativeBridge.native_cover_recognizable
  exact ((NativeBridge.legalSubshiftHomeomorph cover.σ).isUniquelyErgodic_iff_of_semiconj
      (NativeBridge.legalSubshiftHomeomorph_shift cover.σ)).mpr h

/-- The genuine physical R flow has a unique Borel invariant probability. -/
theorem native_flow_unique : flowX.IsUniquelyErgodic := by
  have hroof : (Dynamics.roofSuspensionFlow (NativeRoof.shiftHomeomorph cover)
      (NativeRoof.roof cover) (NativeRoof.continuous_roof cover)).IsUniquelyErgodic :=
    (Dynamics.isUniquelyErgodic_roofSuspensionFlow_iff
      (NativeRoof.shiftHomeomorph cover) (NativeRoof.continuous_roof cover)
      (NativeRoof.roof_pos cover)).mpr cover_shift_unique
  exact flow_unique_of_conjugacy flowX _
    (NativeRoof.physicalHomeomorph cover).toMeasurableEquiv
    (NativeRoof.physicalHomeomorph_flow cover) hroof

/-- This is a constructed probability on Native.X, not an input measure. -/
def nativeMeasure : Measure X := native_flow_unique.uniqueErgodicMeasure

instance : IsProbabilityMeasure nativeMeasure := native_flow_unique.isProbabilityMeasure

theorem nativeMeasure_preserving (t : ℝ) :
    MeasurePreserving (fun x : X => t +ᵥ x) nativeMeasure nativeMeasure :=
  native_flow_unique.measurePreserving t

instance : VAddInvariantMeasure ℝ X nativeMeasure where
  measure_preimage_vadd t s hs :=
    (nativeMeasure_preserving t).measure_preimage hs.nullMeasurableSet

theorem nativeMeasure_unique : UniqueFlowProbability nativeMeasure := by
  intro ν hprob hinv
  exact native_flow_unique.eq_uniqueErgodicMeasure hinv hprob

#print axioms flow_unique_of_conjugacy
#print axioms native_flow_unique
#print axioms nativeMeasure_preserving
#print axioms nativeMeasure_unique

end LiuLiuMath.Pisot79.NativeMeasure
