import RauzyN4.R148ActualStoppingPairAdmissionBridge
import RauzyN4.R148MacroReturnContactModels
import Mathlib.Topology.Connected.PathConnected

/-!
Candidate source for the finite mixed-scale whole carriers.

The carrier is the complete normalized whole intersection from the FQ bridge;
the finite step is a literal native Kernel rank/singleton check for the eight
mixed rows which are finite in the frozen data.  No compact/LPC theorem, JSON
boolean, sampled address, or open-cut hypothesis is used to obtain finiteness.
The root worker owns native elaboration of this candidate.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualFiniteMixedOpenComponents

open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingPairAdmissionBridge
open R148ActualMacroPredecessorNormalization
open R148ActualRecursivePortRootIdentifications
open R148FullReturnContactNormalization R148MacroReturnContactModels

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

/-! The eight finite mixed rows, in the literal Fin 28 order of
`mixedPhysicalShift`/`mixedCarry`/`mixedColour`.  The frozen atlas labels
these rows singleton-proved; there are no mixed TWO_POINTS rows in that
28-row table. -/
def finiteMixedModel : Fin 8 → Fin 28 :=
  ![0, 3, 12, 15, 16, 23, 24, 27]

private def mixedCarry : Fin 28 → Fin 37 :=
  ![14, 19, 21, 24, 26, 20, 23, 25, 29, 31, 33, 28, 30, 32, 34, 36,
    9, 19, 21, 24, 20, 23, 25, 33, 14, 19, 20, 25]

private def mixedColour : Fin 28 → Coloured.Colour :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]

private theorem mixed_frame_binding (k : Fin 28) :
    mixedGap k = (word [mixedColour k]).length ∧
      archivePhysicalOffset (mixedPhysicalShift k) =
        Coloured.Kernel.carryVector (mixedCarry k) +
          wordShift (word [mixedColour k]) := by
  fin_cases k <;> decide +kernel

/-! This is the FS whole-frame transport, copied locally so the finite module
does not depend on private declarations of the compact/LPC candidate. -/
private theorem mixed_model_whole_colours (k : Fin 28) :
    modelCarrier (.inr k) = returnOverlap (mixedCarry k) (mixedColour k) := by
  obtain ⟨hlen, hoff⟩ := mixed_frame_binding k
  have he (z : stablePlane) :
      normalFormHomeomorph (mixedGap k)
          (archivePhysicalOffset (mixedPhysicalShift k)) z =
        returnFrame (Coloured.Kernel.carryVector (mixedCarry k))
          (mixedColour k) z := by
    apply Subtype.ext
    rw [normalFormHomeomorph_val, returnFrame_val, hlen, hoff, proj_add]
  have himg :
      normalFormHomeomorph (mixedGap k)
          (archivePhysicalOffset (mixedPhysicalShift k)) '' planeTranslate 0 =
        returnFrame (Coloured.Kernel.carryVector (mixedCarry k))
          (mixedColour k) '' planeTranslate 0 :=
    image_congr (fun z _ => he z)
  change planeTranslate 0 ∩
      normalFormHomeomorph (mixedGap k)
        (archivePhysicalOffset (mixedPhysicalShift k)) '' planeTranslate 0 = _
  rw [himg, returnFrame_tile]
  ext x
  change ((x : R4) ∈ translatedTile 0 ∧ _) ↔ _
  rw [translatedTile_zero]
  rfl

/-! The finite check is against the actual native rank and singleton table.
It is deliberately stronger than an atlas classification label: every one
of the four possible left colours is discharged by the kernel. -/
private theorem mixed_type_coloured_kernel (t : Fin 8)
    (i : Coloured.Colour) :
    0 < Coloured.Kernel.rank
        (i, mixedCarry (finiteMixedModel t), mixedColour (finiteMixedModel t)) ∨
      ∃ s : Fin 38,
        Coloured.Kernel.singletonId s =
          (i, mixedCarry (finiteMixedModel t), mixedColour (finiteMixedModel t)) := by
  fin_cases t <;> fin_cases i <;> decide +kernel

private theorem finite_mixed_model (t : Fin 8) :
    (modelCarrier (.inr (finiteMixedModel t))).Finite := by
  rw [mixed_model_whole_colours, returnOverlap_whole_colours]
  apply Set.finite_iUnion
  intro i
  rcases mixed_type_coloured_kernel t i with hr | ⟨s, hs⟩
  · rw [planePair_empty i (mixedCarry (finiteMixedModel t))
        (mixedColour (finiteMixedModel t)) hr]
    exact Set.finite_empty
  · rw [planePair_singleton i (mixedCarry (finiteMixedModel t))
        (mixedColour (finiteMixedModel t)) s hs]
    exact Set.finite_singleton _

private theorem finite_components_of_finite (S : Set stablePlane)
    (hS : S.Finite) : Finite (ZerothHomotopy ↥S) := by
  letI : Finite ↥S := hS.to_subtype
  exact Finite.of_surjective ZerothHomotopy.mk ZerothHomotopy.mk_surjective

/-- A finite mixed whole carrier remains finite after any ambient open cut. -/
theorem actual_finite_mixed_class_open_components_finite
    (short long : OriginalStopping.Blocks) (k : Fin 8)
    (hlen : (word short).length ≤ (word long).length)
    (hgap : modelGap (.inr (finiteMixedModel k)) =
      (word long).length - (word short).length)
    (hoffset : normalizedOffset (word short) (word long) =
      modelOffset (.inr (finiteMixedModel k)))
    (P0 : Set stablePlane) :
    Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) ∧
      Finite (ConnectedComponents ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
  have hwhole := whole_pair_eq_model_image short long hlen
    (.inr (finiteMixedModel k)) hgap hoffset
  have hfinite : (planeCell short ∩ planeCell long).Finite := by
    rw [hwhole]
    exact (finite_mixed_model k).image _
  letI : Finite
      (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) :=
    finite_components_of_finite _ (hfinite.subset inter_subset_left)
  exact ⟨inferInstance, Finite.of_surjective
    (ZerothHomotopy.toConnectedComponents
      (X := ↥((planeCell short ∩ planeCell long) ∩ interior P0)))
    (ZerothHomotopy.toConnectedComponents_surjective
      (X := ↥((planeCell short ∩ planeCell long) ∩ interior P0)))⟩

/-! FQ's complete whole-pair classification with the finite mixed implication
attached.  The implication is internal: no caller finite classifier or
containment of either complete cell in `P0` is required. -/
theorem all_threshold_whole_classification_with_finite_mixed_open_components
    (q : ℕ) (b c : OriginalStopping.Blocks)
    (hb : StopsAt q b) (hc : StopsAt q c) :
    planeCell b ∩ planeCell c = ∅ ∨
      ∃ (short long : OriginalStopping.Blocks) (m : ModelId),
        ((short = b ∧ long = c) ∨ (short = c ∧ long = b)) ∧
        (word short).length ≤ (word long).length ∧
        modelGap m = (word long).length - (word short).length ∧
        normalizedOffset (word short) (word long) = modelOffset m ∧
        planeCell b ∩ planeCell c =
          wordHomeomorph (word short) '' modelCarrier m ∧
        ((∃ k : Fin 8, m = .inr (finiteMixedModel k)) →
          ∀ P0 : Set stablePlane,
            Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩
              interior P0)) ∧
            Finite (ConnectedComponents ↥((planeCell short ∩ planeCell long) ∩
              interior P0))) := by
  rcases all_threshold_stopping_pair_whole_classified q b c hb hc with
    hempty | ⟨short, long, m, horient, hlen, hgap, hoffset, hwhole⟩
  · exact Or.inl hempty
  · refine Or.inr ⟨short, long, m, horient, hlen, hgap, hoffset, hwhole, ?_⟩
    rintro ⟨k, hkm⟩ P0
    subst m
    exact actual_finite_mixed_class_open_components_finite
      short long k hlen hgap hoffset P0

end RauzyN4.R148ActualFiniteMixedOpenComponents
