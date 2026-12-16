import RauzyN4.R148ActualStoppingPairAdmissionBridge
import RauzyN4.R148ActualRecursivePortFullPeano

/-!
The recursive member of the COMPLETE 19+28 stopping-pair classification.

The two whole cells, not merely their intersection, are transported by the
same ambient homeomorphism.  Consequently the previously proved dense
recursive port remains inside every open cut whose ambient set contains
both complete cells.  No common prefix, second-macro membership, finite
address sample, or caller-supplied connectedness certificate is required.

This proves the open port of mixed model 22 at every actual stopping
threshold.  It does not assert finite open components for the other models,
connectedness of a whole predecessor attachment, or local pi1 vanishing.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualRecursiveClassOpenPorts
open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization
open R148ActualStoppingPairAdmissionBridge
open R148ActualRecursivePortAffine

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

private theorem recursive_frame_binding :
    (word aBlocks).length - (word bBlocks).length = modelGap (.inr (22 : Fin 28)) ∧
      normalizedOffset (word bBlocks) (word aBlocks) =
        modelOffset (.inr (22 : Fin 28)) := by
  decide +kernel

private def recursiveTransport (short : OriginalStopping.Blocks) : stablePlane ≃ₜ stablePlane :=
  (wordHomeomorph (word bBlocks)).symm.trans (wordHomeomorph (word short))

private theorem recursive_transport_cells (short long : OriginalStopping.Blocks)
    (hlen : (word short).length ≤ (word long).length)
    (hgap : modelGap (.inr (22 : Fin 28)) =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) =
      modelOffset (.inr (22 : Fin 28))) :
    recursiveTransport short '' B = planeCell short ∧
      recursiveTransport short '' A = planeCell long := by
  have hBA : (word bBlocks).length ≤ (word aBlocks).length := by decide
  have hn : normalizedCell short long = normalizedCell bBlocks aBlocks := by
    unfold normalizedCell
    rw [← hgap, hoff, recursive_frame_binding.1, recursive_frame_binding.2]
  constructor
  · rw [B, planeCell_eq_homeomorph_image bBlocks,
      planeCell_eq_homeomorph_image short, image_image]
    congr 1
    funext x
    simp [recursiveTransport]
  · rw [A, planeCell_eq_normalized_image bBlocks aBlocks hBA,
      planeCell_eq_normalized_image short long hlen, hn, image_image]
    congr 1
    funext x
    simp [recursiveTransport]

/-- Any complete pair having the actual recursive affine frame has a
path-connected open overlap in EVERY ambient set containing both whole
cells.  The numerical frame is the literal mixed model 22; only actual
length and integer-offset equalities are premises. -/
theorem actual_recursive_class_open_overlap_isPathConnected
    (short long : OriginalStopping.Blocks)
    (hlen : (word short).length ≤ (word long).length)
    (hgap : modelGap (.inr (22 : Fin 28)) =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) =
      modelOffset (.inr (22 : Fin 28)))
    (P0 : Set stablePlane) (hpair : planeCell short ∪ planeCell long ⊆ P0) :
    IsPathConnected ((planeCell short ∩ planeCell long) ∩ interior P0) := by
  let e := recursiveTransport short
  obtain ⟨hB, hA⟩ := recursive_transport_cells short long hlen hgap hoff
  change e '' B = planeCell short at hB
  change e '' A = planeCell long at hA
  have hpull : A ∪ B ⊆ e ⁻¹' P0 := by
    intro x hx
    rcases hx with ha | hb
    · apply hpair
      right
      rw [← hA]
      exact mem_image_of_mem e ha
    · apply hpair
      left
      rw [← hB]
      exact mem_image_of_mem e hb
  have hpath := R148ActualRecursivePortFullPeano.actual_P0_open_overlap_isPathConnected
    (e ⁻¹' P0) hpull
  have himage : e '' (F ∩ interior (e ⁻¹' P0)) =
      (planeCell short ∩ planeCell long) ∩ interior P0 := by
    rw [← e.preimage_interior, F, image_inter e.injective,
      image_inter e.injective, hA, hB, image_preimage_eq _ e.surjective,
      inter_comm (planeCell long) (planeCell short)]
  rw [← himage]
  exact hpath.image e.continuous

/-- All thresholds and all original complete stopping pairs retain the
actual whole-frame classification AND the proved recursive open-port
branch.  The orientation is explicit, so reverse-ordered pairs are also
covered.  Other models carry no open-port claim in this theorem. -/
theorem all_threshold_whole_classification_with_recursive_open_port
    (q : ℕ) (b c : OriginalStopping.Blocks) (hb : StopsAt q b) (hc : StopsAt q c) :
    planeCell b ∩ planeCell c = ∅ ∨
      ∃ (short long : OriginalStopping.Blocks) (m : ModelId),
        ((short = b ∧ long = c) ∨ (short = c ∧ long = b)) ∧
        (word short).length ≤ (word long).length ∧
        modelGap m = (word long).length - (word short).length ∧
        normalizedOffset (word short) (word long) = modelOffset m ∧
        planeCell b ∩ planeCell c = wordHomeomorph (word short) '' modelCarrier m ∧
        (m = .inr (22 : Fin 28) →
          ∀ (P0 : Set stablePlane), planeCell b ∪ planeCell c ⊆ P0 →
            IsPathConnected ((planeCell b ∩ planeCell c) ∩ interior P0)) := by
  rcases all_threshold_stopping_pair_whole_classified q b c hb hc with
    hempty | ⟨short, long, m, horient, hlen, hgap, hoff, hwhole⟩
  · exact Or.inl hempty
  · refine Or.inr ⟨short, long, m, horient, hlen, hgap, hoff, hwhole, ?_⟩
    intro hm P0 hpair
    subst m
    rcases horient with ⟨hshort, hlong⟩ | ⟨hshort, hlong⟩
    · have hp : planeCell short ∪ planeCell long ⊆ P0 := by
        rw [hshort, hlong]
        exact hpair
      have hpath := actual_recursive_class_open_overlap_isPathConnected
        short long hlen hgap hoff P0 hp
      rw [hshort, hlong] at hpath
      exact hpath
    · have hp : planeCell short ∪ planeCell long ⊆ P0 := by
        rw [hshort, hlong, union_comm (planeCell c) (planeCell b)]
        exact hpair
      have hpath := actual_recursive_class_open_overlap_isPathConnected
        short long hlen hgap hoff P0 hp
      rw [hshort, hlong, inter_comm (planeCell c) (planeCell b)] at hpath
      exact hpath

end RauzyN4.R148ActualRecursiveClassOpenPorts
