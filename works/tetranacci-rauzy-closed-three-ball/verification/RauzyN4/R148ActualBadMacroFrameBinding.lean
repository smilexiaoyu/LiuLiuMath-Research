import RauzyN4.R148WholeCutFrameFinite
import RauzyN4.R148ActualFirstMacroNineDiskTraces
import RauzyN4.R148ActualSecondMacroAttachmentConnectivity
import RauzyN4.R148ActualSecondMacroSupportCoreZero

/-!
UNCOMPILED WORKSPACE CANDIDATE, 2026-10-22. No author Lean/lake/native/lease.

Exact whole-carrier binding of the canonical GI helper frames to the existing
literal first/second macros.  All offsets below are NATIVE integer offsets,
recomputed by normalizedOffset, not archived physical-polynomial coordinates.

Crucial scope: firstMacroClosedAttachment is the full closed old/new
intersection.  The previously refuted firstMacroOpenAttachment is its further
intersection with firstMacroU0.  No closed PC claim here implies open-cut PC.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualBadMacroFrameBinding

open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization R148WholeCutFrameFinite
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroCompleteContacts
open R148ActualFirstMacroNineDiskTraces
open R148ActualSecondMacroLiteralCells R148ActualSecondMacroWholePredecessorContacts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def firstCanonicalFrame : Fin 10 → CutFrame :=
  ![(2, ![1,0,0,0]), (3, ![2,1,0,0]),
    (2, ![1,0,0,1]), (3, ![2,1,0,1]),
    (2, ![1,1,-1,0]), (2, ![1,1,-1,1]), (2, ![1,1,0,-1]),
    (1, ![1,0,-1,1]), (1, ![1,0,0,-1]), (1, ![1,1,-1,-1])]

def secondCanonicalPrefix : Blocks := [0,1,2,0,2,1,1]

def secondCanonicalFrame : Fin 14 → CutFrame :=
  ![(1, ![0,-2,2,0]), (1, ![0,-2,2,1]), (1, ![0,-1,1,0]),
    (1, ![0,-1,1,1]), (2, ![1,-1,1,1]), (3, ![2,0,1,1]),
    (1, ![0,-1,2,-1]), (2, ![1,-1,2,-1]), (3, ![2,0,2,-1]),
    (1, ![0,0,0,0]), (1, ![0,0,0,1]), (2, ![1,0,0,1]),
    (2, ![0,1,1,-1]), (1, ![0,0,1,-1])]

private theorem first_frame_integer_certificate (i : Fin 10) :
    (word firstMacroPrefix).length ≤ (word (firstCutCell i)).length ∧
    (word (firstCutCell i)).length - (word firstMacroPrefix).length =
      (firstCanonicalFrame i).1 ∧
    normalizedOffset (word firstMacroPrefix) (word (firstCutCell i)) =
      (firstCanonicalFrame i).2 := by
  fin_cases i <;> decide +kernel

private theorem second_frame_integer_certificate (i : Fin 14) :
    (word secondCanonicalPrefix).length ≤ (word (secondCutCell i)).length ∧
    (word (secondCutCell i)).length - (word secondCanonicalPrefix).length =
      (secondCanonicalFrame i).1 ∧
    normalizedOffset (word secondCanonicalPrefix) (word (secondCutCell i)) =
      (secondCanonicalFrame i).2 := by
  fin_cases i <;> decide +kernel

/-- Every first-macro complete cell is its entire canonical frame image. -/
theorem first_cell_eq_canonical_frame_image (i : Fin 10) :
    planeCell (firstCutCell i) =
      wordHomeomorph (word firstMacroPrefix) '' frameCarrier (firstCanonicalFrame i) := by
  obtain ⟨hlen, hgap, hoff⟩ := first_frame_integer_certificate i
  rw [planeCell_eq_normalized_image firstMacroPrefix (firstCutCell i) hlen]
  simp only [normalizedCell, frameCarrier, hgap, hoff]

/-- Every second-macro complete cell is its entire canonical frame image.
Index 9 is the trigger; index 2 is the later helper in the actual word order. -/
theorem second_cell_eq_canonical_frame_image (i : Fin 14) :
    planeCell (secondCutCell i) =
      wordHomeomorph (word secondCanonicalPrefix) '' frameCarrier (secondCanonicalFrame i) := by
  obtain ⟨hlen, hgap, hoff⟩ := second_frame_integer_certificate i
  rw [planeCell_eq_normalized_image secondCanonicalPrefix (secondCutCell i) hlen]
  simp only [normalizedCell, frameCarrier, hgap, hoff]

private theorem image_frameUnion_eq_iUnion
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : stablePlane ≃ₜ stablePlane) (f : ι → CutFrame) :
    e '' frameUnion (Finset.univ.image f) = ⋃ i : ι, e '' frameCarrier (f i) := by
  ext x
  constructor
  · rintro ⟨y, ⟨a, ha, hya⟩, rfl⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact mem_iUnion.mpr ⟨i, ⟨y, hya, rfl⟩⟩
  · intro hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact ⟨y, ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hy⟩, rfl⟩

private theorem first_new_frames_binding :
    bad1NewFrames = Finset.univ.image (fun i : Fin 2 =>
      firstCanonicalFrame (newIndex i)) := by
  decide +kernel

private theorem first_old_frames_binding :
    bad1OldFrames = Finset.univ.image (fun i : Fin 8 =>
      firstCanonicalFrame (oldIndex i)) := by
  rw [bad1_old_frames_exact]
  decide +kernel

private theorem second_new_frames_binding :
    bad2NewFrames = Finset.univ.image (fun i : Fin 2 =>
      secondCanonicalFrame (secondNewIndex i)) := by
  decide +kernel

private theorem second_old_frames_binding :
    bad2OldFrames = Finset.univ.image (fun i : Fin 12 =>
      secondCanonicalFrame (secondOldIndex i)) := by
  rw [bad2_old_frames_exact]
  decide +kernel

/-- Exact whole Bad1 support identity, including both complete siblings. -/
theorem bad1_new_whole_image :
    wordHomeomorph (word firstMacroPrefix) '' frameUnion bad1NewFrames =
      firstMacroNewUnion := by
  rw [first_new_frames_binding, image_frameUnion_eq_iUnion]
  simp_rw [← first_cell_eq_canonical_frame_image]
  rfl

/-- Exact complete eight-old Bad1 union, with no source removed. -/
theorem bad1_old_whole_image :
    wordHomeomorph (word firstMacroPrefix) '' frameUnion bad1OldFrames =
      firstMacroOldUnion := by
  rw [first_old_frames_binding, image_frameUnion_eq_iUnion]
  simp_rw [← first_cell_eq_canonical_frame_image]
  rfl

/-- Exact whole Bad2 support identity. -/
theorem bad2_new_whole_image :
    wordHomeomorph (word secondCanonicalPrefix) '' frameUnion bad2NewFrames =
      secondNewSupport := by
  rw [second_new_frames_binding, image_frameUnion_eq_iUnion,
    second_new_support_eq_two_whole_cells]
  simp_rw [← second_cell_eq_canonical_frame_image]
  rfl

/-- Exact complete twelve-old Bad2 union. -/
theorem bad2_old_whole_image :
    wordHomeomorph (word secondCanonicalPrefix) '' frameUnion bad2OldFrames =
      secondOldSupport := by
  rw [second_old_frames_binding, image_frameUnion_eq_iUnion,
    second_old_support_eq_twelve_whole_cells]
  simp_rw [← second_cell_eq_canonical_frame_image]

private theorem homeomorph_image_inter (e : stablePlane ≃ₜ stablePlane)
    (A B : Set stablePlane) : e '' (A ∩ B) = e '' A ∩ e '' B := by
  ext x
  constructor
  · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
    exact ⟨⟨y, hyA, rfl⟩, ⟨y, hyB, rfl⟩⟩
  · rintro ⟨⟨y, hyA, hyx⟩, ⟨z, hzB, hzx⟩⟩
    have hzy : z = y := e.injective (hzx.trans hyx.symm)
    exact ⟨y, ⟨hyA, hzy ▸ hzB⟩, hyx⟩

/-- The requested canonical Bad1 attachment is the FULL CLOSED first macro
attachment.  Its intersection with firstMacroU0 is a different object. -/
theorem bad1_attachment_whole_image :
    wordHomeomorph (word firstMacroPrefix) ''
      (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames) =
        firstMacroClosedAttachment := by
  rw [homeomorph_image_inter, bad1_old_whole_image, bad1_new_whole_image]
  exact inter_comm _ _

/-- The requested canonical Bad2 attachment is the full twelve-old whole
attachment already used by the accepted genuine triple-witness PC theorem. -/
theorem bad2_attachment_whole_image :
    wordHomeomorph (word secondCanonicalPrefix) ''
      (frameUnion bad2OldFrames ∩ frameUnion bad2NewFrames) =
        R148ActualSecondMacroWholePredecessorContacts.secondWhole12Attachment := by
  rw [homeomorph_image_inter, bad2_old_whole_image, bad2_new_whole_image]
  rfl

/-- Scope pin: the historically refuted first open attachment is precisely
the FURTHER cut of the canonical closed attachment by the ten-cell interior. -/
theorem bad1_open_attachment_exact_cut :
    (wordHomeomorph (word firstMacroPrefix) ''
      (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames)) ∩ firstMacroU0 =
        firstMacroOpenAttachment := by
  rw [bad1_attachment_whole_image]
  rfl

/-- The SECOND original Bad2 context, at cut 18.  These are its own complete
labels, not an assertion that its words equal the first Bad2 context's words. -/
def bad2LaterContextPrefix : Blocks := [0,1,2,0,2,0,2,1,1]

def bad2LaterContextCell : Fin 14 → Blocks :=
  ![[0,1,2,0,2,0,0,1,1,0,0,0], [0,1,2,0,2,0,0,1,1,0,1],
    [0,1,2,0,2,0,0,1,2,0,0], [0,1,2,0,2,0,0,1,2,1],
    [0,1,2,0,2,0,0,1,2,2], [0,1,2,0,2,0,0,1,2,3],
    [0,1,2,0,2,0,0,1,3,0], [0,1,2,0,2,0,0,1,3,1],
    [0,1,2,0,2,0,0,1,3,2], [0,1,2,0,2,0,2,1,1,0],
    [0,1,2,0,2,0,2,1,2], [0,1,2,0,2,0,2,1,3],
    [2,1,1,1,1,1,1,0,0,2], [2,1,1,1,1,1,2,0,1]]

private theorem bad2_later_context_stopsAt_nineteen (i : Fin 14) :
    StopsAt 19 (bad2LaterContextCell i) := by
  fin_cases i <;> refine ⟨by decide, by decide, ?_⟩ <;> intro _ <;> decide

private theorem bad2_later_context_integer_certificate (i : Fin 14) :
    (word bad2LaterContextPrefix).length = 18 ∧
    StopsAt 19 (bad2LaterContextCell i) ∧
    (word bad2LaterContextPrefix).length ≤ (word (bad2LaterContextCell i)).length ∧
    (word (bad2LaterContextCell i)).length - (word bad2LaterContextPrefix).length =
      (secondCanonicalFrame i).1 ∧
    normalizedOffset (word bad2LaterContextPrefix) (word (bad2LaterContextCell i)) =
      (secondCanonicalFrame i).2 := by
  refine ⟨by decide, bad2_later_context_stopsAt_nineteen i, ?_⟩
  fin_cases i <;> decide +kernel

/-- Both original Bad2 contexts have exactly the SAME whole native frames
under their own actual cut homeomorphisms, while all actual labels are retained. -/
theorem bad2_later_context_cell_eq_same_canonical_frame_image (i : Fin 14) :
    planeCell (bad2LaterContextCell i) =
      wordHomeomorph (word bad2LaterContextPrefix) '' frameCarrier (secondCanonicalFrame i) := by
  obtain ⟨_, _, hlen, hgap, hoff⟩ := bad2_later_context_integer_certificate i
  rw [planeCell_eq_normalized_image bad2LaterContextPrefix (bad2LaterContextCell i) hlen]
  simp only [normalizedCell, frameCarrier, hgap, hoff]

/-- Exact complete old/support attachment in the second original Bad2
context.  This is an actual whole-set transport, not a profile word identity. -/
theorem bad2_later_context_attachment_whole_image :
    wordHomeomorph (word bad2LaterContextPrefix) ''
      (frameUnion bad2OldFrames ∩ frameUnion bad2NewFrames) =
      (⋃ k : Fin 12, planeCell (bad2LaterContextCell (secondOldIndex k))) ∩
        (⋃ i : Fin 2, planeCell (bad2LaterContextCell (secondNewIndex i))) := by
  rw [homeomorph_image_inter, second_old_frames_binding, second_new_frames_binding,
    image_frameUnion_eq_iUnion, image_frameUnion_eq_iUnion]
  simp_rw [← bad2_later_context_cell_eq_same_canonical_frame_image]

end RauzyN4.R148ActualBadMacroFrameBinding
