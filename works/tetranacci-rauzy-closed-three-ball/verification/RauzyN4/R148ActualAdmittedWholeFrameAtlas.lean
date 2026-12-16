import RauzyN4.R148ActualAllQPredecessorCutAtlas
import RauzyN4.R148WholeCutFrameFinite
import RauzyN4.R148ActualCutFrameContactAdmissionV2

/-!
  The actual ordinary whole attachment equals the contact-filtered finite
  whole-frame atlas, under one actual complete-parent homeomorphism.

  No contactRelevant premise, chosen finite endpoint family, actual frame
  identity, topology hypothesis, saturation guard or q lower bound is supplied
  by the caller.  Genuine whole contact gives the missing admission in the
  forward direction.  GQ's complete endpoint realization gives actual old
  cells in the reverse direction.  The global ordinary union remains the
  unrestricted actual predicate; only its intersection is localized.

  This source does not repeat any finite row enumeration.  It does not claim
  that the 202 symbolic profiles have been identified with GP's 200 literal
  good full-word models or with the two owner macro models.

  Static Lean 4.33.1 candidate.  Lean/lake/native/audit/lease NOT RUN.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualAdmittedWholeFrameAtlas

open OriginalStopping AffineCylinderInteriors
open R148GIOrderedHistoryData R148OrderedContextStep
open R148ActualRecursivePortAffine hiding Blocks
open R148ActualMacroPredecessorNormalization
open R148ActualStoppingSourceSeed R148ActualOrderedEndpointWholeCell
open R148ActualAllQPredecessorCutAtlas R148WholeCutFrameFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem singleton_cell_eq_child_frame (c : Coloured.Colour) :
    planeCell ([c] : Blocks) = frameCarrier (childCutFrame c.val) := by
  have hmap (x : stablePlane) :
      wordHomeomorph (word ([c] : Blocks)) x =
        normalFormHomeomorph (c.val + 1) (wordShift (returnWord c.val)) x := by
    apply Subtype.ext
    rw [wordHomeomorph_formula, normalFormHomeomorph_val]
    simp only [word, List.append_nil, returnWord_length]
  rw [planeCell_eq_homeomorph_image]
  change wordHomeomorph (word ([c] : Blocks)) '' planeTranslate 0 =
    normalFormHomeomorph (c.val + 1) (wordShift (returnWord c.val)) ''
      planeTranslate 0
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (hmap y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, hmap y⟩

/-- The WHOLE actual ordinary attachment at any complete parent and return
colour has exactly the admitted integer-frame atlas.  The only inputs are
the actual complete Blocks parent and its legal return colour. -/
theorem actual_ordinary_attachment_eq_admitted_whole_frames
    (p : Blocks) (c : Coloured.Colour) :
    planeCell (p ++ [c]) ∩ actualOrdinaryPredecessorUnion p c =
      wordHomeomorph (word p) ''
        (frameCarrier (childCutFrame c.val) ∩
          frameUnion (cutFrameFinset
            (((word p).map Prod.fst).foldl orderedContextNext
              orderedInitialContextId) c)) := by
  have hnew : planeCell (p ++ [c]) =
      wordHomeomorph (word p) '' frameCarrier (childCutFrame c.val) := by
    rw [planeCell_append p [c], singleton_cell_eq_child_frame c]
  ext x
  constructor
  · rintro ⟨hxNew, hxOld⟩
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hxOld
    change actualOrdinaryPredecessor p c b at hb
    obtain ⟨t, ht, n, hn, hcell⟩ :=
      actual_child_whole_contact_has_ordered_endpoint p c b hb.1
        ⟨x, hxNew, hxb⟩
    have hcontact : contactRelevant (childCutFrame c.val) (endpointCutFrame t n) :=
      R148ActualCutFrameContactAdmissionV2.contactRelevant_of_actual_endpoint
        p c t n b hcell ⟨x, hxNew, hxb⟩
    have hpred : R148WholeCutFrameFinite.endpointOrdinaryPredecessor
        t c.val n := (hcell.predecessor c).mp hb
    have hn4 : n < 4 := by omega
    let k : Fin 4 := ⟨n, hn4⟩
    have hf : endpointCutFrame t n ∈ cutFrameFinset
        (((word p).map Prod.fst).foldl orderedContextNext
          orderedInitialContextId) c := by
      apply (mem_cutFrameFinset _ c (endpointCutFrame t n)).mpr
      exact ⟨t, ht, k, hn, hpred, hcontact, rfl⟩
    obtain ⟨y, hyNew, hxy⟩ := hnew ▸ hxNew
    obtain ⟨z, hzCarrier, hxz⟩ := hcell.whole ▸ hxb
    have hzy : z = y := (wordHomeomorph (word p)).injective
      (hxz.trans hxy.symm)
    have hyFrame : y ∈ frameCarrier (endpointCutFrame t n) := by
      change y ∈ endpointCutCarrier t n
      exact hzy ▸ hzCarrier
    exact ⟨y, ⟨hyNew, ⟨endpointCutFrame t n, hf, hyFrame⟩⟩, hxy⟩
  · rintro ⟨y, ⟨hyNew, hyFrames⟩, rfl⟩
    obtain ⟨f, hf, hyf⟩ := hyFrames
    obtain ⟨t, ht, n, hn, hpred, _, hframe⟩ :=
      (mem_cutFrameFinset _ c f).mp hf
    obtain ⟨b, hcell, _⟩ :=
      ordered_endpoint_complete_cell_existsUnique p t ht n.val hn
    have hb : actualOrdinaryPredecessor p c b :=
      (hcell.predecessor c).mpr hpred
    refine ⟨?_, Set.mem_iUnion₂.mpr ⟨b, hb, ?_⟩⟩
    · rw [hnew]
      exact ⟨y, hyNew, rfl⟩
    · rw [hcell.whole]
      refine ⟨y, ?_, rfl⟩
      change y ∈ frameCarrier (endpointCutFrame t n.val)
      rw [hframe]
      exact hyf

/-- Every actual primitive-new label obtains the admitted whole-frame atlas
in the chart of its own actual unsafe complete parent, for every q. -/
theorem all_q_actual_primitive_new_attachment_eq_admitted_whole_frames
    (q : ℕ) (a : Blocks)
    (hnew : primitiveNew (interior (planeTranslate 0)) q a) :
    ∃ p : Blocks, ∃ c : Coloured.Colour,
      (word p).length = q ∧ a = p ++ [c] ∧
      planeCell a ∩ actualOrdinaryPredecessorUnionAt q a =
        wordHomeomorph (word p) ''
          (frameCarrier (childCutFrame c.val) ∩
            frameUnion (cutFrameFinset
              (((word p).map Prod.fst).foldl orderedContextNext
                orderedInitialContextId) c)) := by
  obtain ⟨p, c, ha, hp, _, _⟩ :=
    (primitiveNew_iff_explicit_prefix
      (interior (planeTranslate 0)) q hnew.1).mp hnew
  refine ⟨p, c, hp, ha, ?_⟩
  rw [ha, ← hp]
  exact actual_ordinary_attachment_eq_admitted_whole_frames p c

end RauzyN4.R148ActualAdmittedWholeFrameAtlas
