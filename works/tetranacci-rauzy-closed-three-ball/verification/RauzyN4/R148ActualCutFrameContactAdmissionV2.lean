import RauzyN4.R148ActualAllQPredecessorCutAtlas
import RauzyN4.R148ActualStoppingPairAdmissionBridge
import RauzyN4.R148WholeCutFrameFinite

/-!
LOCAL REVIEWED COPY OF UNCOMPILED WORKSPACE CANDIDATE V2.
No Lean/lake/native/audit/lease run.

The original bytes are preserved in admission_original/.  The only proof
changes replace two unsupported rcases constructor-branch forms by cases
branches followed by rcases of the existential payload.  No mathematical
statement, premise or proof expression is otherwise changed.

The intended input is an actual endpoint certificate and a genuine whole-cell
intersection.  `p : OriginalStopping.Blocks` is a list of legal complete
return blocks, so its own stopping fact is proved locally: positive-length
`p` uses the complete-word `StopsAt` construction, while the zero-length case
reduces to `p=[]` and directly proves `StopsAt 1 [c]`.

The proof is deliberately independent of a caller table, an admission bit,
an affine identity supplied by the caller, or a finite address sample.  It
uses the actual endpoint offset and the FQ whole-pair classification, then
proves the common-parent integer rebase identity needed by
`orientedPairFrame`.
-/

noncomputable section
open Set

namespace RauzyN4.R148ActualCutFrameContactAdmissionV2

open OriginalStopping
open R148CarryCoordinates
open R148ActualMacroPredecessorNormalization
open R148ActualOrderedEndpointWholeCell
open R148ActualStoppingPairAdmissionBridge
open R148WholeCutFrameFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

abbrev GI := R148GIOrderedHistoryData.OrderedTriple

private theorem integerM_sub_local (u v : Z4) :
    integerM (u - v) = integerM u - integerM v := by
  ext i
  fin_cases i <;> simp [integerM, mass] <;> ring

private theorem integerM_iterate_sub_local (q : ℕ) (u v : Z4) :
    (integerM^[q]) (u - v) = (integerM^[q]) u - (integerM^[q]) v := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [Function.iterate_succ_apply', ih, integerM_sub_local,
        Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem integerM_injective_local : Function.Injective integerM := by
  intro u v h
  simpa only [inverseIntegerM_integerM] using congrArg inverseIntegerM h

private theorem inverse_iterate_integerM_local (n : ℕ) (q : Z4) :
    (inverseIntegerM^[n]) ((integerM^[n]) q) = q := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply' integerM,
        Function.iterate_succ_apply inverseIntegerM,
        inverseIntegerM_integerM, ih]

private theorem inverse_iterate_add_cancel (q r : ℕ) (z : Z4) :
    (inverseIntegerM^[q+r]) ((integerM^[q]) z) =
      (inverseIntegerM^[r]) z := by
  rw [show q + r = r + q by omega, Function.iterate_add_apply]
  rw [inverse_iterate_integerM_local]

private theorem normalizedOffset_append_right (base suffix : PairWord) :
    normalizedOffset base (base ++ suffix) = wordShift suffix := by
  unfold normalizedOffset
  rw [wordShift_append]
  rw [show wordShift base + (integerM^[base.length]) (wordShift suffix) -
      wordShift base = (integerM^[base.length]) (wordShift suffix) by abel]
  exact inverse_iterate_integerM_local _ _

/- The exact same-parent-chart rebase identity used by both length orders. -/
private theorem normalizedOffset_pair_from_common_base
    {base short long : PairWord} {r : ℕ} {a b : Z4}
    (hlen : short.length = base.length + r)
    (ha : normalizedOffset base short = a)
    (hb : normalizedOffset base long = b) :
    normalizedOffset short long = (inverseIntegerM^[r]) (b - a) := by
  have hshort : wordShift short = wordShift base +
      (integerM^[base.length]) a := by
    simpa [ha] using normalizedOffset_spec base short
  have hlong : wordShift long = wordShift base +
      (integerM^[base.length]) b := by
    simpa [hb] using normalizedOffset_spec base long
  have hpair : (integerM^[short.length])
      (normalizedOffset short long) = wordShift long - wordShift short := by
    apply eq_sub_iff_add_eq.mpr
    exact (add_comm _ _).trans (normalizedOffset_spec short long).symm
  apply integerM_injective_local.iterate short.length
  calc
    (integerM^[short.length]) (normalizedOffset short long) =
        wordShift long - wordShift short := hpair
    _ = (integerM^[base.length]) (b - a) := by
      rw [hlong, hshort, integerM_iterate_sub_local]
      abel
    _ = (integerM^[short.length]) ((inverseIntegerM^[r]) (b - a)) := by
      rw [hlen, Function.iterate_add_apply, integerM_iterate_inverse]

private theorem word_append_colour (p : Blocks) (c : Coloured.Colour) :
    word (p ++ [c]) = word p ++ returnWord c.val := by
  rw [word_append]
  simp only [word, List.append_nil]

private theorem singleton_stopsAt (c : Coloured.Colour) :
    StopsAt 1 [c] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [word]
  · simp
  · intro _
    simp [word]

private theorem complete_stops_at_own_length (p : Blocks)
    (hpos : 0 < (word p).length) : StopsAt (word p).length p := by
  refine ⟨le_rfl, ?_, ?_⟩
  · constructor
    · intro hp
      subst p
      simp only [word_nil, List.length_nil] at hpos
      omega
    · intro hz
      exact False.elim ((Nat.ne_of_gt hpos) hz)
  · intro hp
    have hlen := congrArg List.length (word_dropLast_decomposition p hp)
    simp only [List.length_append, returnWord_length] at hlen
    omega

private theorem append_colour_stopsAt_succ
    (p : Blocks) (c : Coloured.Colour) :
    StopsAt ((word p).length + 1) (p ++ [c]) := by
  by_cases hq : (word p).length = 0
  · have hplen : p.length ≤ (word p).length :=
      blocks_length_le_word_length p
    have hpempty : p = [] :=
      List.length_eq_zero_iff.mp (by omega)
    subst p
    simpa [word] using singleton_stopsAt c
  · obtain ⟨hs, _, _⟩ :=
      R148ActualSecondMacroStoppingCompletion.append_new_return_stopsAt_succ
        (complete_stops_at_own_length p (by omega))
        (by omega) rfl c.val c.isLt
    have hc : (⟨c.val, c.isLt⟩ : Coloured.Colour) = c := Fin.ext (by rfl)
    simpa [hc] using hs

private theorem child_length
    (p : Blocks) (c : Coloured.Colour) :
    (word (p ++ [c])).length = (word p).length + c.val + 1 := by
  rw [word_append_colour, List.length_append, returnWord_length]
  omega

theorem contactRelevant_of_actual_endpoint
    (p : Blocks) (c : Coloured.Colour) (t : GI) (n : ℕ)
    (b : Blocks)
    (hcell : ActualEndpointCompleteCell p t n b)
    (hcontact : (planeCell (p ++ [c]) ∩ planeCell b).Nonempty) :
    contactRelevant (childCutFrame c.val) (endpointCutFrame t n) := by
  have hchild : StopsAt ((word p).length + 1) (p ++ [c]) :=
    append_colour_stopsAt_succ p c
  have hchildLength := child_length p c
  have hchildOffset : normalizedOffset (word p) (word (p ++ [c])) =
      wordShift (returnWord c.val) := by
    rw [word_append_colour]
    exact normalizedOffset_append_right _ _
  by_cases hcn : c.val ≤ n
  · have hlen : (word (p ++ [c])).length ≤ (word b).length := by
      rw [hchildLength, hcell.length]
      omega
    cases ordered_stopping_pair_whole_classification
        (q := (word p).length + 1) (by omega)
        (p ++ [c]) b hchild hcell.complete hlen with
      | inl hempty =>
          have : ¬ (planeCell (p ++ [c]) ∩ planeCell b).Nonempty := by
            rw [hempty]
            simp
          exact (this hcontact).elim
      | inr hmodel =>
          rcases hmodel with ⟨m, hgap, hoffset, _⟩
          have hgap' : modelGap m = n - c.val := by
            rw [hgap, hcell.length, hchildLength]
            omega
          have hpair := normalizedOffset_pair_from_common_base
            (base := word p) (short := word (p ++ [c])) (long := word b)
            (r := c.val + 1) (a := wordShift (returnWord c.val))
            (b := endpointCutOffset t n)
            (by rw [hchildLength]; omega) hchildOffset hcell.offset
          refine ⟨m, ?_⟩
          unfold orientedPairFrame modelFrame childCutFrame endpointCutFrame
          rw [if_pos (by omega)]
          apply Prod.ext
          · omega
          · simpa [endpointCutOffset] using hpair.symm.trans hoffset
  · have hnc : n ≤ c.val := by omega
    have hlen : (word b).length ≤ (word (p ++ [c])).length := by
      rw [hcell.length, hchildLength]
      omega
    have hcontact' : (planeCell b ∩ planeCell (p ++ [c])).Nonempty := by
      simpa only [inter_comm] using hcontact
    cases ordered_stopping_pair_whole_classification
        (q := (word p).length + 1) (by omega)
        b (p ++ [c]) hcell.complete hchild hlen with
      | inl hempty =>
          have : ¬ (planeCell b ∩ planeCell (p ++ [c])).Nonempty := by
            rw [hempty]
            simp
          exact (this hcontact').elim
      | inr hmodel =>
          rcases hmodel with ⟨m, hgap, hoffset, _⟩
          have hgap' : modelGap m = c.val - n := by
            rw [hgap, hcell.length, hchildLength]
            omega
          have hpair := normalizedOffset_pair_from_common_base
            (base := word p) (short := word b) (long := word (p ++ [c]))
            (r := n + 1) (a := endpointCutOffset t n)
            (b := wordShift (returnWord c.val))
            (by rw [hcell.length]; omega) hcell.offset hchildOffset
          refine ⟨m, ?_⟩
          unfold orientedPairFrame modelFrame childCutFrame endpointCutFrame
          rw [if_neg (by omega)]
          apply Prod.ext
          · omega
          · simpa [endpointCutOffset] using hpair.symm.trans hoffset

end RauzyN4.R148ActualCutFrameContactAdmissionV2
