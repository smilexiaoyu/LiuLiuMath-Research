import RauzyN4.R148OrderedContextStep
import RauzyN4.R148Bad2HelperQuotientSemantics
import RauzyN4.R148CompleteStoppingClock
import RauzyN4.R148ActualStoppingPairAdmissionBridge
import RauzyN4.R148ActualStoppingLayerHit
import RauzyN4.R148TraceInteriorPortals

/-!
UNCOMPILED WORKSPACE CANDIDATE. No Lean/lake/native/audit or lease was run.
GM is referenced by its frozen root-source public signature, pending the
owning root's native acceptance. No GM/GN/GL source is changed here.

For EVERY complete p whose actual ordered L1 fold is 2472, construct the
actual complete helper b; the caller supplies neither b nor a right L1
state, carry trace, order decoration, point, or geometry hypothesis.
Uniqueness uses equality of whole cells and genuine stopping-layer
non-overlap, not uniqueness of a symbolic address.

The scope is one all-history helper's existence/uniqueness/full two-cell
frame and child00 contact. This is NOT an all-owner partition, full old
contact atlas, attachment PC, ordinary pi1 theorem, or local-core zero.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualBad2HelperRealization

open OriginalStopping OriginalContextCandidateGeometry AffineCylinderInteriors
open R148EqualityTailData R148EqualityTailRealization
open R148AllHistoryContextSemantics R148CompleteStoppingClock
open R148ActualMacroPredecessorNormalization
open R148Bad2HelperQuotientSemantics
open R148ActualOriginalPredecessorOrder R148OrderedHistorySemantics
open Coloured.Common

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- The native LEFT-minus-RIGHT carry. No physical M^4 adapter is used. -/
def helperNativeH : Z4 := R148CarryCoordinates.toNative ![0, 1, 0, 0]

/-- Every field describes actual complete whole cells and actual word order. -/
structure ActualBad2Helper (p b : OriginalStopping.Blocks) : Prop where
  sameStoppingLayer :
    StopsAt (word p).length p ∧ StopsAt (word p).length b
  sameLength : (word b).length = (word p).length
  nativeParentFrame : normalizedOffset (word p) (word b) = -helperNativeH
  rightL1 : bad2L1Fold ((word b).map Prod.fst) = (2460 : Fin 3270)
  later : actualPairWordLT (word p) (word b)
  nativeZeroChildFrame :
    normalizedOffset (word (p ++ [0])) (word (b ++ [0])) = ![-1, 1, 0, 0]
  zeroChildrenCommonPoint :
    ∃ x : stablePlane,
      x ∈ planeCell (p ++ [0]) ∧ x ∈ planeCell (b ++ [0])

private def helperNode : R148GIOrderedHistoryData.OrderedTriple :=
  R148GIOrderedHistoryData.orderedTriple 80 47 orderLess

private theorem helper_node_mem :
    helperNode ∈ R148OrderedContextStep.orderedContextFinset (2472 : Fin 3270) := by
  decide +kernel

private theorem helper_h_native :
    nativeState (80 : Fin 128) = ⟨helperNativeH, 0, 0⟩ := by
  decide +kernel

private theorem helper_h_right_phase : rightPhaseAt (80 : Fin 128) = 0 := by
  decide +kernel

private theorem helper_zero_edge : Edge (80 : Fin 128) (97 : Fin 128) (false, false) := by
  decide +kernel

private theorem diagonal_rebuild (u : PairWord) :
    DiagonalWord u → (u.map Prod.fst).map (fun b => (b, b)) = u := by
  induction u with
  | nil => intro _; rfl
  | cons a u ih =>
    intro hd
    have ha : a.1 = a.2 := hd a (by simp)
    have hu : DiagonalWord u := fun b hb => hd b (by simp [hb])
    have hhead : (a.1, a.1) = a := Prod.ext rfl ha
    simpa only [List.map_cons] using
      congrArg₂ List.cons hhead (ih hu)

private theorem diagonal_tapes_equal (u : PairWord) :
    DiagonalWord u → u.map Prod.fst = u.map Prod.snd := by
  induction u with
  | nil => intro _; rfl
  | cons a u ih =>
    intro hd
    have ha : a.1 = a.2 := hd a (by simp)
    have hu : DiagonalWord u := fun b hb => hd b (by simp [hb])
    simpa only [List.map_cons] using congrArg₂ List.cons ha (ih hu)

private theorem positive_length_of_root_state
    (p : OriginalStopping.Blocks)
    (hleft : bad2L1Fold ((word p).map Prod.fst) = (2472 : Fin 3270)) :
    0 < (word p).length := by
  by_contra hpos
  have hzero : (word p).length = 0 := by omega
  have hnil : word p = [] := List.length_eq_zero_iff.mp hzero
  have hinit : bad2L1Fold [] ≠ (2472 : Fin 3270) := by decide +kernel
  apply hinit
  simpa only [hnil, List.map_nil] using hleft

private theorem complete_stops_at_own_length (p : OriginalStopping.Blocks)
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

private theorem integerM_neg_local (q : Z4) : integerM (-q) = -integerM q := by
  ext i
  fin_cases i <;> simp [integerM, mass] <;> ring

private theorem integerM_iterate_neg_local (n : ℕ) (q : Z4) :
    (integerM^[n]) (-q) = -(integerM^[n]) q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, integerM_neg_local]

private theorem integerM_injective_local : Function.Injective integerM := by
  intro x y h
  have hi := congrArg inverseIntegerM h
  simpa only [inverseIntegerM_integerM] using hi

private theorem offset_of_integral_balance
    (p b : OriginalStopping.Blocks)
    (hbalance : (integerM^[(word p).length]) helperNativeH =
      wordShift (word p) - wordShift (word b)) :
    normalizedOffset (word p) (word b) = -helperNativeH := by
  apply integerM_injective_local.iterate (word p).length
  calc
    (integerM^[(word p).length]) (normalizedOffset (word p) (word b)) =
        wordShift (word b) - wordShift (word p) := by
      apply eq_sub_iff_add_eq.mpr
      exact (add_comm _ _).trans (normalizedOffset_spec (word p) (word b)).symm
    _ = -(integerM^[(word p).length]) helperNativeH := by
      rw [hbalance]
      abel
    _ = (integerM^[(word p).length]) (-helperNativeH) :=
      (integerM_iterate_neg_local _ _).symm

private theorem wordShift_append_zero (u : PairWord) :
    wordShift (u ++ word ([0] : OriginalStopping.Blocks)) = wordShift u := by
  induction u with
  | nil => decide +kernel
  | cons a u ih =>
    simp only [List.cons_append, wordShift, ih]

private theorem offset_zero_children (p b : OriginalStopping.Blocks) :
    normalizedOffset (word (p ++ [0])) (word (b ++ [0])) =
      inverseIntegerM (normalizedOffset (word p) (word b)) := by
  have hzeroLen : (word ([0] : OriginalStopping.Blocks)).length = 1 := rfl
  unfold normalizedOffset
  simp only [word_append, List.length_append, hzeroLen, wordShift_append_zero]
  exact Function.iterate_succ_apply' inverseIntegerM _ _

private theorem trace_append_local
    {i j k : Fin 128} {u v : PairWord}
    (hu : Trace i u j) (hv : Trace j v k) : Trace i (u ++ v) k := by
  induction hu generalizing k v with
  | nil => exact hv
  | cons he hu ih =>
    exact Trace.cons he (ih hv)

private theorem zero_children_contact_of_trace
    (p b : OriginalStopping.Blocks) (w : PairWord)
    (ht : Trace zeroStateId w (80 : Fin 128))
    (hleftWord : leftWord w = word p) (hrightWord : rightWord w = word b) :
    ∃ x : stablePlane,
      x ∈ planeCell (p ++ [0]) ∧ x ∈ planeCell (b ++ [0]) := by
  let wz : PairWord := w ++ [(false, false)]
  have hlast : Trace (80 : Fin 128) [(false, false)] (97 : Fin 128) :=
    Trace.cons helper_zero_edge (Trace.nil 97)
  have htz : Trace zeroStateId wz (97 : Fin 128) := trace_append_local ht hlast
  have hreal := zero_initial_trace_realizes_same_point htz
  have hleftZero : leftWord wz = word (p ++ [0]) := by
    calc
      leftWord wz = leftWord w ++ [(false, false)] := by simp [wz, leftWord]
      _ = word p ++ [(false, false)] := congrArg (fun q => q ++ [(false, false)]) hleftWord
      _ = word (p ++ [0]) := by rw [word_append]; rfl
  have hrightZero : rightWord wz = word (b ++ [0]) := by
    calc
      rightWord wz = rightWord w ++ [(false, false)] := by simp [wz, rightWord]
      _ = word b ++ [(false, false)] := congrArg (fun q => q ++ [(false, false)]) hrightWord
      _ = word (b ++ [0]) := by rw [word_append]; rfl
  have hleftPrefix :
      prefixRight (word (p ++ [0])) (tailDigitL 97) =
        prefixLeft wz (tailDigitL 97) := by
    rw [← hleftZero]
    exact R148TraceInteriorPortals.prefixRight_leftWord _ _
  have hrightPrefix :
      prefixRight (word (b ++ [0])) (tailDigitR 97) =
        prefixRight wz (tailDigitR 97) := by
    rw [← hrightZero]
    exact prefixRight_rightWord _ _
  have htile : originalCode (prefixLeft wz (tailDigitL 97)) ∈ originalTile :=
    ⟨prefixLeft wz (tailDigitL 97), hreal.1, rfl⟩
  let x : stablePlane :=
    ⟨originalCode (prefixLeft wz (tailDigitL 97)), originalTile_subset_plane htile⟩
  refine ⟨x, ?_, ?_⟩
  · change (x : R4) ∈ cylinder (p ++ [0])
    refine ⟨tailDigitL 97, ?_, ?_⟩
    · simpa only [hleftPrefix] using hreal.1
    · change originalCode (prefixRight (word (p ++ [0])) (tailDigitL 97)) =
        originalCode (prefixLeft wz (tailDigitL 97))
      rw [hleftPrefix]
  · change (x : R4) ∈ cylinder (b ++ [0])
    refine ⟨tailDigitR 97, ?_, ?_⟩
    · simpa only [hrightPrefix] using hreal.2.1
    · change originalCode (prefixRight (word (b ++ [0])) (tailDigitR 97)) =
        originalCode (prefixLeft wz (tailDigitL 97))
      rw [hrightPrefix]
      exact hreal.2.2

private theorem actual_bad2_helper_exists
    (p : OriginalStopping.Blocks)
    (hleft : bad2L1Fold ((word p).map Prod.fst) = (2472 : Fin 3270)) :
    ∃ b : OriginalStopping.Blocks, ActualBad2Helper p b := by
  have hpPos := positive_length_of_root_state p hleft
  have hfold :
      ((word p).map Prod.fst).foldl R148GIOrderedHistoryData.orderedContextNext
        R148GIOrderedHistoryData.orderedInitialContextId = (2472 : Fin 3270) := by
    have hstep :
        R148Bad2HelperQuotientData.bad2ActualOrderedContextNext =
          R148GIOrderedHistoryData.orderedContextNext := by
      funext i bit
      rfl
    simpa only [bad2L1Fold, hstep] using hleft
  have hnode : helperNode ∈ R148OrderedContextStep.orderedContextFinset
      (((word p).map Prod.fst).foldl R148GIOrderedHistoryData.orderedContextNext
        R148GIOrderedHistoryData.orderedInitialContextId) := by
    rw [hfold]
    exact helper_node_mem
  obtain ⟨w, hbits, ht, _, horder⟩ :=
    R148OrderedContextStep.ordered_actualPairWord_witness _ helperNode hnode
  have htH : Trace zeroStateId w (80 : Fin 128) := by
    simpa only [helperNode, R148GIOrderedHistoryData.orderedTriple] using ht
  have hwLen : w.length = (word p).length := by
    simpa only [List.length_map] using congrArg List.length hbits
  have hwPos : 0 < w.length := by omega
  have hAllowed : Allowed (rightPhaseAt (80 : Fin 128)) 0 :=
    Or.inl ⟨helper_h_right_phase, rfl⟩
  obtain ⟨b, hbStop, hbWord, hbLen⟩ := trace_completion_realized htH hwPos 0 hAllowed
  have hbWord' : word b = rightWord w := by
    simpa only [completion_zero, List.append_nil] using hbWord
  have hbLength : (word b).length = (word p).length := by
    simpa only [Nat.add_zero, hwLen] using hbLen
  have hleftWord : leftWord w = word p := by
    calc
      leftWord w = (w.map Prod.fst).map (fun b => (b, b)) := by
        simp only [leftWord, List.map_map, Function.comp_def]
      _ = ((word p).map Prod.fst).map (fun b => (b, b)) :=
        congrArg (fun q : List Bool => q.map (fun b => (b, b))) hbits
      _ = word p := diagonal_rebuild _ (word_diagonal p)
  have hbFst : (word b).map Prod.fst = w.map Prod.snd := by
    rw [hbWord']
    simp only [rightWord, List.map_map, Function.comp_def]
  have hbSnd : (word b).map Prod.snd = w.map Prod.snd := by
    rw [hbWord']
    simp only [rightWord, List.map_map, Function.comp_def]
  have hleftW : bad2L1Fold (w.map Prod.fst) = (2472 : Fin 3270) := by
    rw [hbits]
    exact hleft
  have hrightW := bad2_actual_right_l1_sync htH hleftW
    (by simpa only [helperNativeH] using helper_h_native)
  have hright : bad2L1Fold ((word b).map Prod.fst) = (2460 : Fin 3270) := by
    rw [hbFst]
    exact hrightW
  have horderLess : orderTagRead orderEqual w = orderLess := by
    simpa only [helperNode, R148GIOrderedHistoryData.orderedTriple] using horder
  have hlater : actualPairWordLT (word p) (word b) := by
    have hpTapes := diagonal_tapes_equal (word p) (word_diagonal p)
    change actualOriginalLT ((word p).map Prod.snd) ((word b).map Prod.snd)
    rw [← hpTapes, ← hbits, hbSnd]
    exact (orderTagRead_less_iff_actualLeftRightLT w).mp horderLess
  have hcarry : wordCarry 0 w = helperNativeH := by
    have hc := trace_native_carry htH
    have hz : R148CarryCoordinates.toNative (carryAt zeroStateId) = 0 := by decide +kernel
    have hh : R148CarryCoordinates.toNative (carryAt (80 : Fin 128)) = helperNativeH := by
      decide +kernel
    simpa only [hz, hh] using hc
  have hbalance : (integerM^[(word p).length]) helperNativeH =
      wordShift (word p) - wordShift (word b) := by
    have hi := R148ActualStoppingPairAdmissionBridge.wordCarry_integer_balance 0 w
    rw [hcarry, hleftWord, ← hbWord', hwLen] at hi
    simpa only [zero_add] using hi
  have hframe := offset_of_integral_balance p b hbalance
  have hzeroFrame :
      normalizedOffset (word (p ++ [0])) (word (b ++ [0])) = ![-1, 1, 0, 0] := by
    calc
      _ = inverseIntegerM (normalizedOffset (word p) (word b)) := offset_zero_children p b
      _ = inverseIntegerM (-helperNativeH) := congrArg inverseIntegerM hframe
      _ = ![-1, 1, 0, 0] := by decide +kernel
  refine ⟨b, ?_⟩
  exact
    { sameStoppingLayer :=
        ⟨complete_stops_at_own_length p hpPos, by simpa only [hwLen] using hbStop⟩
      sameLength := hbLength
      nativeParentFrame := hframe
      rightL1 := hright
      later := hlater
      nativeZeroChildFrame := hzeroFrame
      zeroChildrenCommonPoint :=
        zero_children_contact_of_trace p b w htH hleftWord hbWord'.symm }

private theorem actual_bad2_helper_unique
    (p b c : OriginalStopping.Blocks)
    (hb : ActualBad2Helper p b) (hc : ActualBad2Helper p c) : b = c := by
  have hbc : planeCell b = planeCell c := by
    rw [planeCell_eq_normalized_image p b (le_of_eq hb.sameLength.symm),
      planeCell_eq_normalized_image p c (le_of_eq hc.sameLength.symm)]
    simp only [normalizedCell, hb.sameLength, hc.sameLength,
      Nat.sub_self, hb.nativeParentFrame, hc.nativeParentFrame]
  by_contra hne
  have hdis := R148ActualStoppingLayerHit.stopping_layer_interiors_disjoint
    (word p).length b c
    ((mem_stoppingWords _ b).mpr hb.sameStoppingLayer.2)
    ((mem_stoppingWords _ c).mpr hc.sameStoppingLayer.2) hne
  have hnonempty : (interior (planeCell b)).Nonempty := by
    rw [planeCell_eq_planeCylinder]
    exact planeCylinder_interior_nonempty _
  obtain ⟨x, hxb⟩ := hnonempty
  have hxc : x ∈ interior (planeCell c) := by rwa [← hbc]
  exact Set.disjoint_left.mp hdis hxb hxc

/-- One actual complete helper is constructed, and is unique, for every
complete left history in state 2472. No helper/right-state/point assumption.
Both whole zero children retain the SAME actual point. -/
theorem actual_bad2_helper_existsUnique
    (p : OriginalStopping.Blocks)
    (hleft : bad2L1Fold ((word p).map Prod.fst) = (2472 : Fin 3270)) :
    ∃! b : OriginalStopping.Blocks, ActualBad2Helper p b := by
  obtain ⟨b, hb⟩ := actual_bad2_helper_exists p hleft
  refine ⟨b, hb, ?_⟩
  intro c hc
  exact actual_bad2_helper_unique p c b hc hb

end RauzyN4.R148ActualBad2HelperRealization
