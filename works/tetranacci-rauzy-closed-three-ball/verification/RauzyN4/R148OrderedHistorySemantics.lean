import RauzyN4.R148AllHistoryContextSemantics
import RauzyN4.R148ActualOriginalPredecessorOrder
import RauzyN4.R148ActualSecondMacroStoppingCompletion
import RauzyN4.R148EPActualPredicateBridge

/-!
  Ordered all-history semantics for the R148 observer.

  This is a work candidate for the ordered source-factor bridge.  It decorates
  every actual `(equality state, boundary belief)` node with the frozen
  comparison of the two literal Bool prefixes.  The witness in
  `orderedHistoryRelation` is still an actual `PairWord`; no representative
  word, `Blocks` order, or finite-depth assumption occurs here.

  `OrderTag` is deliberately `Fin 3` so the later ordered data/step modules can
  use the same literal values: 0 = right < left, 1 = equal, 2 = right > left.
  The concrete 3270 row table is intentionally not fabricated in this file;
  `finite_ordered_rows_bind_all_histories` is the exact consumer theorem for
  the later data and step certificates.
-/
noncomputable section
open Set
namespace RauzyN4.R148OrderedHistorySemantics

open RauzyN4.R148AllHistoryContextSemantics
open RauzyN4.R148BoundaryObserver
open RauzyN4.R148ActualOriginalPredecessorOrder
open RauzyN4.R148EqualityTailData
open RauzyN4.R148EqualityTailRealization

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- 0 = right prefix is smaller, 1 = equal, 2 = right prefix is greater. -/
abbrev OrderTag := Fin 3

def orderLess : OrderTag := ⟨0, by decide⟩
def orderEqual : OrderTag := ⟨1, by decide⟩
def orderGreater : OrderTag := ⟨2, by decide⟩

theorem orderLess_ne_equal : orderLess ≠ orderEqual := by decide
attribute [simp] orderLess_ne_equal

theorem orderGreater_ne_equal : orderGreater ≠ orderEqual := by decide
attribute [simp] orderGreater_ne_equal

theorem orderLess_ne_greater : orderLess ≠ orderGreater := by decide
attribute [simp] orderLess_ne_greater

/-- Frozen `comparison or sign(rightBit-leftBit)` update. -/
def orderTagStep (c : OrderTag) (left right : Bool) : OrderTag :=
  if c = orderEqual then
    if left = right then orderEqual
    else if right then orderGreater else orderLess
  else c

theorem orderTagStep_less (left right : Bool) :
    orderTagStep orderLess left right = orderLess := by
  simp [orderTagStep, orderLess, orderEqual]
attribute [simp] orderTagStep_less

theorem orderTagStep_greater (left right : Bool) :
    orderTagStep orderGreater left right = orderGreater := by
  simp [orderTagStep, orderGreater, orderEqual]
attribute [simp] orderTagStep_greater

theorem orderTagStep_equal_same (a : Bool) :
    orderTagStep orderEqual a a = orderEqual := by
  simp [orderTagStep, orderEqual]
attribute [simp] orderTagStep_equal_same

theorem orderTagStep_equal_right (left : Bool) :
    orderTagStep orderEqual left true =
      if left then orderEqual else orderGreater := by
  cases left <;> simp [orderTagStep, orderEqual, orderGreater]
attribute [simp] orderTagStep_equal_right

theorem orderTagStep_equal_left (right : Bool) :
    orderTagStep orderEqual true right =
      if right then orderEqual else orderLess := by
  cases right <;> simp [orderTagStep, orderEqual, orderLess]
attribute [simp] orderTagStep_equal_left

/-- Recursive spelling of the finite comparison scan. -/
def orderTagRead : OrderTag → PairWord → OrderTag
  | c, [] => c
  | c, p :: w => orderTagRead (orderTagStep c p.1 p.2) w

theorem orderTagRead_nil (c : OrderTag) :
    orderTagRead c [] = c := rfl
attribute [simp] orderTagRead_nil

theorem orderTagRead_append (c : OrderTag) (u v : PairWord) :
    orderTagRead c (u ++ v) = orderTagRead (orderTagRead c u) v := by
  induction u generalizing c with
  | nil => rfl
  | cons p u ih =>
    simp only [List.cons_append, orderTagRead]
    exact ih (orderTagStep c p.1 p.2)

/-- The recursive scan is exactly the ordinary list `foldl` scan. -/
theorem orderTagRead_eq_foldl (c : OrderTag) (w : PairWord) :
    orderTagRead c w =
      w.foldl (fun d p => orderTagStep d p.1 p.2) c := by
  induction w generalizing c with
  | nil => rfl
  | cons p w ih =>
    change orderTagRead (orderTagStep c p.1 p.2) w =
      w.foldl (fun d p => orderTagStep d p.1 p.2)
        (orderTagStep c p.1 p.2)
    exact ih _

theorem orderTagRead_sticky_less (w : PairWord) :
    orderTagRead orderLess w = orderLess := by
  induction w with
  | nil => rfl
  | cons p w ih => simp [orderTagRead, ih]

theorem orderTagRead_sticky_greater (w : PairWord) :
    orderTagRead orderGreater w = orderGreater := by
  induction w with
  | nil => rfl
  | cons p w ih => simp [orderTagRead, ih]

/-! The three actual-prefix comparison facts.  They are proved directly from
the frozen bit update and `List.Lex`; in particular they do not use an order
on `Blocks`. -/

theorem orderTagRead_less_iff_boolLex (w : PairWord) :
    orderTagRead orderEqual w = orderLess ↔
      boolLexLT (w.map Prod.snd) (w.map Prod.fst) := by
  induction w with
  | nil => simp [orderTagRead, orderLess, orderEqual, boolLexLT]
  | cons p w ih =>
    rcases p with ⟨left, right⟩
    cases left <;> cases right
    · change orderTagRead orderEqual w = orderLess ↔
        boolLexLT (false :: w.map Prod.snd) (false :: w.map Prod.fst)
      simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using ih
    · change orderTagRead orderGreater w = orderLess ↔
        boolLexLT (true :: w.map Prod.snd) (false :: w.map Prod.fst)
      rw [orderTagRead_sticky_greater]
      simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff,
        orderGreater, orderLess]
    · change orderTagRead orderLess w = orderLess ↔
        boolLexLT (false :: w.map Prod.snd) (true :: w.map Prod.fst)
      rw [orderTagRead_sticky_less]
      simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff]
    · change orderTagRead orderEqual w = orderLess ↔
        boolLexLT (true :: w.map Prod.snd) (true :: w.map Prod.fst)
      simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using ih

theorem orderTagRead_greater_iff_boolLex (w : PairWord) :
    orderTagRead orderEqual w = orderGreater ↔
      boolLexLT (w.map Prod.fst) (w.map Prod.snd) := by
  induction w with
  | nil => simp [orderTagRead, orderGreater, orderEqual, boolLexLT]
  | cons p w ih =>
    rcases p with ⟨left, right⟩
    cases left <;> cases right
    · change orderTagRead orderEqual w = orderGreater ↔
        boolLexLT (false :: w.map Prod.fst) (false :: w.map Prod.snd)
      simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using ih
    · change orderTagRead orderGreater w = orderGreater ↔
        boolLexLT (false :: w.map Prod.fst) (true :: w.map Prod.snd)
      rw [orderTagRead_sticky_greater]
      simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff]
    · change orderTagRead orderLess w = orderGreater ↔
        boolLexLT (true :: w.map Prod.fst) (false :: w.map Prod.snd)
      rw [orderTagRead_sticky_less]
      simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff]
    · change orderTagRead orderEqual w = orderGreater ↔
        boolLexLT (true :: w.map Prod.fst) (true :: w.map Prod.snd)
      simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using ih

theorem orderTagRead_equal_iff_tapes_equal (w : PairWord) :
    orderTagRead orderEqual w = orderEqual ↔
      w.map Prod.fst = w.map Prod.snd := by
  induction w with
  | nil => simp [orderTagRead, orderEqual]
  | cons p w ih =>
    rcases p with ⟨left, right⟩
    cases left <;> cases right
    · change orderTagRead orderEqual w = orderEqual ↔
        false :: w.map Prod.fst = false :: w.map Prod.snd
      simpa using ih
    · change orderTagRead orderGreater w = orderEqual ↔
        false :: w.map Prod.fst = true :: w.map Prod.snd
      rw [orderTagRead_sticky_greater]
      simp [orderGreater, orderEqual]
    · change orderTagRead orderLess w = orderEqual ↔
        true :: w.map Prod.fst = false :: w.map Prod.snd
      rw [orderTagRead_sticky_less]
      simp [orderLess, orderEqual]
    · change orderTagRead orderEqual w = orderEqual ↔
        true :: w.map Prod.fst = true :: w.map Prod.snd
      simpa using ih

/-! The actual `actualOriginalLT` bridge.  The order in this theorem is
deliberately explicit: the frozen sign compares the right tape to the left
tape, while `actualOriginalLT` is the `(length, complement)` order. -/

def actualLeftRightLT (w : PairWord) : Prop :=
  actualOriginalLT (w.map Prod.fst) (w.map Prod.snd)

theorem orderTagRead_less_iff_actualLeftRightLT (w : PairWord) :
    orderTagRead orderEqual w = orderLess ↔ actualLeftRightLT w := by
  unfold actualLeftRightLT
  rw [orderTagRead_less_iff_boolLex]
  exact (actualOriginalLT_of_length_eq_iff
    (a := w.map Prod.fst) (b := w.map Prod.snd) (by simp)).symm

theorem orderTagRead_greater_iff_actualRightLeftLT (w : PairWord) :
    orderTagRead orderEqual w = orderGreater ↔
      actualOriginalLT (w.map Prod.snd) (w.map Prod.fst) := by
  rw [orderTagRead_greater_iff_boolLex]
  exact (actualOriginalLT_of_length_eq_iff
    (a := w.map Prod.snd) (b := w.map Prod.fst) (by simp)).symm

/-! Exact bridge to the frozen integer sign.  Positive means the right tape is
lexicographically greater than the left tape; this is the source's
`sign(rightBit-leftBit)` convention. -/

theorem orderTagRead_greater_iff_rightVsRootLexSign (w : PairWord) :
    rightVsRootLexSign (w.map Prod.snd) (w.map Prod.fst) = (1 : Int) ↔
      orderTagRead orderEqual w = orderGreater := by
  rw [rightVsRootLexSign_eq_one_iff]
  exact (orderTagRead_greater_iff_boolLex w).symm

theorem orderTagRead_less_iff_rightVsRootLexSign (w : PairWord) :
    rightVsRootLexSign (w.map Prod.snd) (w.map Prod.fst) = (-1 : Int) ↔
      orderTagRead orderEqual w = orderLess := by
  unfold rightVsRootLexSign
  simp only [← orderTagRead_greater_iff_boolLex w,
    ← orderTagRead_less_iff_boolLex w]
  generalize hc : orderTagRead orderEqual w = c
  fin_cases c <;> decide +kernel

theorem orderTagRead_equal_iff_rightVsRootLexSign (w : PairWord) :
    rightVsRootLexSign (w.map Prod.snd) (w.map Prod.fst) = (0 : Int) ↔
      orderTagRead orderEqual w = orderEqual := by
  unfold rightVsRootLexSign
  simp only [← orderTagRead_greater_iff_boolLex w,
    ← orderTagRead_less_iff_boolLex w]
  generalize hc : orderTagRead orderEqual w = c
  fin_cases c <;> decide +kernel

open RauzyN4.R148ActualSecondMacroStoppingCompletion

/-- Reading equal next bits preserves every comparison tag, including EQ. -/
theorem orderTagStep_diagonal (c : OrderTag) (a : Bool) :
    orderTagStep c a a = c := by
  by_cases hc : c = orderEqual
  · simpa only [hc] using (orderTagStep_equal_same a)
  · simp [orderTagStep, hc]

/-- A same-tape suffix preserves the actual first-difference comparison. -/
theorem orderTagRead_diagonal (c : OrderTag) (bits : List Bool) :
    orderTagRead c (bits.map (fun a => (a, a))) = c := by
  induction bits generalizing c with
  | nil => rfl
  | cons a bits ih =>
    change orderTagRead (orderTagStep c a a)
      (bits.map (fun b => (b, b))) = c
    rw [orderTagStep_diagonal]
    exact ih c

/-- The accepted complete return word has equal left/right tapes 1^count 0. -/
theorem ordered_returnTail_leftBits (count : Nat) :
    (returnTail count).map Prod.fst = rightReturnTail count := by
  simp [returnTail, rightReturnTail]

theorem orderTagRead_returnTail (c : OrderTag) (count : Nat) :
    orderTagRead c (returnTail count) = c := by
  have hdiag : returnTail count =
      (rightReturnTail count).map (fun a => (a, a)) := by
    simp [returnTail, rightReturnTail]
  rw [hdiag]
  exact orderTagRead_diagonal c (rightReturnTail count)

/-- Explicit diagonal append identity used in the equal-length return case. -/
theorem orderTagRead_append_returnTail (c : OrderTag)
    (w : PairWord) (count : Nat) :
    orderTagRead c (w ++ returnTail count) = orderTagRead c w := by
  rw [orderTagRead_append, orderTagRead_returnTail]

/-- Full actual order for arbitrary paired prefixes and genuine first-return
tails.  Equal prefixes are included: equal counts append identical tails,
which preserve EQ and therefore never create a strict predecessor. -/
theorem ordered_actual_first_return_order_iff
    (w : PairWord) (rightCount leftCount : Nat) :
    actualOriginalLT
        (w.map Prod.snd ++ rightReturnTail rightCount)
        (w.map Prod.fst ++ rightReturnTail leftCount) ↔
      rightCount < leftCount ∨
        (rightCount = leftCount ∧
          orderTagRead orderEqual w = orderGreater) := by
  by_cases hshort : rightCount < leftCount
  · have horder : actualOriginalLT
        (w.map Prod.snd ++ rightReturnTail rightCount)
        (w.map Prod.fst ++ rightReturnTail leftCount) := by
      apply Or.inl
      simp only [List.length_append, List.length_map, rightReturnTail_length]
      omega
    constructor
    · intro _
      exact Or.inl hshort
    · intro _
      exact horder
  · by_cases hequal : rightCount = leftCount
    · subst rightCount
      have hsame :
          actualOriginalLT
              (w.map Prod.snd ++ rightReturnTail leftCount)
              (w.map Prod.fst ++ rightReturnTail leftCount) ↔
            orderTagRead orderEqual w = orderGreater := by
        simpa only [List.map_append, ordered_returnTail_leftBits,
          returnTail_rightBits, orderTagRead_append_returnTail] using
          (orderTagRead_greater_iff_actualRightLeftLT
            (w ++ returnTail leftCount)).symm
      constructor
      · intro h
        exact Or.inr ⟨rfl, hsame.mp h⟩
      · rintro (h | ⟨_, h⟩)
        · omega
        · exact hsame.mpr h
    · have hnot : ¬ actualOriginalLT
          (w.map Prod.snd ++ rightReturnTail rightCount)
          (w.map Prod.fst ++ rightReturnTail leftCount) := by
        intro h
        rcases h with hlen | ⟨hlen, _⟩
        · simp only [List.length_append, List.length_map,
            rightReturnTail_length] at hlen
          omega
        · simp only [List.length_append, List.length_map,
            rightReturnTail_length] at hlen
          omega
      constructor
      · intro h
        exact (hnot h).elim
      · rintro (h | ⟨h, _⟩)
        · exact (hshort h).elim
        · exact (hequal h).elim

/-- The same complete-word theorem, consuming the accepted literal frozen
`earlier` definition and the actual prefix sign, with no caller sign premise. -/
theorem ordered_actual_first_return_order_iff_earlier
    (w : PairWord) (rightCount leftCount : Nat) :
    actualOriginalLT
        (w.map Prod.snd ++ rightReturnTail rightCount)
        (w.map Prod.fst ++ rightReturnTail leftCount) ↔
      RauzyN4.R148EPActualPredicateBridge.earlier (leftCount + 1)
        (rightReturnTail rightCount)
        (rightVsRootLexSign (w.map Prod.snd) (w.map Prod.fst)) := by
  rw [ordered_actual_first_return_order_iff]
  unfold RauzyN4.R148EPActualPredicateBridge.earlier
  rw [rightReturnTail_length, rightVsRootLexSign_eq_one_iff,
    ← orderTagRead_greater_iff_boolLex w]
  constructor
  · rintro (h | ⟨h, hc⟩)
    · left
      omega
    · right
      exact ⟨by omega, hc⟩
  · rintro (h | ⟨h, hc⟩)
    · left
      omega
    · right
      exact ⟨by omega, hc⟩

/-- The whole-word adapter keeps both actual cell-word identities explicit.
Neither complete word is silently replaced by the paired prefix witness. -/
theorem ordered_actual_pair_first_return_order_iff
    (w rightWord leftWord : PairWord) (rightCount leftCount : Nat)
    (hright : pairRightAddress rightWord =
      w.map Prod.snd ++ rightReturnTail rightCount)
    (hleft : pairRightAddress leftWord =
      w.map Prod.fst ++ rightReturnTail leftCount) :
    actualPairWordLT rightWord leftWord ↔
      rightCount < leftCount ∨
        (rightCount = leftCount ∧
          orderTagRead orderEqual w = orderGreater) := by
  unfold actualPairWordLT
  rw [hright, hleft]
  exact ordered_actual_first_return_order_iff w rightCount leftCount

/-- Direct actual PairWord comparison against the accepted `earlier` test. -/
theorem ordered_actual_pair_first_return_order_iff_earlier
    (w rightWord leftWord : PairWord) (rightCount leftCount : Nat)
    (hright : pairRightAddress rightWord =
      w.map Prod.snd ++ rightReturnTail rightCount)
    (hleft : pairRightAddress leftWord =
      w.map Prod.fst ++ rightReturnTail leftCount) :
    actualPairWordLT rightWord leftWord ↔
      RauzyN4.R148EPActualPredicateBridge.earlier (leftCount + 1)
        (rightReturnTail rightCount)
        (rightVsRootLexSign (w.map Prod.snd) (w.map Prod.fst)) := by
  unfold actualPairWordLT
  rw [hright, hleft]
  exact ordered_actual_first_return_order_iff_earlier w rightCount leftCount

/-! Ordered nodes retain the exact old context fields and add only one finite
comparison decoration. -/

structure OrderedContextNode where
  state : Fin 128
  boundary : BoundaryBelief
  comparison : OrderTag
deriving DecidableEq

def orderedInitialNode : OrderedContextNode :=
  ⟨zeroStateId, R148BoundaryObserver.rootSubset, orderEqual⟩

def orderedRelationStep (S : Set OrderedContextNode) (a : Bool) :
    Set OrderedContextNode :=
  {t | ∃ s ∈ S, ∃ b : Bool,
    Edge s.state t.state (a,b) ∧
      R148BoundaryObserver.leftPost s.boundary b = t.boundary ∧
      orderTagStep s.comparison a b = t.comparison}

def orderedHistoryRelation (S : Set OrderedContextNode) (a : List Bool) :
    Set OrderedContextNode :=
  {t | ∃ s ∈ S, ∃ w : PairWord,
    w.map Prod.fst = a ∧ Trace s.state w t.state ∧
      boundaryRead s.boundary (w.map Prod.snd) = t.boundary ∧
      orderTagRead s.comparison w = t.comparison}

theorem orderedHistoryRelation_nil (S : Set OrderedContextNode) :
    orderedHistoryRelation S [] = S := by
  ext t
  constructor
  · rintro ⟨s, hs, w, hw, ht, hB, hc⟩
    have hw0 : w = [] := List.map_eq_nil_iff.mp hw
    subst w
    have hstate : s.state = t.state := (trace_nil_iff _ _).mp ht
    have hboundary : s.boundary = t.boundary := by
      simpa [boundaryRead] using hB
    have hcomparison : s.comparison = t.comparison := by
      simpa [orderTagRead] using hc
    cases s with
    | mk ss sb sc =>
      cases t with
      | mk ts tb tc =>
        simp_all
  · intro ht
    exact ⟨t, ht, [], rfl, Trace.nil _, rfl, rfl⟩

theorem orderedHistoryRelation_cons (S : Set OrderedContextNode)
    (a : Bool) (w : List Bool) :
    orderedHistoryRelation S (a :: w) =
      orderedHistoryRelation (orderedRelationStep S a) w := by
  ext t
  constructor
  · rintro ⟨s, hs, p, hp, ht, hB, hc⟩
    cases p with
    | nil => simp at hp
    | cons b p =>
      simp only [List.map_cons, List.cons.injEq] at hp
      obtain ⟨hhead, htail⟩ := hp
      obtain ⟨k, hstep, hrest⟩ := trace_cons_iff.mp ht
      let s' : OrderedContextNode :=
        ⟨k, R148BoundaryObserver.leftPost s.boundary b.2,
          orderTagStep s.comparison a b.2⟩
      refine ⟨s', ?_, p, htail, hrest, ?_, ?_⟩
      · refine ⟨s, hs, b.2, ?_, rfl, rfl⟩
        simpa only [← hhead] using hstep
      · change boundaryRead
          (R148BoundaryObserver.leftPost s.boundary b.2)
          (p.map Prod.snd) = t.boundary
        change boundaryRead s.boundary
          ((b :: p).map Prod.snd) = t.boundary at hB
        simpa only [boundaryRead, List.map_cons, List.foldl_cons] using hB
      · change orderTagRead
          (orderTagStep s.comparison a b.2) p = t.comparison
        simpa only [← hhead, orderTagRead] using hc
  · rintro ⟨s', hs', p, hp, ht, hB, hc⟩
    obtain ⟨s, hs, b, hstep, hBstep, hcstep⟩ := hs'
    refine ⟨s, hs, (a,b) :: p, ?_, Trace.cons hstep ht, ?_, ?_⟩
    · simpa only [List.map_cons, hp]
    · change boundaryRead
        (R148BoundaryObserver.leftPost s.boundary b) (p.map Prod.snd) = t.boundary
      rw [hBstep]
      exact hB
    · change orderTagRead (orderTagStep s.comparison a b) p = t.comparison
      rw [hcstep]
      exact hc

theorem orderedHistoryRelation_eq_foldl (S : Set OrderedContextNode)
    (a : List Bool) :
    orderedHistoryRelation S a = a.foldl orderedRelationStep S := by
  induction a generalizing S with
  | nil => exact orderedHistoryRelation_nil S
  | cons b a ih =>
    rw [orderedHistoryRelation_cons, ih]
    rfl

def orderedActualContext (a : List Bool) : Set OrderedContextNode :=
  orderedHistoryRelation {orderedInitialNode} a

theorem mem_orderedActualContext_iff (a : List Bool)
    (t : OrderedContextNode) :
    t ∈ orderedActualContext a ↔
      ∃ w : PairWord,
        w.map Prod.fst = a ∧ Trace zeroStateId w t.state ∧
          R148BoundaryObserver.leftRun (w.map Prod.snd) = t.boundary ∧
          orderTagRead orderEqual w = t.comparison := by
  constructor
  · rintro ⟨s, hs, w, hw, ht, hB, hc⟩
    have hs0 : s = orderedInitialNode := hs
    subst s
    exact ⟨w, hw, ht, hB, hc⟩
  · rintro ⟨w, hw, ht, hB, hc⟩
    exact ⟨orderedInitialNode, rfl, w, hw, ht, hB, hc⟩

theorem ordered_forget_mem_actualContext {a : List Bool}
    {t : OrderedContextNode} (h : t ∈ orderedActualContext a) :
    (t.state, t.boundary) ∈ actualContext a := by
  obtain ⟨w, hw, ht, hB, hc⟩ :=
    (mem_orderedActualContext_iff a t).mp h
  apply (mem_actualContext_iff a t.state t.boundary).mpr
  exact ⟨w, hw, ht, hB⟩

/-- Every actual all-history witness has exactly one decoration supplied by
that witness.  This is the point preventing a representative prefix from
silently replacing a real right history. -/
theorem ordered_decoration_exists_of_mem_actualContext
    {a : List Bool} {q : Fin 128} {B : BoundaryBelief}
    (h : (q, B) ∈ actualContext a) :
    ∃ c : OrderTag,
      (⟨q, B, c⟩ : OrderedContextNode) ∈ orderedActualContext a := by
  obtain ⟨w, hw, ht, hB⟩ := (mem_actualContext_iff a q B).mp h
  refine ⟨orderTagRead orderEqual w, ?_⟩
  exact (mem_orderedActualContext_iff a ⟨q, B, orderTagRead orderEqual w⟩).mpr
    ⟨w, hw, ht, hB, rfl⟩

/-! Generic finite row consumer.  The later literal ordered Data/Step module
must instantiate `row`, `next`, `hzero`, and `hstep` with the actual 3270
rows and 6540 checked transitions. -/

theorem ordered_row_read_history
    {I : Type} (row : I → Set OrderedContextNode)
    (next : I → Bool → I)
    (hstep : ∀ i b,
      row (next i b) = orderedRelationStep (row i) b)
    (i : I) (a : List Bool) :
    row (a.foldl next i) = orderedHistoryRelation (row i) a := by
  induction a generalizing i with
  | nil => exact (orderedHistoryRelation_nil (row i)).symm
  | cons b a ih =>
    rw [List.foldl_cons, ih, hstep, ← orderedHistoryRelation_cons]

theorem finite_ordered_rows_bind_all_histories
    {I : Type} (row : I → Set OrderedContextNode)
    (next : I → Bool → I) (initial : I)
    (hzero : row initial = {orderedInitialNode})
    (hstep : ∀ i b,
      row (next i b) = orderedRelationStep (row i) b)
    (a : List Bool) :
    row (a.foldl next initial) = orderedActualContext a := by
  rw [ordered_row_read_history row next hstep, hzero]
  rfl

end RauzyN4.R148OrderedHistorySemantics
