import Mathlib.Data.List.Lex
import Mathlib.Tactic

/-!
  The actual original predecessor order used by the frozen H4 producer.

  The producer compares words by

      key(word) = (word.length, complement(word))

  and uses ordinary left-to-right lexicographic order on the second field
  when lengths agree.  `rightVsRootLexSign` is the ordinary comparison of
  the right prefix against the root prefix (`+1` means right > root).

  This file keeps the order on actual Bool addresses.  It does not use the
  order of a `Blocks` list, a representative word, a cardinality argument,
  or an unconstrained sign hypothesis.  The bridge theorem below has the
  exact extra premise needed by the source formula: equal-length prefixes
  must be distinct.  The unrestricted equal-prefix theorem retains the
  genuine tail comparison instead of silently discarding it.
-/

namespace RauzyN4.R148ActualOriginalPredecessorOrder

set_option autoImplicit false

/-- The ordinary strict order on one binary digit, written without relying on
an ambient Bool order instance. -/
def boolBitLT (a b : Bool) : Prop := a = false ∧ b = true

instance : DecidableRel boolBitLT := fun a b =>
  inferInstanceAs (Decidable (a = false ∧ b = true))

/-- Ordinary left-to-right lexicographic order on Bool addresses. -/
def boolLexLT (a b : List Bool) : Prop := List.Lex boolBitLT a b

instance : DecidableRel boolLexLT := fun a b =>
  inferInstanceAs (Decidable (List.Lex boolBitLT a b))

/-- Bitwise complement used by the frozen `(len, complement)` key. -/
def complementBit : Bool → Bool
  | false => true
  | true => false

/-- Bitwise complement of a finite Bool address. -/
def complementAddress : List Bool → List Bool
  | [] => []
  | a :: w => complementBit a :: complementAddress w

/-- The frozen producer's literal order key. -/
def actualOriginalKey (a : List Bool) : Nat × List Bool :=
  (a.length, complementAddress a)

/-- Actual original order: length first, then the complemented address. -/
def actualOriginalLT (a b : List Bool) : Prop :=
  a.length < b.length ∨
    (a.length = b.length ∧
      boolLexLT (complementAddress a) (complementAddress b))

instance : DecidableRel actualOriginalLT := fun a b =>
  inferInstanceAs (Decidable (a.length < b.length ∨
    (a.length = b.length ∧ boolLexLT (complementAddress a) (complementAddress b))))

/-- The source's `rightVsRootLexSign`, computed from actual Bool addresses. -/
def rightVsRootLexSign (right root : List Bool) : Int :=
  if boolLexLT root right then 1
  else if boolLexLT right root then -1
  else 0

/-- A descriptive alias for consumers that want the actual-word spelling. -/
abbrev actualRightVsRootLexSign := rightVsRootLexSign

@[simp] theorem complementAddress_nil : complementAddress [] = [] := rfl

@[simp] theorem complementAddress_cons (a : Bool) (w : List Bool) :
    complementAddress (a :: w) = complementBit a :: complementAddress w := rfl

@[simp] theorem complementAddress_append (a b : List Bool) :
    complementAddress (a ++ b) = complementAddress a ++ complementAddress b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Complement reverses ordinary Bool lex order at equal lengths. -/
theorem complementLex_iff_of_length_eq {a b : List Bool}
    (h : a.length = b.length) :
    boolLexLT (complementAddress a) (complementAddress b) ↔
      boolLexLT b a := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => simp [boolLexLT]
      | cons y ys => simp at h
  | cons x xs ih =>
      cases b with
      | nil => simp at h
      | cons y ys =>
          have htail : xs.length = ys.length := Nat.succ.inj h
          cases x <;> cases y
          · simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff,
              complementAddress, complementBit] using (ih htail)
          · simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff,
              complementAddress, complementBit]
          · simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff,
              complementAddress, complementBit]
          · simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff,
              complementAddress, complementBit] using (ih htail)

/-- Equal common prefixes cancel from ordinary Bool lex order. -/
theorem boolLexLT_prefix_cancel (p a b : List Bool) :
    boolLexLT (p ++ a) (p ++ b) ↔ boolLexLT a b := by
  induction p with
  | nil => simp
  | cons x xs ih =>
      cases x <;> simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using ih

/-- If two prefixes have the same length and are distinct, appending arbitrary
suffixes cannot change their ordinary lex comparison. -/
theorem boolLexLT_append_of_length_eq_of_ne
    {a b u v : List Bool}
    (hlen : a.length = b.length) (hne : a ≠ b) :
    boolLexLT (a ++ u) (b ++ v) ↔ boolLexLT a b := by
  induction a generalizing b u v with
  | nil =>
      cases b with
      | nil => exact (hne rfl).elim
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          have htail : xs.length = ys.length := Nat.succ.inj hlen
          cases x <;> cases y
          · have hneTail : xs ≠ ys := by
              intro h
              apply hne
              simp [h]
            simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using
              (ih (b := ys) (u := u) (v := v) htail hneTail)
          · simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff]
          · simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff]
          · have hneTail : xs ≠ ys := by
              intro h
              apply hne
              simp [h]
            simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using
              (ih (b := ys) (u := u) (v := v) htail hneTail)

@[simp] theorem rightVsRootLexSign_eq_one_iff
    (right root : List Bool) :
    rightVsRootLexSign right root = (1 : Int) ↔ boolLexLT root right := by
  by_cases hrootRight : boolLexLT root right <;>
    by_cases hrightRoot : boolLexLT right root <;>
    simp [rightVsRootLexSign, hrootRight, hrightRoot]

@[simp] theorem actualOriginalLT_of_length_eq_iff
    {a b : List Bool} (hlen : a.length = b.length) :
    actualOriginalLT a b ↔ boolLexLT b a := by
  simp [actualOriginalLT, hlen, complementLex_iff_of_length_eq hlen]

/-- The exact frozen bridge when the right and root prefixes are actual,
equal-length, distinct Bool addresses.  The right side is precisely
`earlier(leftReturnLength, tail, rightVsRootLexSign)`. -/
theorem actualOriginalLT_append_iff_of_prefix_ne
    {root right tail left : List Bool}
    (hlen : root.length = right.length)
    (hne : root ≠ right) :
    actualOriginalLT (right ++ tail) (root ++ left) ↔
      tail.length < left.length ∨
        (tail.length = left.length ∧
          rightVsRootLexSign right root = (1 : Int)) := by
  constructor
  · intro h
    rcases h with hlt | ⟨heq, hlex⟩
    · left
      simp only [List.length_append] at hlt ⊢
      omega
    · have htail : tail.length = left.length := by
        simp only [List.length_append] at heq
        omega
      right
      refine ⟨htail, ?_⟩
      apply (rightVsRootLexSign_eq_one_iff right root).2
      have hfull : boolLexLT (root ++ left) (right ++ tail) := by
        have hfullLength : (right ++ tail).length = (root ++ left).length := by
          simp only [List.length_append]
          omega
        exact (complementLex_iff_of_length_eq hfullLength).mp hlex
      exact (boolLexLT_append_of_length_eq_of_ne
        (a := root) (b := right) (u := left) (v := tail)
        hlen hne).mp hfull
  · intro h
    rcases h with hlt | ⟨htail, hsign⟩
    · left
      simp only [List.length_append] at hlt ⊢
      omega
    · right
      refine ⟨?_, ?_⟩
      · simp only [List.length_append]
        omega
      · have hprefix : boolLexLT root right :=
          (rightVsRootLexSign_eq_one_iff right root).mp hsign
        have hfull : boolLexLT (root ++ left) (right ++ tail) :=
          (boolLexLT_append_of_length_eq_of_ne
            (a := root) (b := right) (u := left) (v := tail)
            hlen hne).mpr hprefix
        have hfullLength : (right ++ tail).length = (root ++ left).length := by
          simp only [List.length_append]
          omega
        exact (complementLex_iff_of_length_eq hfullLength).mpr hfull

/-- The unrestricted bridge.  When prefixes coincide, the actual tail order
is retained; this is the mathematically necessary branch omitted by the
source's `sign = 1` test only because its concrete endpoint rows avoid that
case at equal return lengths. -/
theorem actualOriginalLT_append_iff
    {root right tail left : List Bool}
    (hlen : root.length = right.length) :
    actualOriginalLT (right ++ tail) (root ++ left) ↔
      tail.length < left.length ∨
        (tail.length = left.length ∧
          ((root ≠ right ∧ rightVsRootLexSign right root = (1 : Int)) ∨
            (root = right ∧ actualOriginalLT tail left))) := by
  by_cases hne : root ≠ right
  · simpa [hne] using
      (actualOriginalLT_append_iff_of_prefix_ne
        (root := root) (right := right) (tail := tail) (left := left)
        hlen hne)
  · have heq : root = right := not_ne_iff.mp hne
    subst right
    constructor
    · intro h
      rcases h with hlt | ⟨heqLen, hlex⟩
      · left
        simp only [List.length_append] at hlt ⊢
        omega
      · have htail : tail.length = left.length := by
          simp only [List.length_append] at heqLen
          omega
        right
        refine ⟨htail, Or.inr ⟨rfl, ?_⟩⟩
        rw [complementAddress_append, complementAddress_append,
          boolLexLT_prefix_cancel] at hlex
        exact Or.inr ⟨htail, hlex⟩
    · intro h
      rcases h with hlt | ⟨htail, hbranch⟩
      · left
        simp only [List.length_append] at hlt ⊢
        omega
      · rcases hbranch with ⟨hne', _⟩ | ⟨_, htailOrder⟩
        · exact (hne' rfl).elim
        · right
          refine ⟨?_, ?_⟩
          · simp only [List.length_append]
            omega
          · rw [complementAddress_append, complementAddress_append,
              boolLexLT_prefix_cancel]
            rcases htailOrder with hlt | ⟨_, hlex⟩
            · omega
            · exact hlex

/-- Right-bit addresses of pair words.  This is the direct adapter for the
`PairWord` values produced by `OriginalStopping.word`; no block-list order is
used. -/
def pairRightAddress (w : List (Bool × Bool)) : List Bool := w.map Prod.snd

@[simp] theorem pairRightAddress_append
    (u v : List (Bool × Bool)) :
    pairRightAddress (u ++ v) = pairRightAddress u ++ pairRightAddress v := by
  simp [pairRightAddress]

/-- Actual original order on pair words, by their right Bool tape. -/
def actualPairWordLT (u v : List (Bool × Bool)) : Prop :=
  actualOriginalLT (pairRightAddress u) (pairRightAddress v)

/-- The concrete cut-1 bit addresses recorded by the frozen artifact.  The
first is the selected new0 word and the second the selected new1 word. -/
def cut1New0Bits : List Bool :=
  [false,true,false,true,true,false,false,false,true,false,true,true,false,false,false]

def cut1New1Bits : List Bool :=
  [false,true,false,true,true,false,false,true,true,false,true,false,true,false,false]

theorem cut1_new0_length : cut1New0Bits.length = 15 := by decide

theorem cut1_new1_length : cut1New1Bits.length = 15 := by decide

/-- The frozen cut-1 new-word order is an actual key comparison.  The
    source's `new_descriptors` order is `(new1,new0)`; the selected
    `cellRows` order is `(new0,new1)`. -/
theorem cut1_new1_actualOriginalLT_new0 :
    actualOriginalLT cut1New1Bits cut1New0Bits := by decide

end RauzyN4.R148ActualOriginalPredecessorOrder
