import RauzyN4.R148ActualSecondMacroWholePredecessorContacts
import RauzyN4.ColouredPairKernelData
import Mathlib.Tactic

/-!
Canonical finite-state replacement for the second-macro neighbour recurrence.

The previous pruned source still carried a raw `Z4 = Fin 4 → ℤ` through every
recursive branch.  This file stores the carry as one of the 37 proved
`Coloured.Kernel.carryVector` indices.  The two literal 37-by-4 tables below
are computational data only; `canonical_live_spec` and `canonical_next_spec`
check every one of their 148 entries against the unchanged `carryNext`.

The contact theorem is still the original whole-cell theorem.  The finite
state machine is only a kernel-efficient implementation of its necessary
carry test.  There is no native computation, scan premise, or extra domain
assumption in this file.
-/

open Set

namespace RauzyN4.R148ActualSecondMacroNeighbourCanonical

open OriginalStopping
open R148ActualSecondMacroWholePredecessorContacts
open R148ContextFiniteStarMerging
open R148ActualRecursivePortDecomposition
open RauzyN4.Coloured.Kernel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000000
set_option maxRecDepth 100000

/-! ### A checked 37-state binary carry transition table -/

def bitPairIndex (a b : Bool) : Fin 4 :=
  if a then if b then 3 else 2 else if b then 1 else 0

def canonicalLiveData : Fin 37 → Fin 4 → Bool :=
  ![
    ![false, false, true, false],
    ![true, false, true, true],
    ![false, false, true, false],
    ![true, false, true, true],
    ![false, false, true, false],
    ![false, false, true, false],
    ![false, false, true, false],
    ![false, false, true, false],
    ![false, false, true, false],
    ![false, false, true, false],
    ![true, true, false, true],
    ![true, true, false, true],
    ![true, true, false, true],
    ![true, true, false, true],
    ![true, false, false, true],
    ![true, true, false, true],
    ![true, true, true, true],
    ![true, true, false, true],
    ![true, true, true, true],
    ![true, false, true, true],
    ![true, true, true, true],
    ![true, false, true, true],
    ![true, false, false, true],
    ![true, false, true, true],
    ![true, false, true, true],
    ![true, false, true, true],
    ![true, false, true, true],
    ![false, true, false, false],
    ![false, true, false, false],
    ![false, true, false, false],
    ![false, true, false, false],
    ![false, true, false, false],
    ![false, true, false, false],
    ![true, true, false, true],
    ![false, true, false, false],
    ![true, true, false, true],
    ![false, true, false, false]
  ]

def canonicalNextData : Fin 37 → Fin 4 → Fin 37 :=
  ![
    ![0, 0, 9, 0],
    ![17, 0, 18, 17],
    ![0, 0, 20, 0],
    ![22, 0, 23, 22],
    ![0, 0, 25, 0],
    ![0, 0, 28, 0],
    ![0, 0, 30, 0],
    ![0, 0, 32, 0],
    ![0, 0, 34, 0],
    ![0, 0, 36, 0],
    ![2, 1, 0, 2],
    ![4, 3, 0, 4],
    ![6, 5, 0, 6],
    ![8, 7, 0, 8],
    ![9, 0, 0, 9],
    ![11, 10, 0, 11],
    ![13, 12, 14, 13],
    ![16, 15, 0, 16],
    ![18, 17, 19, 18],
    ![20, 0, 21, 20],
    ![23, 22, 24, 23],
    ![25, 0, 26, 25],
    ![27, 0, 0, 27],
    ![28, 0, 29, 28],
    ![30, 0, 31, 30],
    ![32, 0, 33, 32],
    ![34, 0, 35, 34],
    ![0, 0, 0, 0],
    ![0, 2, 0, 0],
    ![0, 4, 0, 0],
    ![0, 6, 0, 0],
    ![0, 8, 0, 0],
    ![0, 11, 0, 0],
    ![14, 13, 0, 14],
    ![0, 16, 0, 0],
    ![19, 18, 0, 19],
    ![0, 27, 0, 0]
  ]

def canonicalLive (k : Fin 37) (a b : Bool) : Bool :=
  canonicalLiveData k (bitPairIndex a b)

def canonicalNext (k : Fin 37) (a b : Bool) : Fin 37 :=
  canonicalNextData k (bitPairIndex a b)

theorem canonical_live_spec (k : Fin 37) (a b : Bool) :
    canonicalLive k a b = true ↔
      carryNext (carryVector k) a b ∈ binaryCarries := by
  fin_cases k <;> cases a <;> cases b <;> decide

theorem canonical_next_spec (k : Fin 37) (a b : Bool)
    (h : canonicalLive k a b = true) :
    carryVector (canonicalNext k a b) =
      carryNext (carryVector k) a b := by
  fin_cases k <;> cases a <;> cases b <;> revert h <;> decide +kernel

theorem carryVector_zero_index : carryVector (18 : Fin 37) = 0 := by
  decide

/-! ### Canonical traces and their exact relation to the actual carry trace -/

def canonicalTrace : Fin 37 → PairWord → Prop
  | _, [] => True
  | k, a :: w =>
      canonicalLive k a.1 a.2 = true ∧
        canonicalTrace (canonicalNext k a.1 a.2) w

instance canonicalTrace_decidable (k : Fin 37) (w : PairWord) :
    Decidable (canonicalTrace k w) := by
  induction w generalizing k with
  | nil => exact isTrue (by simp [canonicalTrace])
  | cons a w ih =>
      by_cases h : canonicalLive k a.1 a.2 = true
      · cases ih (canonicalNext k a.1 a.2) with
        | isFalse htail =>
            exact isFalse (by simp [canonicalTrace, h, htail])
        | isTrue htail =>
            exact isTrue (by simp [canonicalTrace, h, htail])
      · exact isFalse (by simp [canonicalTrace, h])

def canonicalWordCarry : Fin 37 → PairWord → Fin 37
  | k, [] => k
  | k, a :: w => canonicalWordCarry (canonicalNext k a.1 a.2) w

theorem canonicalTrace_append (k : Fin 37) (u v : PairWord) :
    canonicalTrace k (u ++ v) ↔
      canonicalTrace k u ∧
        canonicalTrace (canonicalWordCarry k u) v := by
  induction u generalizing k with
  | nil => simp [canonicalTrace, canonicalWordCarry]
  | cons a u ih =>
      simp [canonicalTrace, canonicalWordCarry, ih, and_assoc]

theorem canonicalWordCarry_spec
    (k : Fin 37) (w : PairWord) (h : canonicalTrace k w) :
    carryVector (canonicalWordCarry k w) =
      wordCarry (carryVector k) w := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
      have hs := canonical_next_spec k a.1 a.2 h.1
      simpa [canonicalWordCarry, wordCarry, hs] using
        ih (canonicalNext k a.1 a.2) h.2

def allPrefixCarries : Z4 → PairWord → Prop
  | q, [] => q ∈ binaryCarries
  | q, a :: w =>
      q ∈ binaryCarries ∧
        allPrefixCarries (carryNext q a.1 a.2) w

theorem allPrefix_head_mem (q : Z4) (w : PairWord)
    (h : allPrefixCarries q w) : q ∈ binaryCarries := by
  cases w with
  | nil => exact h
  | cons a w => exact h.1

instance allPrefixCarries_decidable (q : Z4) (w : PairWord) :
    Decidable (allPrefixCarries q w) := by
  induction w generalizing q with
  | nil =>
      change Decidable (q ∈ binaryCarries)
      infer_instance
  | cons a w ih =>
      by_cases hq : q ∈ binaryCarries
      · cases ih (carryNext q a.1 a.2) with
        | isFalse h => exact isFalse (by simp [allPrefixCarries, hq, h])
        | isTrue h => exact isTrue (by simp [allPrefixCarries, hq, h])
      · exact isFalse (by simp [allPrefixCarries, hq])

theorem canonicalTrace_iff_allPrefix (k : Fin 37) (w : PairWord) :
    canonicalTrace k w ↔ allPrefixCarries (carryVector k) w := by
  induction w generalizing k with
  | nil => simp [canonicalTrace, allPrefixCarries, carryVector_mem]
  | cons a w ih =>
      constructor
      · rintro ⟨hlive, htail⟩
        have hs := canonical_next_spec k a.1 a.2 hlive
        have ht := (ih (canonicalNext k a.1 a.2)).mp htail
        change carryVector k ∈ binaryCarries ∧
          allPrefixCarries (carryNext (carryVector k) a.1 a.2) w
        exact ⟨carryVector_mem k, by simpa [hs] using ht⟩
      · intro h
        change carryVector k ∈ binaryCarries ∧
          allPrefixCarries (carryNext (carryVector k) a.1 a.2) w at h
        have hnextmem :
            carryNext (carryVector k) a.1 a.2 ∈ binaryCarries :=
          allPrefix_head_mem _ _ h.2
        have hlive : canonicalLive k a.1 a.2 = true :=
          (canonical_live_spec k a.1 a.2).mpr hnextmem
        have hs := canonical_next_spec k a.1 a.2 hlive
        have htail :
            canonicalTrace (canonicalNext k a.1 a.2) w :=
          (ih (canonicalNext k a.1 a.2)).mpr (by simpa [hs] using h.2)
        exact ⟨hlive, htail⟩

/-! ### Block decomposition on the canonical state -/

def wordBits (b : OriginalStopping.Blocks) : List Bool :=
  (word b).map Prod.snd

def blockPair (left : List Bool) (i : Coloured.Colour) : PairWord :=
  (left.take (i.val + 1)).zip ((returnWord i.val).map Prod.snd)

def compareBits (left : List Bool) (b : OriginalStopping.Blocks) : PairWord :=
  left.zip (wordBits b)

theorem wordBits_cons (i : Coloured.Colour) (b : OriginalStopping.Blocks) :
    wordBits (i :: b) =
      (returnWord i.val).map Prod.snd ++ wordBits b := by
  simp [wordBits, word]

theorem zip_append_take_drop
    (left u v : List Bool) (h : u.length ≤ left.length) :
    left.zip (u ++ v) =
      (left.take u.length).zip u ++
        (left.drop u.length).zip v := by
  induction u generalizing left with
  | nil => simp
  | cons a u ih =>
      cases left with
      | nil => simp at h
      | cons x left =>
          have h' : u.length ≤ left.length := by
            simp only [List.length_cons] at h
            omega
          simp [ih left h']

def canonicalAdmissible : Fin 37 → List Bool → OriginalStopping.Blocks → Prop
  | k, left, [] => left = []
  | k, left, i :: b =>
      i.val + 1 ≤ left.length ∧
        canonicalTrace k (blockPair left i) ∧
          canonicalAdmissible
            (canonicalWordCarry k (blockPair left i))
            (left.drop (i.val + 1)) b

theorem canonicalAdmissible_iff_trace
    (k : Fin 37) (left : List Bool) (b : OriginalStopping.Blocks)
    (hlen : left.length = (wordBits b).length) :
    canonicalAdmissible k left b ↔
      canonicalTrace k (compareBits left b) := by
  induction b generalizing k left with
  | nil =>
      have hleft : left = [] := by simpa [wordBits] using hlen
      subst left
      simp [canonicalAdmissible, compareBits, canonicalTrace]
  | cons i b ih =>
      have hlen' :
          left.length = (i.val + 1) + (wordBits b).length := by
        simpa [wordBits_cons, List.length_append] using hlen
      have hblock : i.val + 1 ≤ left.length := by omega
      have htail :
          (left.drop (i.val + 1)).length = (wordBits b).length := by
        rw [List.length_drop]
        omega
      have hzip :
          compareBits left (i :: b) =
            blockPair left i ++ compareBits (left.drop (i.val + 1)) b := by
        unfold compareBits blockPair
        rw [wordBits_cons,
          zip_append_take_drop left ((returnWord i.val).map Prod.snd)
            (wordBits b) (by simpa using hblock)]
        simp only [List.length_map,returnWord_length]
      constructor
      · rintro ⟨_, hchunk, hrest⟩
        rw [hzip, canonicalTrace_append]
        exact ⟨hchunk, (ih (k := canonicalWordCarry k (blockPair left i))
          (left := left.drop (i.val + 1)) htail).mp hrest⟩
      · intro h
        rw [hzip, canonicalTrace_append] at h
        refine ⟨hblock, h.1, ?_⟩
        exact (ih (k := canonicalWordCarry k (blockPair left i))
          (left := left.drop (i.val + 1)) htail).mpr h.2

/-! ### StopsAt recursion with no raw Z4 in the computation -/

def canonicalPrunedStopWords :
    ℕ → List Bool → Fin 37 → ℕ → Finset OriginalStopping.Blocks
  | fuel, left, k, 0 => if left = [] then {[]} else ∅
  | 0, left, k, n+1 => ∅
  | fuel+1, left, k, n+1 =>
      Finset.univ.biUnion (fun i : Coloured.Colour =>
        let len := i.val + 1
        if len ≤ left.length ∧ canonicalTrace k (blockPair left i) then
          if n ≤ i.val then
            if left.length = len then {[i]} else ∅
          else
            (canonicalPrunedStopWords fuel (left.drop len)
              (canonicalWordCarry k (blockPair left i)) (n-i.val)).image
                (List.cons i)
        else ∅)

theorem mem_canonicalPrunedStopWords_of_stopping
    (fuel n : ℕ) (left : List Bool) (k : Fin 37)
    (b : OriginalStopping.Blocks)
    (hb : StopsAt n b) (hfuel : b.length ≤ fuel)
    (hlen : left.length = (word b).length)
    (hsem : canonicalAdmissible k left b) :
    b ∈ canonicalPrunedStopWords fuel left k n := by
  induction fuel generalizing n left k b with
  | zero =>
      cases b with
      | nil =>
          have hn : n = 0 := hb.empty_iff.mp rfl
          subst n
          have hleft : left = [] := by simpa [word] using hlen
          simp [canonicalPrunedStopWords, hleft]
      | cons i b =>
          simp only [List.length_cons] at hfuel
          omega
  | succ fuel ih =>
      cases n with
      | zero =>
          have he : b = [] := hb.empty_iff.mpr rfl
          subst b
          have hleft : left = [] := by simpa [word] using hlen
          simp [canonicalPrunedStopWords, hleft]
      | succ n =>
          cases b with
          | nil =>
              have hn : n + 1 = 0 := hb.empty_iff.mp rfl
              omega
          | cons i b =>
              rcases hsem with ⟨hblock, hchunk, htail⟩
              by_cases hnil : b = []
              · subst b
                have hclock : n ≤ i.val := by
                  have h := hb.length_lower
                  rw [word_length_cons, word_nil, List.length_nil,
                    Nat.add_zero] at h
                  omega
                have hleft : left.length = i.val + 1 := by
                  rw [word_length_cons, word_nil, List.length_nil,
                    Nat.add_zero] at hlen
                  exact hlen
                rw [canonicalPrunedStopWords]
                apply Finset.mem_biUnion.mpr
                refine ⟨i, Finset.mem_univ _, ?_⟩
                simp [hblock, hchunk, hclock, hleft]
              ·
                have hprev := hb.previous_lt (by simp : i :: b ≠ [])
                rw [List.dropLast_cons_of_ne_nil hnil,
                  word_length_cons] at hprev
                have hclock : ¬ n ≤ i.val := by omega
                have htailStop : StopsAt (n-i.val) b := by
                  refine ⟨?_, ?_, ?_⟩
                  · have h := hb.length_lower
                    rw [word_length_cons] at h
                    omega
                  · constructor
                    · intro he
                      exact (hnil he).elim
                    · intro hz
                      omega
                  · intro _
                    omega
                have htailFuel : b.length ≤ fuel := by
                  simp only [List.length_cons] at hfuel
                  omega
                have htailLen :
                    (left.drop (i.val + 1)).length = (word b).length := by
                  rw [List.length_drop]
                  rw [word_length_cons] at hlen
                  omega
                have htailMem := ih (n-i.val) (left.drop (i.val + 1))
                  (canonicalWordCarry k (blockPair left i)) b htailStop
                  htailFuel htailLen htail
                rw [canonicalPrunedStopWords]
                apply Finset.mem_biUnion.mpr
                refine ⟨i, Finset.mem_univ _, ?_⟩
                rw [if_pos ⟨hblock, hchunk⟩, if_neg hclock]
                exact Finset.mem_image.mpr ⟨b, htailMem, rfl⟩

/-! ### Actual contact supplies the canonical seed -/

theorem allPrefixCarries_of_difference
    (q : Z4) (w : PairWord) (d e : Digits)
    (hq : q ∈ binaryCarries)
    (h : originalCode (prefixRight w e) -
      originalCode (prefixLeft w d) = proj q) :
    allPrefixCarries q w := by
  induction w generalizing q d e with
  | nil => simpa [allPrefixCarries] using hq
  | cons a w ih =>
      have hq' : carryNext q a.1 a.2 ∈ binaryCarries := by
        have hm := actual_binary_carry_mem hq h 1
        simpa [intCarry, prefixLeft, prefixRight] using hm
      have hone :
          originalCode (prefixRight [a] (prefixRight w e)) -
            originalCode (prefixLeft [a] (prefixLeft w d)) = proj q := by
        simpa [prefixRight, prefixLeft] using h
      have htail := tail_difference_of_prefix_difference q [a]
        (prefixLeft w d) (prefixRight w e) hone
      have htail' :
          originalCode (prefixRight w e) -
            originalCode (prefixLeft w d) =
              proj (carryNext q a.1 a.2) := by
        simpa [wordCarry] using htail
      exact ⟨hq, ih (carryNext q a.1 a.2) d e hq' htail'⟩

theorem contact_gives_canonical_seed
    (short long : OriginalStopping.Blocks) (n : ℕ)
    (hlen : (word short).length + n = (word long).length)
    (hcontact : (planeCell short ∩ planeCell long).Nonempty) :
    ∃ extra : Fin n → Bool,
      canonicalTrace (18 : Fin 37)
        (extensionComparison short long (List.ofFn extra)) := by
  obtain ⟨extra, htrace⟩ :
      ∃ extra : Fin n → Bool,
        allPrefixCarries 0
          (extensionComparison short long (List.ofFn extra)) := by
    obtain ⟨x, hx⟩ := hcontact
    obtain ⟨d, _, hd⟩ := hx.1
    obtain ⟨e, _, he⟩ := hx.2
    let extra : Fin n → Bool := fun k => d k.val
    have hlen' : (word short).length + (List.ofFn extra).length =
        (word long).length := by
      simpa only [List.length_ofFn] using hlen
    have hsides := extensionComparison_prefix_sides short long
      (List.ofFn extra) hlen' (drop n d) e
    have hsplit :
        prefixRight (diagonalBits (List.ofFn extra)) (drop n d) = d := by
      simpa only [extra, leftDigits] using prefixRight_actual_diagonal d n
    have hcodes :
        originalCode (prefixLeft
          (extensionComparison short long (List.ofFn extra)) (drop n d)) =
        originalCode (prefixRight
          (extensionComparison short long (List.ofFn extra)) e) := by
      rw [hsides.1, hsides.2, hsplit, hd, he]
    have hdiff :
        originalCode
            (prefixRight (extensionComparison short long (List.ofFn extra)) e) -
          originalCode
            (prefixLeft (extensionComparison short long (List.ofFn extra))
              (drop n d)) = proj 0 := by
      rw [hcodes, sub_self, proj_zero]
    refine ⟨extra, allPrefixCarries_of_difference 0 _ _ _ (by decide) hdiff⟩
  refine ⟨extra, ?_⟩
  apply (canonicalTrace_iff_allPrefix (18 : Fin 37) _).mpr
  simpa [carryVector_zero_index] using htrace

/-! ### Canonical finite output and the 40-word table -/

def canonicalWordsFor (short : OriginalStopping.Blocks) :
    Finset OriginalStopping.Blocks :=
  (Finset.univ : Finset (Fin 4)).biUnion (fun δ =>
    (Finset.univ : Finset (Fin δ.val → Bool)).biUnion (fun extra =>
      canonicalPrunedStopWords 18
        (wordBits short ++ List.ofFn extra) 18 15))

def secondCanonicalPrunedWords : Finset OriginalStopping.Blocks :=
  (Finset.univ : Finset (Fin 2)).biUnion
    (fun i => canonicalWordsFor (secondNewCell i))

theorem actual_new_contact_mem_canonicalWordsFor
    (i : Fin 2) (b : OriginalStopping.Blocks) (hb : StopsAt 15 b)
    (hcontact :
      (planeCell (secondNewCell i) ∩ planeCell b).Nonempty) :
    b ∈ canonicalWordsFor (secondNewCell i) := by
  obtain ⟨extra, htrace⟩ := contact_gives_canonical_seed
    (secondNewCell i) b
    ((word b).length - (word (secondNewCell i)).length)
    (by have hlow := hb.length_lower; have hn := second_new_word_length i; omega)
    hcontact
  let n := (word b).length - (word (secondNewCell i)).length
  have hnew : (word (secondNewCell i)).length = 15 :=
    second_new_word_length i
  have hlow := hb.length_lower
  have hnlt : n < 4 := by
    dsimp [n]
    have hu := hb.length_upper
    omega
  let δ : Fin 4 := ⟨n, hnlt⟩
  let left : List Bool :=
    wordBits (secondNewCell i) ++ List.ofFn extra
  have hleftLen : left.length = (word b).length := by
    dsimp [left, n, wordBits]
    simp only [List.length_append, List.length_map, List.length_ofFn]
    omega
  have hsem : canonicalAdmissible 18 left b :=
    (canonicalAdmissible_iff_trace 18 left b (by
      simpa [wordBits] using hleftLen)).mpr (by
        simpa [left, compareBits, wordBits, extensionComparison] using htrace)
  have hfuel : b.length ≤ 18 := by
    exact (blocks_length_le_word_length b).trans hb.length_upper
  have hmem := mem_canonicalPrunedStopWords_of_stopping 18 15 left 18 b hb
    hfuel hleftLen hsem
  apply Finset.mem_biUnion.mpr
  refine ⟨δ, Finset.mem_univ _, ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨extra, Finset.mem_univ _, ?_⟩
  simpa [δ, left] using hmem

theorem second_actual_new_contact_mem_canonical
    (b : OriginalStopping.Blocks) (hb : StopsAt 15 b)
    (hcontact : ∃ i : Fin 2,
      (planeCell (secondNewCell i) ∩ planeCell b).Nonempty) :
    b ∈ secondCanonicalPrunedWords := by
  obtain ⟨i, hi⟩ := hcontact
  apply Finset.mem_biUnion.mpr
  exact ⟨i, Finset.mem_univ _,
    actual_new_contact_mem_canonicalWordsFor i b hb hi⟩

def secondNeighbourWords : Finset OriginalStopping.Blocks :=
  { [0,1,2,0,0,1,0,0,0,0,1],
    [0,1,2,0,0,1,0,0,0,0,2],
    [0,1,2,0,0,1,0,0,0,0,3],
    [0,1,2,0,0,1,0,1,0,1],
    [0,1,2,0,0,1,0,1,0,2],
    [0,1,2,0,0,1,0,1,0,3],
    [0,1,2,0,0,1,0,2,1],
    [0,1,2,0,0,1,1,0,0,0],
    [0,1,2,0,0,1,1,0,1],
    [0,1,2,0,0,1,2,0,0],
    [0,1,2,0,0,1,2,0,1],
    [0,1,2,0,0,1,2,0,2],
    [0,1,2,0,0,1,2,0,3],
    [0,1,2,0,0,1,2,1],
    [0,1,2,0,0,1,2,2],
    [0,1,2,0,0,1,2,3],
    [0,1,2,0,0,1,3,0],
    [0,1,2,0,0,1,3,1],
    [0,1,2,0,0,1,3,2],
    [0,1,2,0,2,0,0,0,0,1],
    [0,1,2,0,2,0,0,1,1],
    [0,1,2,0,2,1,0,0,0],
    [0,1,2,0,2,1,0,0,1],
    [0,1,2,0,2,1,0,0,3],
    [0,1,2,0,2,1,1,0],
    [0,1,2,0,2,1,1,1],
    [0,1,2,0,2,1,1,2],
    [0,1,2,0,2,1,1,3],
    [0,1,2,0,2,1,2],
    [0,1,2,0,2,1,3],
    [0,1,2,0,2,3,0],
    [0,1,2,0,2,3,1],
    [0,1,2,3,0,3],
    [2,1,1,1,1,0,0,2],
    [2,1,1,1,2,0,1],
    [2,1,1,1,2,0,2],
    [2,1,1,1,2,0,3],
    [2,1,1,1,3,1],
    [2,1,1,1,3,2],
    [2,1,1,1,3,3] }

theorem second_canonical_pruned_words_eq :
    secondCanonicalPrunedWords = secondNeighbourWords := by
  decide +kernel

theorem second_canonical_neighbour_words_card :
    secondNeighbourWords.card = 40 := by
  decide +kernel

theorem second_actual_new_whole_contact_subset_table
    (b : OriginalStopping.Blocks) (hb : StopsAt 15 b)
    (hcontact : ∃ i : Fin 2,
      (planeCell (secondNewCell i) ∩ planeCell b).Nonempty) :
    b ∈ secondNeighbourWords := by
  rw [← second_canonical_pruned_words_eq]
  exact second_actual_new_contact_mem_canonical b hb hcontact

end RauzyN4.R148ActualSecondMacroNeighbourCanonical
