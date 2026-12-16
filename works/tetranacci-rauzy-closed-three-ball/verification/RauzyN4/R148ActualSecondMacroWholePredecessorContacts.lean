import RauzyN4.R148ActualSecondMacroLiteralCells
import RauzyN4.R148ContextFiniteStarMerging
import RauzyN4.R148ActualRecursivePortDecomposition
import Mathlib.Tactic

/-!
Whole-cell contacts for the actual second selected macro.

The finite calculation ranges over every binary completion of the shorter
complete prefix.  Its geometric consumer splits an arbitrary actual tail,
and therefore excludes whole closed cells, including all boundary aliases.
The sixty-one predecessor cells are the literal family from LiteralCells;
no claim that this list is the entire original predecessor domain is made.
-/
noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualSecondMacroWholePredecessorContacts

open OriginalStopping
open R148ActualSecondMacroLiteralCells
open R148ContextFiniteStarMerging
open R148RelativeHistoryPortals
open R148ActualRecursivePortDecomposition

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Compare the entire shorter prefix, its finite actual tail segment, and
the entire longer prefix at one common original binary clock. -/
def extensionComparison (short long : OriginalStopping.Blocks)
    (extra : List Bool) : PairWord :=
  ((word short).map Prod.snd ++ extra).zip ((word long).map Prod.snd)

theorem extensionComparison_prefix_sides
    (short long : OriginalStopping.Blocks) (extra : List Bool)
    (hlen : (word short).length + extra.length = (word long).length)
    (d e : Digits) :
    prefixLeft (extensionComparison short long extra) d =
        prefixRight (word short) (prefixRight (diagonalBits extra) d) ∧
      prefixRight (extensionComparison short long extra) e =
        prefixRight (word long) e := by
  have hlength : ((word short).map Prod.snd ++ extra).length =
      ((word long).map Prod.snd).length := by
    simpa only [List.length_append, List.length_map] using hlen
  have hfirst : (extensionComparison short long extra).map Prod.fst =
      (word short).map Prod.snd ++ extra := by
    exact List.map_fst_zip (by omega)
  have hsecond : (extensionComparison short long extra).map Prod.snd =
      (word long).map Prod.snd := by
    exact List.map_snd_zip (by omega)
  constructor
  · rw [prefixLeft_foldr, hfirst, prefixRight_diagonalBits,
      prefixRight_foldr, List.foldr_append]
  · rw [prefixRight_foldr, hsecond, prefixRight_foldr]

/-- A necessary-carry exclusion for unequal-length WHOLE complete cells.
The finite quantifier includes every possible first `n` digits of an actual
tail, without choosing an address or requiring a unique boundary code. -/
theorem unequal_length_whole_planeCells_empty
    (short long : OriginalStopping.Blocks) (n : ℕ)
    (hlen : (word short).length + n = (word long).length)
    (hexclude : ∀ extra : Fin n → Bool,
      wordCarry 0 (extensionComparison short long (List.ofFn extra)) ∉
        binaryCarries) :
    planeCell short ∩ planeCell long = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨d, _, hd⟩ := hx.1
  obtain ⟨e, _, he⟩ := hx.2
  let extra : Fin n → Bool := fun k => d k.val
  have hlen' : (word short).length + (List.ofFn extra).length =
      (word long).length := by
    simpa only [List.length_ofFn] using hlen
  have hsides := extensionComparison_prefix_sides short long
    (List.ofFn extra) hlen' (drop n d) e
  have hsplit : prefixRight (diagonalBits (List.ofFn extra)) (drop n d) = d := by
    simpa only [extra, leftDigits] using prefixRight_actual_diagonal d n
  have hcodes :
      originalCode (prefixLeft
        (extensionComparison short long (List.ofFn extra)) (drop n d)) =
      originalCode (prefixRight
        (extensionComparison short long (List.ofFn extra)) e) := by
    rw [hsides.1, hsides.2, hsplit, hd, he]
  exact hexclude extra (carry_mem_of_equal_prefixed_codes _ _ _ hcodes)

def secondNewCell (i : Fin 2) : OriginalStopping.Blocks :=
  secondCutCell (secondNewIndex i)

theorem second_new_word_length :
    ∀ i : Fin 2, (word (secondNewCell i)).length = 15 := by
  decide

theorem second_predecessor_word_length_range :
    ∀ j : Fin 61,
      15 ≤ (word (secondPredecessorCell j)).length ∧
        (word (secondPredecessorCell j)).length ≤ 18 := by
  decide

/-- Every binary extension of length zero through three is checked.  This
is only the original necessary carry automaton, not a sampled contact table. -/
theorem second_nonselected_predecessor_carry_excluded :
    ∀ i : Fin 2, ∀ j : Fin 61,
      secondPredecessorCell j ∉ secondOldWords →
      ∀ extra : Fin ((word (secondPredecessorCell j)).length -
          (word (secondNewCell i)).length) → Bool,
        wordCarry 0
          (extensionComparison (secondNewCell i) (secondPredecessorCell j)
            (List.ofFn extra)) ∉ binaryCarries := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem second_nonselected_predecessor_count :
    (secondPredecessorWords \ secondOldWords).card = 49 := by
  decide

/-- The actual ninety-eight exclusions, each for an entire closed cell. -/
theorem second_new_nonselected_predecessor_whole_inter_empty
    (i : Fin 2) (j : Fin 61)
    (hj : secondPredecessorCell j ∉ secondOldWords) :
    planeCell (secondNewCell i) ∩ planeCell (secondPredecessorCell j) = ∅ := by
  apply unequal_length_whole_planeCells_empty
    (secondNewCell i) (secondPredecessorCell j)
    ((word (secondPredecessorCell j)).length - (word (secondNewCell i)).length)
  · have hn := second_new_word_length i
    have ho := (second_predecessor_word_length_range j).1
    omega
  · exact second_nonselected_predecessor_carry_excluded i j hj

def secondNewSupport : Set stablePlane :=
  R148ActualStoppingLayerHit.selectedLayer secondNewWords

def secondOldSupport : Set stablePlane :=
  R148ActualStoppingLayerHit.selectedLayer secondOldWords

theorem second_new_support_eq_two_whole_cells :
    secondNewSupport = ⋃ i : Fin 2, planeCell (secondNewCell i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Set.mem_iUnion.mpr ⟨i, hxb⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion₂.mpr
      ⟨secondNewCell i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

theorem second_old_support_eq_twelve_whole_cells :
    secondOldSupport = ⋃ i : Fin 12,
      planeCell (secondCutCell (secondOldIndex i)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Set.mem_iUnion.mpr ⟨i, hxb⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion₂.mpr
      ⟨secondCutCell (secondOldIndex i),
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

/-- Intersecting the listed sixty-one whole predecessors with the two
whole new cells gives exactly the same set as the twelve selected olds. -/
theorem second_whole_predecessor_contacts_eq_selected_old_contacts :
    secondPredecessorUnion ∩ secondNewSupport =
      secondOldSupport ∩ secondNewSupport := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx.1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    have hnew : x ∈ ⋃ i : Fin 2, planeCell (secondNewCell i) := by
      rw [← second_new_support_eq_two_whole_cells]
      exact hx.2
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hnew
    have hold : secondPredecessorCell j ∈ secondOldWords := by
      by_contra hn
      have hbad : x ∈ planeCell (secondNewCell i) ∩
          planeCell (secondPredecessorCell j) := ⟨hxi, hxb⟩
      rw [second_new_nonselected_predecessor_whole_inter_empty i j hn] at hbad
      exact hbad.elim
    exact ⟨Set.mem_iUnion₂.mpr ⟨secondPredecessorCell j, hold, hxb⟩, hx.2⟩
  · intro hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx.1
    exact ⟨Set.mem_iUnion₂.mpr
      ⟨b, second_old_words_subset_predecessorWords hb, hxb⟩, hx.2⟩

def secondWhole61Attachment : Set stablePlane :=
  secondPredecessorUnion ∩ secondNewSupport

def secondWhole12Attachment : Set stablePlane :=
  secondOldSupport ∩ secondNewSupport

theorem second_whole61attachment_eq_whole12attachment :
    secondWhole61Attachment = secondWhole12Attachment :=
  second_whole_predecessor_contacts_eq_selected_old_contacts

end RauzyN4.R148ActualSecondMacroWholePredecessorContacts
