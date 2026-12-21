module

public import PaperLib.Combinatorics.Words.GeneralizedLyndon
import Mathlib.Data.Nat.Find

/-!
# The Burcroff–Winsor extension conjecture

Among the nontrivial rotations, choose one with a longest common prefix with the
original word. Repeat the suffix starting at that rotation. Up through every position
needed to compare with a rotation, the resulting word agrees with the periodic word.
-/

namespace Papers.BurcroffWinsor

open InfiniteWord

variable {α : Type*}

/-- Read the first difference of a finite rotation in the periodic word. -/
private lemma rotationWitness {ord : ℕ → LinearOrder α} {w : List α}
    (hw : List.IsGenLyndon ord w) {i : ℕ} (hi : 0 < i) (him : i < w.length) :
    ∃ ℓ < w.length,
      (∀ t < ℓ, w.periodicWord hw.ne_nil t = w.periodicWord hw.ne_nil (i + t)) ∧
      List.posLt ord ℓ (w.periodicWord hw.ne_nil ℓ) (w.periodicWord hw.ne_nil (i + ℓ)) := by
  obtain ⟨ℓ, hℓ, hr, heq, hlt⟩ :=
    (List.genLexLt_iff_exists_index_of_length_eq (w.length_rotate i).symm).mp
      (hw.lt_rotate hi him)
  have rot (t : ℕ) (ht : t < (w.rotate i).length) :
      w.periodicWord hw.ne_nil (i + t) = (w.rotate i)[t] := by
    rw [Nat.add_comm, ← List.periodicWord_rotate, List.periodicWord_of_lt _ _ ht]
  refine ⟨ℓ, hℓ, ?_, ?_⟩
  · intro t ht
    rw [List.periodicWord_of_lt _ _ (ht.trans hℓ), rot t (ht.trans hr)]
    have ht' : t < (w.take ℓ).length := by simp [ht, ht.trans hℓ]
    simpa only [List.getElem_take] using List.getElem_of_eq heq ht'
  · rw [List.periodicWord_of_lt _ _ hℓ, rot ℓ hr]
    exact hlt

/-- Keep the first `m` letters and repeat the block from `j` through `m - 1`. -/
private lemma periodicTail (U : ℕ → α) {m j : ℕ} (hj : j < m) :
    ∃ x : ℕ → α, (∀ n < m, x n = U n) ∧ ∀ t, x (m + t) = x (j + t) := by
  let x := fun n ↦ if n < j then U n else U (j + (n - j) % (m - j))
  refine ⟨x, ?_, ?_⟩
  · intro n hn
    dsimp only [x]
    split
    · rfl
    · rw [Nat.mod_eq_of_lt (by omega), Nat.add_sub_of_le (by omega)]
  · intro t
    dsimp only [x]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show m + t - j = t + (m - j) by omega,
      Nat.add_mod_right, Nat.add_sub_cancel_left]

/-- The overlap may be longer than one copy of the repeated suffix. -/
private lemma shadow {U x : ℕ → α} {m j L : ℕ} (hj : j < m)
    (hU : ∀ t, U (m + t) = U t) (hoverlap : ∀ t < L, U t = U (j + t))
    (hcopy : ∀ n < m, x n = U n) (hperiod : ∀ t, x (m + t) = x (j + t)) :
    ∀ n < m + L, x n = U n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h : n < m
    · exact hcopy n h
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    calc
      x (m + t) = x (j + t) := hperiod t
      _ = U (j + t) := ih (j + t) (by omega) (by omega)
      _ = U t := (hoverlap t (by omega)).symm
      _ = U (m + t) := (hU t).symm

/-- A shift by `m + s` gives the same infinite suffix as the smaller positive shift `j + s`. -/
private lemma allShifts {ord : ℕ → LinearOrder α} {x : ℕ → α} {j m : ℕ}
    (hj₀ : 0 < j) (hj : j < m) (hperiod : ∀ t, x (m + t) = x (j + t))
    (hsmall : ∀ i, 0 < i → i < m → InfGenLexLt ord x (fun t ↦ x (i + t))) :
    IsInfGenLyndon ord x := by
  apply isInfGenLyndon_iff.mpr
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases h : k < m
    · exact hsmall k hk h
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have heq : (fun t ↦ x (m + s + t)) = (fun t ↦ x (j + s + t)) := by
      funext t
      rw [Nat.add_assoc, Nat.add_assoc, hperiod]
    rw [heq]
    exact ih (j + s) (by omega) (by omega)

/-- Every finite generalized Lyndon word of length at least two has an infinite
generalized Lyndon extension, with the original order sequence used for every comparison. -/
public theorem extension.{u} : InfiniteWord.BurcroffWinsorConjecture.{u} := by
  classical
  apply burcroffWinsorConjecture_iff.mpr
  intro α ord w hw hm
  let U := w.periodicWord hw.ne_nil
  -- Maximize the length of an agreement, using shift 1 for the empty agreement.
  let P := fun l : ℕ ↦ ∃ i, 0 < i ∧ i < w.length ∧ ∀ t < l, U t = U (i + t)
  have hzero : P 0 := ⟨1, by omega, by omega, by simp⟩
  let L := Nat.findGreatest P w.length
  have hL : P L := Nat.findGreatest_spec (Nat.zero_le _) hzero
  obtain ⟨j, hj₀, hj, hoverlap⟩ := hL
  obtain ⟨x, hcopy, hperiod⟩ := periodicTail U hj
  have hU (t : ℕ) : U (w.length + t) = U t := by
    rw [Nat.add_comm]
    exact List.periodicWord_add_length w hw.ne_nil t
  have hagree := shadow hj hU hoverlap hcopy hperiod
  refine ⟨x, allShifts hj₀ hj hperiod ?_, ?_⟩
  · intro i hi him
    obtain ⟨ℓ, hℓ, hprefix, hlt⟩ := rotationWitness hw hi him
    have hbound : ℓ ≤ L :=
      Nat.le_findGreatest (P := P) hℓ.le ⟨i, hi, him, hprefix⟩
    -- The initial and shifted letters, including the first difference, all lie below m + L.
    refine infGenLexLt_iff.mpr ⟨ℓ, ?_, ?_⟩
    · refine List.ext_getElem (by simp) ?_
      intro t ht _
      rw [List.length_infPrefix] at ht
      rw [List.getElem_infPrefix, List.getElem_infPrefix]
      exact (hagree t (by omega)).trans ((hprefix t ht).trans (hagree (i + t) (by omega)).symm)
    · rw [hagree ℓ (by omega), hagree (i + ℓ) (by omega)]
      exact hlt
  · refine List.ext_getElem (List.length_infPrefix _ _) ?_
    intro n _ hn
    rw [List.getElem_infPrefix, hcopy n hn]
    exact List.periodicWord_of_lt w hw.ne_nil hn

end Papers.BurcroffWinsor
