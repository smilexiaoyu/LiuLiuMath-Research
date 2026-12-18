import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace RationalBase

section WordLanguage

variable {A : Type*}

def occursAtNat (x : Nat→A) {k : Nat} (w : Fin k→A) (start : Nat) : Prop :=
  ∀ j : Fin k,x (start+j.val)=w j

noncomputable def wordCount (x : Nat→A) {k : Nat} (w : Fin k→A) (X L : Nat) : Nat := by
  classical
  exact ((Finset.range L).filter (fun i => occursAtNat x w (X+i))).card

def WordLanguageNat (x : Nat→A) (y : Nat→A) : Prop :=
  ∀ (k : Nat) (a : Nat), ∃ b : Nat, ∀ i : Fin k,y (a+i.val)=x (b+i.val)

def WordLanguageInt (x : Nat→A) (y : Int→A) : Prop :=
  ∀ (k : Nat) (a : Int), ∃ b : Nat, ∀ i : Fin k,y (a+(i.val:Int))=x (b+i.val)

/-- Any single positive uniform lower frequency guarantees bounded gaps
in the true source word. No behavior of an unrelated random model is used. -/
theorem positive_uniform_count_has_bounded_gaps (x : Nat→A) {k : Nat} (w : Fin k→A)
    (L : Nat) (d : ℝ) (hd : 0<d) (hcount : ∀ X : Nat, d≤(wordCount x w X L:ℝ)) :
    ∀ X : Nat,∃ i<L,occursAtNat x w (X+i) := by
  intro X
  classical
  have h0 : 0<wordCount x w X L := by exact_mod_cast (hd.trans_le (hcount X))
  unfold wordCount at h0
  have hp := Finset.card_pos.mp h0
  obtain ⟨i,hi⟩ := hp
  exact ⟨i,Finset.mem_range.mp (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩

/-- An actual source-word bounded-gap certificate transfers to every
admissible one-sided point, including arbitrary positions of its word. -/
theorem bounded_gaps_on_admissible_nat (x y : Nat→A) (hy : WordLanguageNat x y)
    {k : Nat} (w : Fin k→A) (L : Nat)
    (h : ∀ X : Nat,∃ i<L,occursAtNat x w (X+i)) :
    ∀ a : Nat,∃ i<L,occursAtNat y w (a+i) := by
  intro a
  obtain ⟨b,hb⟩ := hy (L+k) a
  obtain ⟨i,hi,hw⟩ := h b
  refine ⟨i,hi,?_⟩
  intro j
  let t : Fin (L+k) := ⟨i+j.val,by have := j.isLt; omega⟩
  have hh := hb t
  calc
    _ = x (b+i+j.val) := by simpa only [t,Nat.add_assoc] using hh
    _ = _ := hw j

/-- The genuine two-sided hull satisfies the same bounded gaps on every
integer interval, including intervals with negative indices. -/
theorem bounded_gaps_on_admissible_int (x : Nat→A) (y : Int→A) (hy : WordLanguageInt x y)
    {k : Nat} (w : Fin k→A) (L : Nat)
    (h : ∀ X : Nat,∃ i<L,occursAtNat x w (X+i)) :
    ∀ a : Int,∃ i : Nat,i<L ∧ ∀ j : Fin k,y (a+(i:Int)+(j.val:Int))=w j := by
  intro a
  obtain ⟨b,hb⟩ := hy (L+k) a
  obtain ⟨i,hi,hw⟩ := h b
  refine ⟨i,hi,?_⟩
  intro j
  let t : Fin (L+k) := ⟨i+j.val,by have := j.isLt; omega⟩
  have hh := hb t
  calc
    _ = x (b+i+j.val) := by simpa only [t,Int.natCast_add,Int.add_assoc,Nat.add_assoc] using hh
    _ = _ := hw j


noncomputable def wordCountInt (y : Int→A) {k : Nat} (w : Fin k→A) (a : Int) (L : Nat) : Nat := by
  classical
  exact ((Finset.range L).filter (fun i : Nat => ∀ j : Fin k,y (a+(i:Int)+(j.val:Int))=w j)).card

/-- Exact transfer of counts, not merely of positivity. Both finite windows
used in a comparison are contiguous words in the actual source language. -/
theorem wordCount_transfer_nat (x y : Nat→A) (hy : WordLanguageNat x y) {k : Nat}
    (w : Fin k→A) (a L : Nat) : ∃ b : Nat,wordCount y w a L=wordCount x w b L := by
  obtain ⟨b,hb⟩ := hy (L+k) a
  refine ⟨b,?_⟩
  unfold wordCount
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  refine and_congr_right (fun hi => ?_)
  unfold occursAtNat
  have eq (j : Fin k) : y (a+i+j.val)=x (b+i+j.val) := by
    let t : Fin (L+k) := ⟨i+j.val,by have := j.isLt; omega⟩
    simpa only [t,Nat.add_assoc] using hb t
  simp_rw [eq]

theorem wordCount_transfer_int (x : Nat→A) (y : Int→A) (hy : WordLanguageInt x y) {k : Nat}
    (w : Fin k→A) (a : Int) (L : Nat) : ∃ b : Nat,wordCountInt y w a L=wordCount x w b L := by
  obtain ⟨b,hb⟩ := hy (L+k) a
  refine ⟨b,?_⟩
  unfold wordCountInt wordCount
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  refine and_congr_right (fun hi => ?_)
  unfold occursAtNat
  have eq (j : Fin k) : y (a+(i:Int)+(j.val:Int))=x (b+i+j.val) := by
    let t : Fin (L+k) := ⟨i+j.val,by have := j.isLt; omega⟩
    simpa only [t,Int.natCast_add,Int.add_assoc,Nat.add_assoc] using hb t
  simp_rw [eq]

#print axioms wordCount_transfer_nat
#print axioms wordCount_transfer_int

#print axioms bounded_gaps_on_admissible_nat
#print axioms bounded_gaps_on_admissible_int
end WordLanguage
end RationalBase
