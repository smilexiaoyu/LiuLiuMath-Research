import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace RationalBase

def apOffset (H A X : Nat) : Nat := (A+H*(X/H+1)-X)%H

def apLength (H A X L : Nat) : Nat := (L+(H-1-apOffset H A X))/H

theorem apOffset_lt (H A X : Nat) (hH : 0<H) : apOffset H A X<H :=
  Nat.mod_lt _ hH

theorem congruent_apOffset (H A X : Nat) (hH : 0<H) :
    X+apOffset H A X ≡ A [MOD H] := by
  have hx : X≤A+H*(X/H+1) := by
    have he := Nat.mod_add_div X H
    have hr := Nat.mod_lt X hH
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h := (Nat.mod_modEq (A+H*(X/H+1)-X) H).add_left X
  rw [Nat.add_sub_of_le hx] at h
  unfold apOffset
  apply h.trans
  simp [Nat.ModEq,Nat.add_mul_mod_self_left]

theorem apOffset_characterizes (H A X i : Nat) (hH : 0<H) :
    (X+i)%H=A%H ↔ i%H=apOffset H A X := by
  have e : (apOffset H A X)%H=apOffset H A X := Nat.mod_eq_of_lt (apOffset_lt H A X hH)
  constructor
  · intro hs
    have h : X+i ≡ X+apOffset H A X [MOD H] :=
      (show X+i ≡ A [MOD H] by exact hs).trans (congruent_apOffset H A X hH).symm
    have hh := h.add_left_cancel' X
    simpa only [Nat.ModEq,e] using hh
  · intro hs
    have h : i ≡ apOffset H A X [MOD H] := by simpa only [Nat.ModEq,e] using hs
    exact (h.add_left X).trans (congruent_apOffset H A X hH)

theorem apLength_iff (H A X L k : Nat) (hH : 0<H) :
    k<apLength H A X L ↔ apOffset H A X+H*k<L := by
  unfold apLength
  rw [Nat.lt_div_iff_mul_lt hH,Nat.mul_comm k H]
  have hlt := apOffset_lt H A X hH
  omega

theorem apLength_error (H A X L : Nat) (hH : 0<H) :
    |(apLength H A X L:ℝ)-(L:ℝ)/(H:ℝ)|≤1 := by
  let r := apOffset H A X
  let Y := L+(H-1-r)
  let N := apLength H A X L
  have hr := apOffset_lt H A X hH
  have hb : H*N≤Y := Nat.mul_div_le _ _
  have ht : Y<H*(N+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self _)
  have hYL : L≤Y := Nat.le_add_right _ _
  have hYU : Y<L+H := by unfold Y r; omega
  have lo : L<H*(N+1) := hYL.trans_lt ht
  have hi : H*N<L+H := hb.trans_lt hYU
  have hHr : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  have lo' : (L:ℝ)<(H:ℝ)*((N:ℝ)+1) := by exact_mod_cast lo
  have hi' : (H:ℝ)*(N:ℝ)<(L:ℝ)+(H:ℝ) := by exact_mod_cast hi
  apply abs_le.mpr
  constructor
  · have he := (div_lt_iff₀ hHr).mpr (by rw [mul_comm]; exact lo')
    linarith only [he]
  · have he : (N:ℝ)<(L:ℝ)/(H:ℝ)+1 := by
      rw [←div_self (ne_of_gt hHr),←add_div]
      exact (lt_div_iff₀ hHr).mpr (by rw [mul_comm]; exact hi')
    linarith only [he]

theorem ap_summation {E : Type*} [AddCommMonoid E] (F : Nat→E)
    (H A X L : Nat) (hH : 0<H) :
    (∑ i ∈ (Finset.range L).filter (fun i => (X+i)%H=A%H),F (X+i)) =
      ∑ k ∈ Finset.range (apLength H A X L),F (X+apOffset H A X+H*k) := by
  classical
  symm
  refine Finset.sum_bij (fun k _ => apOffset H A X+H*k) ?_ ?_ ?_ ?_
  · intro k hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ((apLength_iff H A X L k hH).mp (Finset.mem_range.mp hk)),?_⟩
    apply (apOffset_characterizes H A X _ hH).mpr
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (apOffset_lt H A X hH)]
  · intro k _ l _ he
    exact Nat.eq_of_mul_eq_mul_left hH (Nat.add_left_cancel he)
  · intro i hi
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hi
    have he := (apOffset_characterizes H A X i hH).mp hr
    have hh := Nat.mod_add_div i H
    rw [he] at hh
    refine ⟨i/H,Finset.mem_range.mpr ((apLength_iff H A X L (i/H) hH).mpr (by
      rw [hh]; exact Finset.mem_range.mp hi)),hh⟩
  · intro k _
    rw [Nat.add_assoc]

#print axioms apLength_error
#print axioms ap_summation
end RationalBase
