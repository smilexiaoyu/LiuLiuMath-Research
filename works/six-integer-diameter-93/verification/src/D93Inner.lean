/- SPDX-License-Identifier: Apache-2.0 -/
import D93InnerCore

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace SixIntegers.D93Inner
open SixIntegers.Source97 (pre value letters value_allowed prefix_succ)

/- At t=17 the cut moves to the next cell, including the next source
   block when b=14. The total of one source block is 141+18*a. -/
def extendedRow (a : Int) (b t : Nat) : Int :=
  if t=17 then (if b=14 then 141 + 18*a else row a (b+1) 0) else row a b t

private theorem row_start : ∀ a : Fin 27, row (letters a) 0 0 = 0 := by decide +kernel

private theorem regular_cell (n b t : Nat) (hb : b < 15) :
    regular (15*n+b) t = 18*pre n + 141*(n : Int) + row (value n) b t := by
  have hq : (15*n+b)/15 = n := by omega
  have hr : (15*n+b)%15 = b := by omega
  simp only [regular,hq,hr]

private theorem inner_cell (n b t : Nat) (hb : b < 15) :
    innerPrefix (15*n+b) t = 18*pre n + 141*(n : Int) + extendedRow (value n) b t := by
  by_cases he : t=17
  · subst t
    change regular (15*n+b+1) 0 =
      18*pre n + 141*(n : Int) +
        (if b=14 then 141 + 18*value n else row (value n) (b+1) 0)
    by_cases h14 : b=14
    · rw [ite_eq_left h14, show 15*n+b+1 = 15*(n+1)+0 by omega,
        regular_cell (n+1) 0 0 (by decide), prefix_succ]
      obtain ⟨a,ha⟩ := value_allowed (n+1)
      rw [ha, row_start a]
      omega
    · rw [ite_eq_right h14, show 15*n+b+1 = 15*n+(b+1) by omega]
      exact regular_cell n (b+1) 0 (by omega)
  · simp only [innerPrefix,extendedRow,ite_eq_right he]
    exact regular_cell n b t hb

/- When the first track alone rises, an intermediate change of the
   minimum must be 1 modulo 3. Its size is at most 3. -/
private theorem min_step (a b H L H' L' : Int)
    (hd : (H'=H ∧ L'=L) ∨ (H'=H+1 ∧ L'=L) ∨ (H'=H+1 ∧ L'=L+1)) :
    Small ((b + min (3*H') (18*a+1+3*L')) - (b + min (3*H) (18*a+1+3*L))) := by
  unfold Small
  simp only [Int.min_def]
  split <;> split <;> omega

private def GoodStep (j : Nat) : Prop :=
  (high (j+1) = high j ∧ low (j+1) = low j) ∨
  (high (j+1) = high j + 1 ∧ low (j+1) = low j) ∨
  (high (j+1) = high j + 1 ∧ low (j+1) = low j + 1)

private instance (j : Nat) : Decidable (GoodStep j) := by
  unfold GoodStep
  infer_instance

private theorem track_steps_0 : ∀ t : Fin 16, GoodStep (16*0+t.val) := by decide +kernel
private theorem track_steps_1 : ∀ t : Fin 16, GoodStep (16*1+t.val) := by decide +kernel
private theorem track_steps_2 : ∀ t : Fin 16, GoodStep (16*2+t.val) := by decide +kernel
private theorem track_steps_3 : ∀ t : Fin 16, GoodStep (16*3+t.val) := by decide +kernel
private theorem track_steps_4 : ∀ t : Fin 16, GoodStep (16*4+t.val) := by decide +kernel
private theorem track_steps_5 : ∀ t : Fin 16, GoodStep (16*5+t.val) := by decide +kernel
private theorem track_steps_6 : ∀ t : Fin 16, GoodStep (16*6+t.val) := by decide +kernel
private theorem track_steps_7 : ∀ t : Fin 16, GoodStep (16*7+t.val) := by decide +kernel
private theorem track_steps_8 : ∀ t : Fin 16, GoodStep (16*8+t.val) := by decide +kernel
private theorem track_steps_9 : ∀ t : Fin 16, GoodStep (16*9+t.val) := by decide +kernel
private theorem track_steps_10 : ∀ t : Fin 16, GoodStep (16*10+t.val) := by decide +kernel
private theorem track_steps_11 : ∀ t : Fin 16, GoodStep (16*11+t.val) := by decide +kernel
private theorem track_steps_12 : ∀ t : Fin 16, GoodStep (16*12+t.val) := by decide +kernel
private theorem track_steps_13 : ∀ t : Fin 16, GoodStep (16*13+t.val) := by decide +kernel
private theorem track_steps_14 : ∀ t : Fin 16, GoodStep (16*14+t.val) := by decide +kernel
private theorem track_steps : ∀ b : Fin 15, ∀ t : Fin 16, GoodStep (16*b.val+t.val) := by
  intro ⟨b,hb⟩
  match b with
  | 0 => exact track_steps_0
  | 1 => exact track_steps_1
  | 2 => exact track_steps_2
  | 3 => exact track_steps_3
  | 4 => exact track_steps_4
  | 5 => exact track_steps_5
  | 6 => exact track_steps_6
  | 7 => exact track_steps_7
  | 8 => exact track_steps_8
  | 9 => exact track_steps_9
  | 10 => exact track_steps_10
  | 11 => exact track_steps_11
  | 12 => exact track_steps_12
  | 13 => exact track_steps_13
  | 14 => exact track_steps_14
  | n+15 => omega

private theorem row_end : ∀ a : Fin 27,
    row (letters a) 14 16 = 141 + 18*letters a := by decide +kernel

private theorem nonfinal (a : Int) (b t : Nat) (ht : t < 17) :
    extendedRow a b t = row a b t := by
  unfold extendedRow
  rw [ite_eq_right (show t ≠ 17 by omega)]

private theorem row_range (a : Fin 27) (b t : Nat) (hb : b < 15) (ht : t < 17) :
    Small (extendedRow (letters a) b (t+1) - extendedRow (letters a) b t) := by
  rw [nonfinal (letters a) b t ht]
  by_cases h : t < 16
  · rw [nonfinal (letters a) b (t+1) (by omega)]
    unfold row
    rw [show 16*b+(t+1) = 16*b+t+1 by omega]
    exact min_step (letters a) (b : Int) (high (16*b+t)) (low (16*b+t))
      (high (16*b+t+1)) (low (16*b+t+1)) (track_steps ⟨b,hb⟩ ⟨t,h⟩)
  · have h16 : t=16 := by omega
    subst t
    change Small ((if b=14 then 141 + 18*letters a else row (letters a) (b+1) 0) -
      row (letters a) b 16)
    by_cases h14 : b=14
    · subst b
      change Small ((141 + 18*letters a) - row (letters a) 14 16)
      rw [row_end a]
      unfold Small
      omega
    · rw [ite_eq_right h14]
      unfold Small row
      rw [show 16*(b+1)+0 = 16*b+16 by omega]
      omega

theorem inner_step (i t : Nat) (ht : t < 17) :
    Small (innerPrefix i (t+1) - innerPrefix i t) := by
  let n := i/15
  let b := i%15
  have hb : b < 15 := Nat.mod_lt _ (by decide)
  have hi : 15*n+b = i := by dsimp [n,b]; omega
  have h0 := inner_cell n b t hb
  have h1 := inner_cell n b (t+1) hb
  rw [hi] at h0 h1
  obtain ⟨a,ha⟩ := value_allowed n
  rw [ha] at h0 h1
  have hd : innerPrefix i (t+1) - innerPrefix i t =
      extendedRow (letters a) b (t+1) - extendedRow (letters a) b t := by omega
  rw [hd]
  exact row_range a b t hb ht

#print axioms inner_step
end SixIntegers.D93Inner
