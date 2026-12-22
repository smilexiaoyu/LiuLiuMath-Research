/- SPDX-License-Identifier: Apache-2.0 -/
import Std
import Lean.Elab.Tactic.Omega
notation "ℕ" => Nat
notation "ℤ" => Int
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace SixIntegers.Source97

def letters (i : Fin 27) : Int := i.val
def bases : Array Int := #[0, 3, 7, 18, 28, 30, 30, 36, 43, 48, 49, 52, 63, 64, 75, 84, 84, 94, 94, 103, 111, 121, 127, 129, 135, 135, 141, 144, 153, 163, 166, 168, 177, 187, 196, 202, 205, 207, 210, 220, 229, 231, 234, 243, 249, 249, 255, 265, 271, 273, 277, 280, 280, 282, 282, 285, 286, 297, 298, 307, 318, 325, 330, 336, 336, 346, 348, 349, 357, 366, 372, 376, 376, 381, 385, 394, 405, 409, 420, 427, 436, 436, 439, 440, 451, 460, 460, 463, 468, 469, 477, 478, 481, 489, 496, 496, 504, 510]
def thresholds : Array Int := #[0, 1, 2, 2, 2, 4, 5, 5, 5, 5, 7, 8, 8, 10, 11, 11, 13, 14, 16, 17, 17, 17, 17, 19, 20, 22, 23, 23, 23, 23, 23, 25, 26, 26, 26, 26, 26, 28, 29, 29, 29, 31, 32, 32, 32, 34, 35, 35, 35, 37, 38, 38, 40, 41, 43, 44, 46, 47, 49, 50, 50, 50, 50, 50, 52, 53, 55, 56, 56, 56, 56, 56, 58, 59, 59, 59, 59, 59, 59, 59, 59, 61, 62, 64, 65, 65, 67, 68, 68, 70, 71, 73, 74, 74, 74, 76, 77, 78]
def periodic (n : Nat) : Int := 510 * (n/97 : Nat) + bases[n%97]!
def blockPrefix (a : Int) (r : Nat) : Int := bases[r]! + 12 * min thresholds[r]! (3*a)
def child (a : Int) (r : Nat) : Int := blockPrefix a (r+1) - blockPrefix a r

theorem child_zero : child 15 0 = 15 := by decide +kernel
theorem bounded : ∀ i : Fin 27, 0 ≤ letters i ∧ letters i ≤ 26 := by decide +kernel
theorem limits : ∀ r : Fin 97, thresholds[r.val]! % 3 ≠ 0 ∨
    thresholds[r.val]! = 0 ∨ thresholds[r.val]! = 78 := by decide +kernel
private theorem child_closed_0 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 0) r.val = letters j := by decide +kernel
private theorem child_closed_1 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 1) r.val = letters j := by decide +kernel
private theorem child_closed_2 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 2) r.val = letters j := by decide +kernel
private theorem child_closed_3 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 3) r.val = letters j := by decide +kernel
private theorem child_closed_4 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 4) r.val = letters j := by decide +kernel
private theorem child_closed_5 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 5) r.val = letters j := by decide +kernel
private theorem child_closed_6 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 6) r.val = letters j := by decide +kernel
private theorem child_closed_7 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 7) r.val = letters j := by decide +kernel
private theorem child_closed_8 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 8) r.val = letters j := by decide +kernel
private theorem child_closed_9 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 9) r.val = letters j := by decide +kernel
private theorem child_closed_10 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 10) r.val = letters j := by decide +kernel
private theorem child_closed_11 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 11) r.val = letters j := by decide +kernel
private theorem child_closed_12 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 12) r.val = letters j := by decide +kernel
private theorem child_closed_13 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 13) r.val = letters j := by decide +kernel
private theorem child_closed_14 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 14) r.val = letters j := by decide +kernel
private theorem child_closed_15 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 15) r.val = letters j := by decide +kernel
private theorem child_closed_16 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 16) r.val = letters j := by decide +kernel
private theorem child_closed_17 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 17) r.val = letters j := by decide +kernel
private theorem child_closed_18 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 18) r.val = letters j := by decide +kernel
private theorem child_closed_19 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 19) r.val = letters j := by decide +kernel
private theorem child_closed_20 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 20) r.val = letters j := by decide +kernel
private theorem child_closed_21 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 21) r.val = letters j := by decide +kernel
private theorem child_closed_22 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 22) r.val = letters j := by decide +kernel
private theorem child_closed_23 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 23) r.val = letters j := by decide +kernel
private theorem child_closed_24 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 24) r.val = letters j := by decide +kernel
private theorem child_closed_25 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 25) r.val = letters j := by decide +kernel
private theorem child_closed_26 : ∀ r : Fin 97, ∃ j : Fin 27, child (letters 26) r.val = letters j := by decide +kernel
theorem child_closed : ∀ a : Fin 27, ∀ r : Fin 97,
    ∃ j : Fin 27, child (letters a) r.val = letters j := by
  intro ⟨a, ha⟩
  match a with
  | 0 => exact child_closed_0
  | 1 => exact child_closed_1
  | 2 => exact child_closed_2
  | 3 => exact child_closed_3
  | 4 => exact child_closed_4
  | 5 => exact child_closed_5
  | 6 => exact child_closed_6
  | 7 => exact child_closed_7
  | 8 => exact child_closed_8
  | 9 => exact child_closed_9
  | 10 => exact child_closed_10
  | 11 => exact child_closed_11
  | 12 => exact child_closed_12
  | 13 => exact child_closed_13
  | 14 => exact child_closed_14
  | 15 => exact child_closed_15
  | 16 => exact child_closed_16
  | 17 => exact child_closed_17
  | 18 => exact child_closed_18
  | 19 => exact child_closed_19
  | 20 => exact child_closed_20
  | 21 => exact child_closed_21
  | 22 => exact child_closed_22
  | 23 => exact child_closed_23
  | 24 => exact child_closed_24
  | 25 => exact child_closed_25
  | 26 => exact child_closed_26
  | n+27 => omega
theorem block_start : ∀ a : Fin 27, blockPrefix (letters a) 0 = 0 := by decide +kernel
theorem block_total : ∀ a : Fin 27, blockPrefix (letters a) 97 = 510 + 36 * letters a := by decide +kernel
/-- The fixed point is defined by a strictly smaller quotient. -/
def value (n : ℕ) : ℤ :=
  if hn : n = 0 then 15 else child (value (n/97)) (n%97)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

theorem value_eq (n : ℕ) : value n = child (value (n/97)) (n%97) := by
  by_cases hn : n = 0
  · subst n
    simp [value, child_zero]
  · rw [value]
    simp only [hn, ↓reduceDIte]

theorem value_allowed (n : ℕ) : ∃ a : Fin 27, value n = letters a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨15, by rw [value]; exact (by decide +kernel : (15 : ℤ) = letters 15)⟩
    · obtain ⟨a, ha⟩ := ih (n/97)
        (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      obtain ⟨j, hj⟩ := child_closed a ⟨n%97, Nat.mod_lt _ (by decide)⟩
      exact ⟨j, by rw [value_eq, ha]; exact hj⟩

theorem value_block (n r : ℕ) (hr : r < 97) :
    value (97*n+r) = child (value n) r := by
  have hq : (97*n+r)/97 = n := by omega
  have hm : (97*n+r)%97 = r := by omega
  rw [value_eq, hq, hm]

def pre : ℕ → ℤ
  | 0 => 0
  | n+1 => pre n + value n

@[simp] theorem prefix_zero : pre 0 = 0 := rfl
@[simp] theorem prefix_succ (n : ℕ) : pre (n+1) = pre n + value n := rfl

theorem prefix_block (n r : ℕ) (hr : r ≤ 97) :
    pre (97*n+r) = pre (97*n) + blockPrefix (value n) r := by
  induction r with
  | zero =>
    obtain ⟨a, ha⟩ := value_allowed n
    have hs := block_start a
    rw [ha, hs]
    simp
  | succ r ih =>
    have ih' := ih (by omega)
    have hv := value_block n r (by omega)
    have hp := prefix_succ (97*n+r)
    have he : 97*n+(r+1) = (97*n+r)+1 := by omega
    rw [he, hp, hv]
    unfold child
    omega

theorem prefix_multiple (n : ℕ) :
    pre (97*n) = 510*(n:ℤ) + 36*pre n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, ha⟩ := value_allowed n
    have ht := block_total a
    have hb := prefix_block n 97 (by omega)
    have he : 97*(n+1) = 97*n+97 := by omega
    rw [he, hb, ih, ha, ht, prefix_succ]
    have hv := prefix_succ n
    omega

theorem prefix_recurrence (n r : ℕ) (hr : r ≤ 97) :
    pre (97*n+r) = 510*(n:ℤ) + 36*pre n + blockPrefix (value n) r := by
  rw [prefix_block n r hr, prefix_multiple]

theorem periodic_shift (n t : Nat) : periodic (97*n+t) = 510*(n : Int)+periodic t := by
  have hq : (97*n+t)/97 = n+t/97 := by omega
  have hm : (97*n+t)%97 = t%97 := by omega
  simp only [periodic, hq, hm]
  omega

theorem periodic_defect (i h : Nat) :
    periodic i - 2*periodic (i+h)+periodic (i+2*h) =
      periodic (i%97)-2*periodic (i%97+h%97)+periodic (i%97+2*(h%97)) := by
  have p0 := periodic_shift (i/97) (i%97)
  have p1 := periodic_shift (i/97+h/97) (i%97+h%97)
  have p2 := periodic_shift (i/97+2*(h/97)) (i%97+2*(h%97))
  have e0 : 97*(i/97)+i%97 = i := by omega
  have e1 : 97*(i/97+h/97)+(i%97+h%97) = i+h := by omega
  have e2 : 97*(i/97+2*(h/97))+(i%97+2*(h%97)) = i+2*h := by omega
  rw [e0] at p0
  rw [e1] at p1
  rw [e2] at p2
  omega

theorem prefix_phase (n : Nat) : (pre n-periodic n)%12=0 := by
  let q := n/97
  let r := n%97
  have hr : r < 97 := Nat.mod_lt _ (by decide)
  have hn : 97*q+r = n := by dsimp [q,r]; omega
  have hp := prefix_recurrence q r (by omega)
  rw [hn] at hp
  unfold blockPrefix at hp
  unfold periodic
  dsimp [q,r] at hp
  omega

def defect (i h : Nat) : Int := pre i - 2*pre (i+h) + pre (i+2*h)

theorem value_range (n : Nat) : 0 ≤ value n ∧ value n ≤ 26 := by
  obtain ⟨j,hj⟩ := value_allowed n
  rw [hj]
  exact bounded j
theorem minimum_descent (D t x y z : ℤ)
    (ht : t%3 ≠ 0 ∨ t = 0 ∨ t = 78)
    (hx : 0 ≤ x ∧ x ≤ 26) (hy : 0 ≤ y ∧ y ≤ 26) (hz : 0 ≤ z ∧ z ≤ 26)
    (he : 3*D + min t (3*x) - 2*min t (3*y) + min t (3*z) = 0) :
    D = 0 ∨ D+x-2*y+z = 0 := by
  simp only [Int.min_def] at he
  split at he <;> split at he <;> split at he <;> omega

private theorem phase_0 : ∀ h : Fin 96, (periodic 0 - 2*periodic (0+h.val+1)+periodic (0+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_1 : ∀ h : Fin 96, (periodic 1 - 2*periodic (1+h.val+1)+periodic (1+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_2 : ∀ h : Fin 96, (periodic 2 - 2*periodic (2+h.val+1)+periodic (2+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_3 : ∀ h : Fin 96, (periodic 3 - 2*periodic (3+h.val+1)+periodic (3+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_4 : ∀ h : Fin 96, (periodic 4 - 2*periodic (4+h.val+1)+periodic (4+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_5 : ∀ h : Fin 96, (periodic 5 - 2*periodic (5+h.val+1)+periodic (5+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_6 : ∀ h : Fin 96, (periodic 6 - 2*periodic (6+h.val+1)+periodic (6+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_7 : ∀ h : Fin 96, (periodic 7 - 2*periodic (7+h.val+1)+periodic (7+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_8 : ∀ h : Fin 96, (periodic 8 - 2*periodic (8+h.val+1)+periodic (8+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_9 : ∀ h : Fin 96, (periodic 9 - 2*periodic (9+h.val+1)+periodic (9+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_10 : ∀ h : Fin 96, (periodic 10 - 2*periodic (10+h.val+1)+periodic (10+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_11 : ∀ h : Fin 96, (periodic 11 - 2*periodic (11+h.val+1)+periodic (11+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_12 : ∀ h : Fin 96, (periodic 12 - 2*periodic (12+h.val+1)+periodic (12+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_13 : ∀ h : Fin 96, (periodic 13 - 2*periodic (13+h.val+1)+periodic (13+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_14 : ∀ h : Fin 96, (periodic 14 - 2*periodic (14+h.val+1)+periodic (14+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_15 : ∀ h : Fin 96, (periodic 15 - 2*periodic (15+h.val+1)+periodic (15+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_16 : ∀ h : Fin 96, (periodic 16 - 2*periodic (16+h.val+1)+periodic (16+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_17 : ∀ h : Fin 96, (periodic 17 - 2*periodic (17+h.val+1)+periodic (17+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_18 : ∀ h : Fin 96, (periodic 18 - 2*periodic (18+h.val+1)+periodic (18+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_19 : ∀ h : Fin 96, (periodic 19 - 2*periodic (19+h.val+1)+periodic (19+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_20 : ∀ h : Fin 96, (periodic 20 - 2*periodic (20+h.val+1)+periodic (20+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_21 : ∀ h : Fin 96, (periodic 21 - 2*periodic (21+h.val+1)+periodic (21+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_22 : ∀ h : Fin 96, (periodic 22 - 2*periodic (22+h.val+1)+periodic (22+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_23 : ∀ h : Fin 96, (periodic 23 - 2*periodic (23+h.val+1)+periodic (23+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_24 : ∀ h : Fin 96, (periodic 24 - 2*periodic (24+h.val+1)+periodic (24+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_25 : ∀ h : Fin 96, (periodic 25 - 2*periodic (25+h.val+1)+periodic (25+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_26 : ∀ h : Fin 96, (periodic 26 - 2*periodic (26+h.val+1)+periodic (26+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_27 : ∀ h : Fin 96, (periodic 27 - 2*periodic (27+h.val+1)+periodic (27+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_28 : ∀ h : Fin 96, (periodic 28 - 2*periodic (28+h.val+1)+periodic (28+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_29 : ∀ h : Fin 96, (periodic 29 - 2*periodic (29+h.val+1)+periodic (29+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_30 : ∀ h : Fin 96, (periodic 30 - 2*periodic (30+h.val+1)+periodic (30+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_31 : ∀ h : Fin 96, (periodic 31 - 2*periodic (31+h.val+1)+periodic (31+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_32 : ∀ h : Fin 96, (periodic 32 - 2*periodic (32+h.val+1)+periodic (32+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_33 : ∀ h : Fin 96, (periodic 33 - 2*periodic (33+h.val+1)+periodic (33+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_34 : ∀ h : Fin 96, (periodic 34 - 2*periodic (34+h.val+1)+periodic (34+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_35 : ∀ h : Fin 96, (periodic 35 - 2*periodic (35+h.val+1)+periodic (35+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_36 : ∀ h : Fin 96, (periodic 36 - 2*periodic (36+h.val+1)+periodic (36+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_37 : ∀ h : Fin 96, (periodic 37 - 2*periodic (37+h.val+1)+periodic (37+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_38 : ∀ h : Fin 96, (periodic 38 - 2*periodic (38+h.val+1)+periodic (38+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_39 : ∀ h : Fin 96, (periodic 39 - 2*periodic (39+h.val+1)+periodic (39+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_40 : ∀ h : Fin 96, (periodic 40 - 2*periodic (40+h.val+1)+periodic (40+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_41 : ∀ h : Fin 96, (periodic 41 - 2*periodic (41+h.val+1)+periodic (41+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_42 : ∀ h : Fin 96, (periodic 42 - 2*periodic (42+h.val+1)+periodic (42+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_43 : ∀ h : Fin 96, (periodic 43 - 2*periodic (43+h.val+1)+periodic (43+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_44 : ∀ h : Fin 96, (periodic 44 - 2*periodic (44+h.val+1)+periodic (44+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_45 : ∀ h : Fin 96, (periodic 45 - 2*periodic (45+h.val+1)+periodic (45+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_46 : ∀ h : Fin 96, (periodic 46 - 2*periodic (46+h.val+1)+periodic (46+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_47 : ∀ h : Fin 96, (periodic 47 - 2*periodic (47+h.val+1)+periodic (47+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_48 : ∀ h : Fin 96, (periodic 48 - 2*periodic (48+h.val+1)+periodic (48+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_49 : ∀ h : Fin 96, (periodic 49 - 2*periodic (49+h.val+1)+periodic (49+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_50 : ∀ h : Fin 96, (periodic 50 - 2*periodic (50+h.val+1)+periodic (50+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_51 : ∀ h : Fin 96, (periodic 51 - 2*periodic (51+h.val+1)+periodic (51+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_52 : ∀ h : Fin 96, (periodic 52 - 2*periodic (52+h.val+1)+periodic (52+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_53 : ∀ h : Fin 96, (periodic 53 - 2*periodic (53+h.val+1)+periodic (53+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_54 : ∀ h : Fin 96, (periodic 54 - 2*periodic (54+h.val+1)+periodic (54+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_55 : ∀ h : Fin 96, (periodic 55 - 2*periodic (55+h.val+1)+periodic (55+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_56 : ∀ h : Fin 96, (periodic 56 - 2*periodic (56+h.val+1)+periodic (56+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_57 : ∀ h : Fin 96, (periodic 57 - 2*periodic (57+h.val+1)+periodic (57+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_58 : ∀ h : Fin 96, (periodic 58 - 2*periodic (58+h.val+1)+periodic (58+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_59 : ∀ h : Fin 96, (periodic 59 - 2*periodic (59+h.val+1)+periodic (59+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_60 : ∀ h : Fin 96, (periodic 60 - 2*periodic (60+h.val+1)+periodic (60+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_61 : ∀ h : Fin 96, (periodic 61 - 2*periodic (61+h.val+1)+periodic (61+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_62 : ∀ h : Fin 96, (periodic 62 - 2*periodic (62+h.val+1)+periodic (62+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_63 : ∀ h : Fin 96, (periodic 63 - 2*periodic (63+h.val+1)+periodic (63+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_64 : ∀ h : Fin 96, (periodic 64 - 2*periodic (64+h.val+1)+periodic (64+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_65 : ∀ h : Fin 96, (periodic 65 - 2*periodic (65+h.val+1)+periodic (65+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_66 : ∀ h : Fin 96, (periodic 66 - 2*periodic (66+h.val+1)+periodic (66+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_67 : ∀ h : Fin 96, (periodic 67 - 2*periodic (67+h.val+1)+periodic (67+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_68 : ∀ h : Fin 96, (periodic 68 - 2*periodic (68+h.val+1)+periodic (68+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_69 : ∀ h : Fin 96, (periodic 69 - 2*periodic (69+h.val+1)+periodic (69+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_70 : ∀ h : Fin 96, (periodic 70 - 2*periodic (70+h.val+1)+periodic (70+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_71 : ∀ h : Fin 96, (periodic 71 - 2*periodic (71+h.val+1)+periodic (71+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_72 : ∀ h : Fin 96, (periodic 72 - 2*periodic (72+h.val+1)+periodic (72+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_73 : ∀ h : Fin 96, (periodic 73 - 2*periodic (73+h.val+1)+periodic (73+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_74 : ∀ h : Fin 96, (periodic 74 - 2*periodic (74+h.val+1)+periodic (74+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_75 : ∀ h : Fin 96, (periodic 75 - 2*periodic (75+h.val+1)+periodic (75+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_76 : ∀ h : Fin 96, (periodic 76 - 2*periodic (76+h.val+1)+periodic (76+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_77 : ∀ h : Fin 96, (periodic 77 - 2*periodic (77+h.val+1)+periodic (77+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_78 : ∀ h : Fin 96, (periodic 78 - 2*periodic (78+h.val+1)+periodic (78+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_79 : ∀ h : Fin 96, (periodic 79 - 2*periodic (79+h.val+1)+periodic (79+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_80 : ∀ h : Fin 96, (periodic 80 - 2*periodic (80+h.val+1)+periodic (80+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_81 : ∀ h : Fin 96, (periodic 81 - 2*periodic (81+h.val+1)+periodic (81+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_82 : ∀ h : Fin 96, (periodic 82 - 2*periodic (82+h.val+1)+periodic (82+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_83 : ∀ h : Fin 96, (periodic 83 - 2*periodic (83+h.val+1)+periodic (83+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_84 : ∀ h : Fin 96, (periodic 84 - 2*periodic (84+h.val+1)+periodic (84+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_85 : ∀ h : Fin 96, (periodic 85 - 2*periodic (85+h.val+1)+periodic (85+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_86 : ∀ h : Fin 96, (periodic 86 - 2*periodic (86+h.val+1)+periodic (86+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_87 : ∀ h : Fin 96, (periodic 87 - 2*periodic (87+h.val+1)+periodic (87+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_88 : ∀ h : Fin 96, (periodic 88 - 2*periodic (88+h.val+1)+periodic (88+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_89 : ∀ h : Fin 96, (periodic 89 - 2*periodic (89+h.val+1)+periodic (89+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_90 : ∀ h : Fin 96, (periodic 90 - 2*periodic (90+h.val+1)+periodic (90+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_91 : ∀ h : Fin 96, (periodic 91 - 2*periodic (91+h.val+1)+periodic (91+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_92 : ∀ h : Fin 96, (periodic 92 - 2*periodic (92+h.val+1)+periodic (92+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_93 : ∀ h : Fin 96, (periodic 93 - 2*periodic (93+h.val+1)+periodic (93+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_94 : ∀ h : Fin 96, (periodic 94 - 2*periodic (94+h.val+1)+periodic (94+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_95 : ∀ h : Fin 96, (periodic 95 - 2*periodic (95+h.val+1)+periodic (95+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
private theorem phase_96 : ∀ h : Fin 96, (periodic 96 - 2*periodic (96+h.val+1)+periodic (96+2*(h.val+1))) %12 ≠ 0 := by decide +kernel
theorem phase_separates : ∀ i : Fin 97, ∀ h : Fin 96,
    (periodic i.val-2*periodic (i.val+h.val+1)+periodic (i.val+2*(h.val+1)))%12 ≠ 0 := by
  intro ⟨i,hi⟩
  match i with
  | 0 => exact phase_0
  | 1 => exact phase_1
  | 2 => exact phase_2
  | 3 => exact phase_3
  | 4 => exact phase_4
  | 5 => exact phase_5
  | 6 => exact phase_6
  | 7 => exact phase_7
  | 8 => exact phase_8
  | 9 => exact phase_9
  | 10 => exact phase_10
  | 11 => exact phase_11
  | 12 => exact phase_12
  | 13 => exact phase_13
  | 14 => exact phase_14
  | 15 => exact phase_15
  | 16 => exact phase_16
  | 17 => exact phase_17
  | 18 => exact phase_18
  | 19 => exact phase_19
  | 20 => exact phase_20
  | 21 => exact phase_21
  | 22 => exact phase_22
  | 23 => exact phase_23
  | 24 => exact phase_24
  | 25 => exact phase_25
  | 26 => exact phase_26
  | 27 => exact phase_27
  | 28 => exact phase_28
  | 29 => exact phase_29
  | 30 => exact phase_30
  | 31 => exact phase_31
  | 32 => exact phase_32
  | 33 => exact phase_33
  | 34 => exact phase_34
  | 35 => exact phase_35
  | 36 => exact phase_36
  | 37 => exact phase_37
  | 38 => exact phase_38
  | 39 => exact phase_39
  | 40 => exact phase_40
  | 41 => exact phase_41
  | 42 => exact phase_42
  | 43 => exact phase_43
  | 44 => exact phase_44
  | 45 => exact phase_45
  | 46 => exact phase_46
  | 47 => exact phase_47
  | 48 => exact phase_48
  | 49 => exact phase_49
  | 50 => exact phase_50
  | 51 => exact phase_51
  | 52 => exact phase_52
  | 53 => exact phase_53
  | 54 => exact phase_54
  | 55 => exact phase_55
  | 56 => exact phase_56
  | 57 => exact phase_57
  | 58 => exact phase_58
  | 59 => exact phase_59
  | 60 => exact phase_60
  | 61 => exact phase_61
  | 62 => exact phase_62
  | 63 => exact phase_63
  | 64 => exact phase_64
  | 65 => exact phase_65
  | 66 => exact phase_66
  | 67 => exact phase_67
  | 68 => exact phase_68
  | 69 => exact phase_69
  | 70 => exact phase_70
  | 71 => exact phase_71
  | 72 => exact phase_72
  | 73 => exact phase_73
  | 74 => exact phase_74
  | 75 => exact phase_75
  | 76 => exact phase_76
  | 77 => exact phase_77
  | 78 => exact phase_78
  | 79 => exact phase_79
  | 80 => exact phase_80
  | 81 => exact phase_81
  | 82 => exact phase_82
  | 83 => exact phase_83
  | 84 => exact phase_84
  | 85 => exact phase_85
  | 86 => exact phase_86
  | 87 => exact phase_87
  | 88 => exact phase_88
  | 89 => exact phase_89
  | 90 => exact phase_90
  | 91 => exact phase_91
  | 92 => exact phase_92
  | 93 => exact phase_93
  | 94 => exact phase_94
  | 95 => exact phase_95
  | 96 => exact phase_96
  | n+97 => omega
theorem square_divisible (i h : Nat)
    (hs : defect i h=0) : 97 ∣ h := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases hz : h%97=0
  · exact hz
  · have hi : i%97<97 := Nat.mod_lt _ (by decide)
    have hh : h%97<97 := Nat.mod_lt _ (by decide)
    have hp := phase_separates ⟨i%97,hi⟩ ⟨h%97-1,by omega⟩
    change (periodic (i%97)-2*periodic (i%97+(h%97-1)+1)+
      periodic (i%97+2*(h%97-1+1)))%12 ≠ 0 at hp
    have he : h%97-1+1 = h%97 := by omega
    rw [Nat.add_assoc, he] at hp
    have pd := periodic_defect i h
    have p0 := prefix_phase i
    have p1 := prefix_phase (i+h)
    have p2 := prefix_phase (i+2*h)
    unfold defect at hs
    omega

theorem square_descends (i h : ℕ) (hh : 0 < h) (hs : defect i h = 0) :
    ∃ j k : ℕ, 0 < k ∧ k < h ∧ defect j k = 0 := by
  obtain ⟨k, hk⟩ := square_divisible i h hs
  have hk₀ : 0 < k := by omega
  have hkh : k < h := by omega
  let n := i/97
  let r := i%97
  have hr : r < 97 := Nat.mod_lt _ (by decide)
  have e₀ : i = 97*n+r := by dsimp [n,r]; omega
  have e₁ : i+h = 97*(n+k)+r := by omega
  have e₂ : i+2*h = 97*(n+2*k)+r := by omega
  have p₀ := prefix_recurrence n r (by omega)
  have p₁ := prefix_recurrence (n+k) r (by omega)
  have p₂ := prefix_recurrence (n+2*k) r (by omega)
  rw [← e₀] at p₀
  rw [← e₁] at p₁
  rw [← e₂] at p₂
  have down : 3*defect n k +
      min thresholds[r]! (3*value n) -
      2*min thresholds[r]! (3*value (n+k)) +
      min thresholds[r]! (3*value (n+2*k)) = 0 := by
    unfold blockPrefix at p₀ p₁ p₂
    unfold defect at hs ⊢
    omega
  obtain hd | hd := minimum_descent (defect n k) thresholds[r]!
    (value n) (value (n+k)) (value (n+2*k))
    (limits ⟨r,hr⟩) (value_range _) (value_range _) (value_range _) down
  · exact ⟨n,k,hk₀,hkh,hd⟩
  · refine ⟨n+1,k,hk₀,hkh,?_⟩
    unfold defect
    rw [show n+1+k = n+k+1 by omega,
      show n+1+2*k = n+2*k+1 by omega]
    simp only [prefix_succ]
    unfold defect at hd
    omega

theorem no_square : ∀ h : ℕ, 0 < h → ∀ i : ℕ, defect i h ≠ 0 := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hh i hs
    obtain ⟨j,k,hk,hkh,hbad⟩ := square_descends i h hh hs
    exact ih k hkh hk j hbad

#print axioms value
#print axioms prefix_recurrence
#print axioms square_descends
#print axioms no_square

end SixIntegers.Source97
