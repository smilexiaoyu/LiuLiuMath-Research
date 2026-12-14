/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Actual finite substitution and group certificates for the S3 construction.
This module does not identify a cochain complex with Cech cohomology.
-/
import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Rule

inductive Letter where
  | A
  | B
  deriving DecidableEq, Repr

open Letter

instance : Fintype Letter where
  elems := {A, B}
  complete i := by cases i <;> simp

def tau : Letter → List Letter
  | A => [B, A, A]
  | B => [B, A]

def iterate : ℕ → Letter → List Letter
  | 0, i => [i]
  | n + 1, i => (iterate n i).flatMap tau

def word (i : Letter) : List Letter := iterate 3 i

theorem word_A_exact : word A =
    [B,A,B,A,A,B,A,B,A,A,B,A,A,B,A,B,A,A,B,A,A] := by
  rfl

theorem word_B_exact : word B =
    [B,A,B,A,A,B,A,B,A,A,B,A,A] := by
  rfl

theorem word_A_length : (word A).length = 21 := by rfl
theorem word_B_length : (word B).length = 13 := by rfl

theorem word_nonempty (i : Letter) : word i ≠ [] := by
  cases i <;> decide

theorem word_begins_B (i : Letter) : (word i).head? = some B := by
  cases i <;> rfl

theorem word_ends_A (i : Letter) : (word i).getLast? = some A := by
  cases i <;> rfl

abbrev G := Equiv.Perm (Fin 3)

def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2

def colour : Letter → G
  | A => a
  | B => b

def evalWord (w : List Letter) : G := (w.map colour).prod

theorem a_sq : a * a = 1 := by
  exact Equiv.swap_mul_self 0 1

theorem b_sq : b * b = 1 := by
  exact Equiv.swap_mul_self 1 2

theorem ab_at_zero : (a * b) (0 : Fin 3) = 1 := by decide
theorem ba_at_zero : (b * a) (0 : Fin 3) = 2 := by decide

theorem a_b_noncommute : a * b ≠ b * a := by
  intro h
  have h0 := congrArg (fun p : G => p (0 : Fin 3)) h
  rw [ab_at_zero, ba_at_zero] at h0
  exact (by decide : (1 : Fin 3) ≠ 2) h0

theorem group_card : Fintype.card G = 6 := by decide

theorem eval_word_A : evalWord (word A) = a := by decide
theorem eval_word_B : evalWord (word B) = b := by decide

theorem eval_word (i : Letter) : evalWord (word i) = colour i := by
  cases i
  · exact eval_word_A
  · exact eval_word_B

theorem eval_append (u v : List Letter) :
    evalWord (u ++ v) = evalWord u * evalWord v := by
  simp [evalWord, List.map_append, List.prod_append]

def wordPrefix (i : Letter) (k : ℕ) : G := evalWord ((word i).take k)

theorem prefix_zero (i : Letter) : wordPrefix i 0 = 1 := by
  simp [wordPrefix, evalWord]

theorem prefix_endpoint (i : Letter) :
    wordPrefix i (word i).length = colour i := by
  simpa [wordPrefix] using eval_word i

def liftedWord (i : Letter) (g : G) : List (Letter × G) :=
  (word i).mapIdx fun k j => (j, g * wordPrefix i k)

theorem liftedWord_length (i : Letter) (g : G) :
    (liftedWord i g).length = (word i).length := by
  simp [liftedWord]

theorem lifted_endpoint (i : Letter) (g : G) :
    g * wordPrefix i (word i).length = g * colour i := by
  rw [prefix_endpoint]

theorem lifted_A_contains_all :
    ∀ i : Letter, ∀ g : G, (i, g) ∈ liftedWord A 1 := by
  decide

abbrev RectangleLabel := Letter × Letter × G

theorem rectangle_label_card : Fintype.card RectangleLabel = 24 := by decide

def relative (g h : G) : G := g⁻¹ * h

theorem relative_diagonal (k g h : G) :
    relative (k * g) (k * h) = relative g h := by
  unfold relative
  group

theorem relative_children (g h P Q : G) :
    relative (g * P) (h * Q) = P⁻¹ * relative g h * Q := by
  unfold relative
  group

theorem relative_classifies_diagonal_orbits (g h g' h' : G) :
    relative g h = relative g' h' ↔
      ∃ k : G, k * g = g' ∧ k * h = h' := by
  constructor
  · intro he
    refine ⟨g' * g⁻¹, ?_, ?_⟩
    · group
    · calc
        g' * g⁻¹ * h = g' * relative g h := by simp [relative, mul_assoc]
        _ = g' * relative g' h' := by rw [he]
        _ = h' := by simp [relative]
  · rintro ⟨k, hkg, hkh⟩
    rw [← hkg, ← hkh]
    exact (relative_diagonal k g h).symm

def rectangleChildColour (i j : Letter) (r : G) (p q : ℕ) : G :=
  (wordPrefix i p)⁻¹ * r * wordPrefix j q

theorem rectangle_child_is_actual_relative
    (i j : Letter) (g h : G) (p q : ℕ) :
    relative (g * wordPrefix i p) (h * wordPrefix j q) =
      rectangleChildColour i j (relative g h) p q := by
  exact relative_children g h (wordPrefix i p) (wordPrefix j q)

theorem left_right_square (r s t : G) :
    s⁻¹ * (r * t) = (s⁻¹ * r) * t := by
  exact (mul_assoc _ _ _).symm

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def expansion : ℝ := 9 + 4 * Real.sqrt 5
noncomputable def conjugateExpansion : ℝ := 9 - 4 * Real.sqrt 5

theorem sqrt_five_square : (Real.sqrt (5 : ℝ)) ^ 2 = 5 := by
  exact Real.sq_sqrt (by norm_num)

theorem phi_square : phi ^ 2 = phi + 1 := by
  dsimp [phi]
  nlinarith [sqrt_five_square]

theorem expansion_is_phi_six : expansion = phi ^ 6 := by
  have h : phi ^ 6 = 8 * phi + 5 := by
    linear_combination
      (phi ^ 4 + phi ^ 3 + 2 * phi ^ 2 + 3 * phi + 5) * phi_square
  rw [h]
  dsimp [expansion, phi]
  ring

theorem expansion_root : expansion ^ 2 - 18 * expansion + 1 = 0 := by
  dsimp [expansion]
  nlinarith [sqrt_five_square]

theorem expansion_conjugate_product : expansion * conjugateExpansion = 1 := by
  dsimp [expansion, conjugateExpansion]
  nlinarith [sqrt_five_square]

theorem expansion_integral_inverse : expansion * (18 - expansion) = 1 := by
  nlinarith [expansion_root]

theorem expansion_gt_one : 1 < expansion := by
  dsimp [expansion]
  nlinarith [Real.sqrt_nonneg (5 : ℝ)]

theorem conjugateExpansion_positive : 0 < conjugateExpansion := by
  dsimp [conjugateExpansion]
  have hs := Real.sqrt_nonneg (5 : ℝ)
  have hsq := sqrt_five_square
  nlinarith [sq_nonneg (Real.sqrt (5 : ℝ) - 9 / 4)]

theorem conjugateExpansion_lt_one : conjugateExpansion < 1 := by
  dsimp [conjugateExpansion]
  have hs := Real.sqrt_nonneg (5 : ℝ)
  have hsq := sqrt_five_square
  have h2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith
  linarith

#print axioms a_b_noncommute
#print axioms eval_word
#print axioms lifted_A_contains_all
#print axioms relative_classifies_diagonal_orbits
#print axioms expansion_is_phi_six
#print axioms expansion_integral_inverse
#print axioms conjugateExpansion_positive

end Pisot79.Rule
