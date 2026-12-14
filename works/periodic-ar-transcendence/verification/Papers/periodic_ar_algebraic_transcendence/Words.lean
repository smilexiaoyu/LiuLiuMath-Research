/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction
public import Mathlib.Logic.Function.Iterate

/-! # Left Arnoux–Rauzy substitutions and their rightmost-first product -/

namespace Papers.periodic_ar_algebraic_transcendence

public section

variable {A : Type*} [DecidableEq A]

/-- Letter images of the elementary substitution. Its action on words is `List.flatMap`. -/
@[expose] def L (c i : A) : List A := if i = c then [c] else [c, i]

/-- The leftmost substitution is applied to the result of the entire tail. -/
@[expose] def morphism : List A → List A → List A
  | [], w => w
  | c :: p, w => (morphism p w).flatMap (L c)

@[simp] theorem morphism_nil (p : List A) : morphism p [] = [] := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [morphism, ih]

theorem morphism_append (p X Y : List A) :
    morphism p (X ++ Y) = morphism p X ++ morphism p Y := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [morphism, ih, List.flatMap_append]; rfl

theorem morphism_comp (p q w : List A) :
    morphism (p ++ q) w = morphism p (morphism q w) := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [List.cons_append, morphism, ih]; rfl

theorem morphism_snoc (p : List A) (c i : A) :
    morphism (p ++ [c]) [i] = morphism p (L c i) := by
  rw [morphism_comp]
  simp [morphism]

theorem iterate_append (p : List A) (h : ℕ) (X Y : List A) :
    (morphism p)^[h] (X ++ Y) = (morphism p)^[h] X ++ (morphism p)^[h] Y := by
  induction h generalizing X Y with
  | zero => rfl
  | succ h ih => simp only [Function.iterate_succ_apply, morphism_append, ih]

/-- The period repeated `h` times as a single directive. -/
@[expose] def repeatPeriod (p : List A) : ℕ → List A
  | 0 => []
  | h + 1 => repeatPeriod p h ++ p

theorem morphism_repeatPeriod (p : List A) (h : ℕ) (w : List A) :
    morphism (repeatPeriod p h) w = (morphism p)^[h] w := by
  induction h generalizing w with
  | zero => rfl
  | succ h ih => rw [repeatPeriod, morphism_comp, ih, Function.iterate_succ_apply]

theorem mem_morphism (p : List A) {w : List A} {b : A} (hb : b ∈ w) :
    b ∈ morphism p w := by
  induction p with
  | nil => exact hb
  | cons c p ih =>
    rw [morphism]
    exact List.mem_flatMap.mpr ⟨b, ih, by by_cases h : b = c <;> simp [L, h]⟩

theorem morphism_length_pos (p : List A) {w : List A} (hw : 0 < w.length) :
    0 < (morphism p w).length := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hw)
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem (mem_morphism p hb))

theorem iterate_length_pos (p : List A) (h : ℕ) {w : List A} (hw : 0 < w.length) :
    0 < ((morphism p)^[h] w).length := by
  rw [← morphism_repeatPeriod]
  exact morphism_length_pos _ hw

/-- Every directive letter occurs in every nonempty word image. -/
theorem mem_morphism_of_mem_directive {p w : List A} {b : A}
    (hb : b ∈ p) (hw : 0 < w.length) : b ∈ morphism p w := by
  induction p with
  | nil => simp at hb
  | cons c p ih =>
    rcases List.mem_cons.mp hb with rfl | h
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _
        (List.length_pos_iff.mp (morphism_length_pos p hw))
      rw [morphism]
      exact List.mem_flatMap.mpr ⟨i, hi, by unfold L; split <;> simp⟩
    · rw [show c :: p = [c] ++ p from rfl, morphism_comp]
      exact mem_morphism _ (ih h)

theorem morphism_begins (a : A) (p : List A) {w : List A} (hw : 0 < w.length) :
    ∃ v, morphism (a :: p) w = a :: v := by
  rw [morphism]
  have hp := morphism_length_pos p hw
  cases he : morphism p w with
  | nil => simp [he] at hp
  | cons b v =>
    rw [List.flatMap_cons, L]
    split <;> simp


/-- The word action agrees with the extension of the singleton images by
`flatMap`, the formula for `applyWord` in the pinned Basic file. -/
theorem morphism_eq_flatMap (p w : List A) :
    morphism p w = w.flatMap (fun i => morphism p [i]) := by
  induction w with
  | nil => exact morphism_nil p
  | cons i w ih =>
    rw [List.flatMap_cons, ← ih]
    exact morphism_append p [i] w

theorem morphism_ends (p : List A) (b : A) : ∃ v, morphism p [b] = v ++ [b] := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons c p ih =>
    obtain ⟨v, e⟩ := ih
    rw [morphism, e, List.flatMap_append]
    by_cases hb : b = c
    · exact ⟨v.flatMap (L c), by simp [L, hb]⟩
    · exact ⟨v.flatMap (L c) ++ [c], by simp [L, hb]⟩

/-- Recover the last source letter from the last image letter, cancel its
whole image and repeat. This is injectivity of the substitution only. -/
theorem morphism_injective (p : List A) : Function.Injective (morphism p) := by
  intro X Y e
  induction X using List.reverseRecOn generalizing Y with
  | nil =>
    by_contra hy
    exact (List.length_pos_iff.mp (morphism_length_pos p
      (List.length_pos_iff.mpr (Ne.symm hy)))) (e.symm.trans (morphism_nil p))
  | append_singleton X i ih =>
    rcases List.eq_nil_or_concat Y with rfl | ⟨Y', j, rfl⟩
    · have h := morphism_length_pos p (w := X ++ [i]) (by simp)
      rw [e, morphism_nil] at h
      simp at h
    · rw [List.concat_eq_append, morphism_append, morphism_append] at e
      obtain ⟨l, hl⟩ := morphism_ends p i
      obtain ⟨r, hr⟩ := morphism_ends p j
      have he := e
      rw [hl, hr, ← List.append_assoc, ← List.append_assoc] at he
      have hij := (List.append_singleton_inj.mp he).2
      subst j
      rw [List.concat_eq_append, ih (List.append_cancel_right e)]

theorem iterate_injective (p : List A) (h : ℕ) : Function.Injective ((morphism p)^[h]) :=
  (morphism_injective p).iterate h

end

end Papers.periodic_ar_algebraic_transcendence
