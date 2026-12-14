/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Invariant
public import Papers.periodic_ar_algebraic_transcendence.Words

/-!
# Noncancellation for every finite directive and every iterate

The proof uses right composition on letter images. There is no covering
hypothesis here, and the surviving letter may depend on the level and base.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence

public section

variable {A B : Type*}

/-- Two different values suffice. This imposes no other conditions on the fibers. -/
@[expose] def Nonconstant (f : A → B) : Prop := ∃ i j, f i ≠ f j

theorem Nonconstant.exists_ne_at {f : A → B} (hf : Nonconstant f) (a : A) :
    ∃ b, b ≠ a ∧ f a ≠ f b := by
  obtain ⟨i, j, hij⟩ := hf
  have h : ∃ b, f a ≠ f b := by
    by_cases hai : f a = f i
    · exact ⟨j, hai.symm ▸ hij⟩
    · exact ⟨i, hai⟩
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun e => hb (congrArg f e.symm), hb⟩

variable {d : A → ℤ} {t : ℂ}

theorem nonconstant_singletons (ht : ‖t‖ < 1) (hd : Nonconstant d) :
    Nonconstant (fun i => Z d t [i]) := by
  obtain ⟨i, j, hij⟩ := hd
  have h1 : 1 - t ≠ 0 := by simpa using denominator_ne_zero ht Nat.one_pos
  refine ⟨i, j, fun e => hij ?_⟩
  have he : (d i : ℂ) / (1 - t) = (d j : ℂ) / (1 - t) := by
    simpa [Z, P] using e
  exact Int.cast_injective ((div_left_inj₀ h1).mp he)

variable [DecidableEq A]

/-- Compose the morphism with letter images `W` on the right by `L c`. -/
@[expose] def rightCompose (W : A → List A) (c i : A) : List A := (L c i).flatMap W

theorem rightCompose_self (W : A → List A) (c : A) : rightCompose W c c = W c := by
  simp [rightCompose, L]

theorem rightCompose_ne (W : A → List A) {c i : A} (hi : i ≠ c) :
    rightCompose W c i = W c ++ W i := by
  simp [rightCompose, L, hi]

theorem Z_rightCompose_sub (d : A → ℤ) (ht : ‖t‖ < 1)
    {W : A → List A} (hW : ∀ i, 0 < (W i).length) {c i : A} (hi : i ≠ c) :
    Z d t (rightCompose W c i) - Z d t (rightCompose W c c) =
      t ^ (W c).length * (1 - t ^ (W i).length) /
        (1 - t ^ ((W c).length + (W i).length)) * (Z d t (W i) - Z d t (W c)) := by
  rw [rightCompose_self, rightCompose_ne W hi]
  exact Z_append_sub d ht (hW c) (hW i)

theorem nonconstant_rightCompose (ht : ‖t‖ < 1) (ht0 : t ≠ 0)
    {W : A → List A} (hW : ∀ i, 0 < (W i).length)
    (h : Nonconstant (fun i => Z d t (W i))) (c : A) :
    Nonconstant (fun i => Z d t (rightCompose W c i)) := by
  obtain ⟨i, hi, hci⟩ := h.exists_ne_at c
  refine ⟨i, c, sub_ne_zero.mp ?_⟩
  rw [Z_rightCompose_sub d ht hW hi]
  exact mul_ne_zero (multiplier_ne_zero ht ht0 _ (hW i)) (sub_ne_zero.mpr (Ne.symm hci))

theorem morphism_snoc_family (p : List A) (c : A) :
    (fun i => morphism (p ++ [c]) [i]) = rightCompose (fun i => morphism p [i]) c := by
  funext i
  rw [morphism_snoc]
  by_cases hi : i = c
  · subst i
    rw [rightCompose_self]
    simp [L]
  · rw [rightCompose_ne _ hi, L, ite_eq_right hi]
    exact morphism_append p [c] [i]

theorem nonconstant_directive (ht : ‖t‖ < 1) (ht0 : t ≠ 0) (hd : Nonconstant d)
    (p : List A) : Nonconstant (fun i => Z d t (morphism p [i])) := by
  induction p using List.reverseRecOn with
  | nil => exact nonconstant_singletons ht hd
  | append_singleton p c ih =>
    have e := congrFun (morphism_snoc_family p c)
    simp only [e]
    exact nonconstant_rightCompose ht ht0 (fun i => morphism_length_pos p
      (w := [i]) Nat.one_pos) ih c

theorem nonconstant_iterate (ht : ‖t‖ < 1) (ht0 : t ≠ 0) (hd : Nonconstant d)
    (p : List A) (h : ℕ) : Nonconstant (fun i => Z d t ((morphism p)^[h] [i])) := by
  simpa only [morphism_repeatPeriod] using
    nonconstant_directive ht ht0 hd (repeatPeriod p h)

/-- Corollary 4.2, with an arbitrary distinguished letter and an arbitrary period. -/
theorem seed_ne_zero (ht : ‖t‖ < 1) (ht0 : t ≠ 0) (hd : Nonconstant d)
    (p : List A) (a : A) (h : ℕ) :
    ∃ b, b ≠ a ∧ P d t ((morphism p)^[h] [a, b]) - P d t ((morphism p)^[h] [b, a]) ≠ 0 := by
  obtain ⟨b, hb, hab⟩ := (nonconstant_iterate ht ht0 hd p h).exists_ne_at a
  have ha' := iterate_length_pos p h (w := [a]) Nat.one_pos
  have hb' := iterate_length_pos p h (w := [b]) Nat.one_pos
  refine ⟨b, hb, ?_⟩
  rw [show [a, b] = [a] ++ [b] from rfl, show [b, a] = [b] ++ [a] from rfl,
    iterate_append, iterate_append, P_commutator d ht ha' hb']
  exact mul_ne_zero (mul_ne_zero (denominator_ne_zero ht ha') (denominator_ne_zero ht hb'))
    (sub_ne_zero.mpr hab)

end

end Papers.periodic_ar_algebraic_transcendence
