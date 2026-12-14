/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Finite clopen symbolic towers obtained from a bijective dilation of the
original variable-length physical suspension.  All occurrences and all
supertile words in this construction are the native CRC ones.
-/
import LiuLiuMath.CRC.AtlasDilation
import LiuLiuMath.CRC.VTile
import LiuLiuMath.CRC.VMorph
import LiuLiuMath.CRC.VFlowCuts
import Mathlib.Topology.Constructions.SumProd

noncomputable section
set_option autoImplicit false

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open Set Function Topology

namespace Pisot79.CechBridge.PhysicalTower

section Words

variable {A : Type} (ℓ : A → ℝ)

def cutLength (w : List A) (i : ℕ) : ℝ := total ℓ (w.take i)

@[simp] theorem prefix_zero (w : List A) : cutLength ℓ w 0 = 0 := rfl

@[simp] theorem prefix_length (w : List A) : cutLength ℓ w w.length = total ℓ w := by
  simp [cutLength]

theorem prefix_cons_succ (a : A) (w : List A) (i : ℕ) :
    cutLength ℓ (a :: w) (i + 1) = ℓ a + cutLength ℓ w i := by
  simp [cutLength, total]

theorem prefix_succ (w : List A) (i : ℕ) (hi : i < w.length) :
    cutLength ℓ w (i + 1) = cutLength ℓ w i + ℓ (w[i]) := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
      cases i with
      | zero => simp [cutLength, total]
      | succ i =>
          have hi' : i < w.length := Nat.lt_of_succ_lt_succ hi
          simpa [cutLength, total, add_assoc] using
            congrArg (fun z : ℝ => ℓ a + z) (ih i hi')

theorem total_nonneg (pos : ∀ a, 0 < ℓ a) (w : List A) : 0 ≤ total ℓ w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
      change 0 ≤ ℓ a + total ℓ w
      exact add_nonneg (pos a).le ih

theorem prefix_nonneg (pos : ∀ a, 0 < ℓ a) (w : List A) (i : ℕ) :
    0 ≤ cutLength ℓ w i := total_nonneg ℓ pos (w.take i)

theorem prefix_strict (pos : ∀ a, 0 < ℓ a) (w : List A)
    {i j : ℕ} (hij : i < j) (hj : j ≤ w.length) :
    cutLength ℓ w i < cutLength ℓ w j := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
      have hj' : j < w.length := by omega
      have hs : cutLength ℓ w j < cutLength ℓ w (j + 1) := by
        rw [prefix_succ ℓ w j hj']
        exact lt_add_of_pos_right _ (pos (w[j]))
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | rfl
      · exact lt_trans (ih h (by omega)) hs
      · exact hs

theorem prefix_lt_total (pos : ∀ a, 0 < ℓ a) (w : List A)
    {i : ℕ} (hi : i < w.length) : cutLength ℓ w i < total ℓ w := by
  simpa using prefix_strict ℓ pos w hi le_rfl

theorem prefix_injective (pos : ∀ a, 0 < ℓ a) (w : List A)
    {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length)
    (h : cutLength ℓ w i = cutLength ℓ w j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((ne_of_lt (prefix_strict ℓ pos w hij hj)) h)
  · exact hij
  · exact False.elim ((ne_of_lt (prefix_strict ℓ pos w hij hi)) h.symm)

theorem split_at (w : List A) (i : ℕ) (hi : i < w.length) :
    w = w.take i ++ w[i] :: w.drop (i + 1) := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
      cases i with
      | zero => rfl
      | succ i =>
          have hi' : i < w.length := Nat.lt_of_succ_lt_succ hi
          simpa using congrArg (List.cons a) (ih i hi')

theorem locate (pos : ∀ a, 0 < ℓ a) (w : List A) {t : ℝ}
    (ht : 0 ≤ t) (hu : t < total ℓ w) :
    ∃ i : Fin w.length, cutLength ℓ w i.val ≤ t ∧
      t < cutLength ℓ w i.val + ℓ (w[i.val]) := by
  induction w generalizing t with
  | nil =>
      change t < 0 at hu
      exact False.elim (not_lt_of_ge ht hu)
  | cons a w ih =>
      by_cases ha : t < ℓ a
      · refine ⟨⟨0, by simp⟩, ?_, ?_⟩
        · simpa using ht
        · simpa using ha
      · have ht' : 0 ≤ t - ℓ a := by linarith
        have hu' : t - ℓ a < total ℓ w := by
          change t < ℓ a + total ℓ w at hu
          linarith
        obtain ⟨i, hi, hi'⟩ := ih ht' hu'
        refine ⟨⟨i.val + 1, by simpa using Nat.succ_lt_succ i.isLt⟩, ?_, ?_⟩
        · rw [prefix_cons_succ]
          linarith
        · rw [prefix_cons_succ]
          simpa only [List.getElem_cons_succ] using
            (show t < ℓ a + cutLength ℓ w i.val + ℓ (w[i.val]) by linarith)

end Words

section Physical

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}
  (hv : S.Physical v) (P : S.Dilation v)

theorem block_nonempty (n : ℕ) (a : A) : blockWord S.σ n a ≠ [] := by
  intro he
  have h := physical_block S a n
  rw [he] at h
  change 0 = S.ρ ^ n * S.ℓ a at h
  have hp : 0 < S.ρ ^ n * S.ℓ a := mul_pos (pow_pos S.positive n) (S.pos a)
  linarith

include hv

theorem exists_symbolic_inflation (n : ℕ) (x : Subshift S.σ) :
    ∃ y : Subshift S.σ, S.origin y = P.f^[n] (S.origin x) ∧
      (symbolic S.σ).Reads y (blockWord S.σ n (x.val 0)) := by
  have hr := P.iter_read n (VTile.at_zero v x)
  simp only [mul_zero] at hr
  obtain ⟨y, hy, hw⟩ := VTile.reads_lift hv hr (block_nonempty n (x.val 0))
  refine ⟨y, ?_, hw⟩
  simpa using hy.symm

def symbolicInflation (n : ℕ) (x : Subshift S.σ) : Subshift S.σ :=
  (exists_symbolic_inflation hv P n x).choose

@[simp] theorem symbolicInflation_origin (n : ℕ) (x : Subshift S.σ) :
    S.origin (symbolicInflation hv P n x) = P.f^[n] (S.origin x) :=
  (exists_symbolic_inflation hv P n x).choose_spec.1

theorem symbolicInflation_reads (n : ℕ) (x : Subshift S.σ) :
    (symbolic S.σ).Reads (symbolicInflation hv P n x)
      (blockWord S.σ n (x.val 0)) :=
  (exists_symbolic_inflation hv P n x).choose_spec.2

theorem symbolicInflation_continuous (n : ℕ) :
    Continuous (symbolicInflation hv P n) := by
  have he : Topology.IsEmbedding S.origin :=
    ((VMorph.continuous_origin S).isClosedEmbedding (VTile.origin_injective S)).isEmbedding
  apply he.continuous_iff.mpr
  have hEq : S.origin ∘ symbolicInflation hv P n = P.f^[n] ∘ S.origin :=
    funext (symbolicInflation_origin hv P n)
  rw [hEq]
  exact (P.cont.iterate n).comp (VMorph.continuous_origin S)

theorem symbolicInflation_shift (n : ℕ) (x : Subshift S.σ) :
    symbolicInflation hv P n ((symbolic S.σ).shift x) =
      (symbolic S.σ).shift^[(blockWord S.σ n (x.val 0)).length]
        (symbolicInflation hv P n x) := by
  apply VTile.origin_injective S
  rw [symbolicInflation_origin, ← VTile.step hv x, P.iter_scale,
    ← symbolicInflation_origin hv P n x]
  rw [← physical_block S (x.val 0) n]
  exact VTile.move_word hv (symbolicInflation_reads hv P n x)

theorem child_origin (n : ℕ) (x : Subshift S.σ) (i : ℕ)
    (hi : i ≤ (blockWord S.σ n (x.val 0)).length) :
    S.origin ((symbolic S.σ).shift^[i] (symbolicInflation hv P n x)) =
      v (cutLength S.ℓ (blockWord S.σ n (x.val 0)) i) (P.f^[n] (S.origin x)) := by
  let w := blockWord S.σ n (x.val 0)
  have hr := symbolicInflation_reads hv P n x
  change (symbolic S.σ).Reads (symbolicInflation hv P n x) w at hr
  rw [← List.take_append_drop i w] at hr
  have ht := (((symbolic S.σ).reads_append _ _ _).mp hr).1
  have hm := VTile.move_word hv ht
  rw [List.length_take_of_le hi] at hm
  simpa only [cutLength, symbolicInflation_origin] using hm.symm

end Physical

end Pisot79.CechBridge.PhysicalTower
