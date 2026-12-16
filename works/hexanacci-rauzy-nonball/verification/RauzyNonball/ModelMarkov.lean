import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quantitative mixing estimate for the stochastic extension of the projected companion. -/

noncomputable section
namespace RauzyNonball.Markov
open Finset
open scoped BigOperators

variable {p : ℕ}

def axis {n : ℕ} (j : Fin n) (i : Fin n) : ℝ := if i = j then 1 else 0

def transition (b : Fin (p+1) → ℝ) : Module.End ℝ (Fin (p+1) → ℝ) where
  toFun x i := Fin.cases 0 (fun j => x j.castSucc) i + x (Fin.last p) * b i
  map_add' x y := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [add_mul]
    ring
  map_smul' r x := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [mul_add, mul_assoc]

@[simp] theorem transition_zero (b x : Fin (p+1) → ℝ) :
    transition b x 0 = x (Fin.last p) * b 0 := by simp [transition]

@[simp] theorem transition_succ (b x : Fin (p+1) → ℝ) (i : Fin p) :
    transition b x i.succ = x i.castSucc + x (Fin.last p) * b i.succ := by simp [transition]

theorem transition_nonneg {b x : Fin (p+1) → ℝ} (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ x i)
    (i : Fin (p+1)) : 0 ≤ transition b x i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [transition_zero]; exact mul_nonneg (hx _) (hb _)
  · rw [transition_succ]; exact add_nonneg (hx _) (mul_nonneg (hx _) (hb _))

theorem iterate_nonneg {b x : Fin (p+1) → ℝ} (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ x i)
    (k : ℕ) (i : Fin (p+1)) : 0 ≤ (transition b ^ k) x i := by
  induction k generalizing i with
  | zero => exact hx i
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact transition_nonneg hb ih i

theorem transition_sum (b x : Fin (p+1) → ℝ) (hs : ∑ i, b i = 1) :
    ∑ i, transition b x i = ∑ i, x i := by
  change (∑ i : Fin (p+1), (Fin.cases 0 (fun j => x j.castSucc) i + x (Fin.last p) * b i)) = _
  have hshift : (∑ i : Fin (p+1), Fin.cases (motive := fun _ => ℝ) 0 (fun j => x j.castSucc) i) =
      ∑ j : Fin p, x j.castSucc := by rw [Fin.sum_univ_succ]; simp
  rw [sum_add_distrib, ← mul_sum, hs, mul_one, Fin.sum_univ_castSucc x, hshift]

theorem iterate_sum (b x : Fin (p+1) → ℝ) (hs : ∑ i, b i = 1) (k : ℕ) :
    ∑ i, (transition b ^ k) x i = ∑ i, x i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ']; exact (transition_sum b _ hs).trans ih

theorem transition_axis_castSucc (b : Fin (p+1) → ℝ) (j : Fin p) :
    transition b (axis j.castSucc) = axis j.succ := by
  have hlast : Fin.last p ≠ j.castSucc := by intro h; have e := congrArg Fin.val h; simp at e; omega
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [axis, hlast, (Fin.succ_ne_zero j).symm]

/-- The jth coordinate column reaches the last coordinate by deterministic shifts. -/
theorem iterate_axis_to_last (b : Fin (p+1) → ℝ) (j : Fin (p+1)) :
    (transition b ^ (p-j.val)) (axis j) = axis (Fin.last p) := by
  induction j using Fin.reverseInduction with
  | last => simp
  | cast j ih =>
    have e : p - j.castSucc.val = (p - j.succ.val) + 1 := by
      have := j.isLt; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [e, pow_succ, Module.End.mul_apply, transition_axis_castSucc, ih]

theorem last_lower (b x : Fin (p+1) → ℝ) (hx : ∀ i, 0 ≤ x i) :
    x (Fin.last p) * b (Fin.last p) ≤ transition b x (Fin.last p) := by
  change x (Fin.last p) * b (Fin.last p) ≤ Fin.cases (motive := fun _ => ℝ) 0 (fun j => x j.castSucc) (Fin.last p) + x (Fin.last p) * b (Fin.last p)
  have h (i : Fin (p+1)) : 0 ≤ Fin.cases (motive := fun _ => ℝ) 0 (fun j => x j.castSucc) i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [hx]
  linarith [h (Fin.last p)]

theorem last_power_lower {b : Fin (p+1) → ℝ} (hb : ∀ i, 0 ≤ b i) (k : ℕ) :
    b (Fin.last p) ^ k ≤ (transition b ^ k) (axis (Fin.last p)) (Fin.last p) := by
  induction k with
  | zero => simp [axis]
  | succ k ih =>
    rw [pow_succ' (transition b), Module.End.mul_apply, pow_succ (b (Fin.last p))]
    exact (mul_le_mul_of_nonneg_right ih (hb _)).trans
      (last_lower _ _ (iterate_nonneg hb (fun i => by simp [axis]; split <;> norm_num) k))

/-- A common atom in the last row of every column of the n-step stochastic matrix. -/
theorem column_minorization {b : Fin (p+1) → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hbl : b (Fin.last p) ≤ 1) (j : Fin (p+1)) :
    b (Fin.last p)^(p+1) ≤ (transition b ^ (p+1)) (axis j) (Fin.last p) := by
  have h : p+1 = (j.val+1) + (p-j.val) := by have := j.isLt; omega
  have hpow : transition b ^ (p+1) = transition b ^ (j.val+1) * transition b ^ (p-j.val) :=
    (congrArg (fun m : ℕ => transition b ^ m) h).trans (pow_add _ _ _)
  rw [hpow, Module.End.mul_apply, iterate_axis_to_last]
  exact (pow_le_pow_of_le_one (hb _) hbl (by have := j.isLt; omega : j.val+1 ≤ p+1)).trans
    (last_power_lower hb _)

/-- The coordinate ℓ¹ norm. -/
def massNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, |x i|

theorem massNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ massNorm x :=
  Finset.sum_nonneg fun i _ => abs_nonneg (x i)

theorem norm_le_massNorm {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ≤ massNorm x := by
  apply (pi_norm_le_iff_of_nonneg (massNorm_nonneg x)).mpr
  intro i
  exact Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem massNorm_le_norm {n : ℕ} (x : Fin n → ℝ) : massNorm x ≤ (n : ℝ) * ‖x‖ := by
  simpa [massNorm, Real.norm_eq_abs] using Pi.sum_norm_apply_le_norm x

private theorem sum_axis {n : ℕ} (x : Fin n → ℝ) : ∑ j, x j • axis j = x := by
  funext i
  simp [Finset.sum_apply, axis, mul_ite]

private theorem matrix_mass_bound {n : ℕ} (A : Module.End ℝ (Fin n → ℝ)) (v : Fin n → ℝ)
    (s : ℝ) (hv : ∀ j i, 0 ≤ A (axis j) i - v i)
    (hs : ∀ j, ∑ i, (A (axis j) i - v i) = s) (x : Fin n → ℝ)
    (cancel : (∑ j, x j) • v = 0) :
    massNorm (A x) ≤ s * massNorm x := by
  have hAx : A x = ∑ j, x j • (A (axis j) - v) := by
    conv_lhs => rw [← sum_axis x, map_sum]
    simp only [map_smul, smul_sub, sum_sub_distrib, ← Finset.sum_smul, cancel, sub_zero]
  calc
    massNorm (A x) = ∑ i, |∑ j, x j * (A (axis j) i - v i)| := by
      rw [hAx]; simp [massNorm, Finset.sum_apply]
    _ ≤ ∑ i, ∑ j, |x j * (A (axis j) i - v i)| := by
      exact sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |x j| * s := by
      rw [sum_comm]; apply sum_congr rfl; intro j _
      simp_rw [abs_mul, abs_of_nonneg (hv j _)]
      rw [← Finset.mul_sum, hs]
    _ = s * massNorm x := by rw [← sum_mul, mul_comm]; rfl

theorem iterate_nonexpansive {b : Fin (p+1) → ℝ} (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1)
    (k : ℕ) (x : Fin (p+1) → ℝ) : massNorm ((transition b ^ k) x) ≤ massNorm x := by
  have hpos j i : 0 ≤ (transition b ^ k) (axis j) i :=
    iterate_nonneg hb (fun i => by simp [axis]; split <;> norm_num) k i
  have hcols j : ∑ i, (transition b ^ k) (axis j) i = 1 := by
    rw [iterate_sum _ _ hs]; simp [axis]
  simpa using matrix_mass_bound (transition b ^ k) 0 1
    (by simpa using hpos) (by simpa using hcols) x (by simp)

/-- Strict block contraction on the entire coordinate sum-zero plane when the last weight is positive. -/
theorem block_contraction {b : Fin (p+1) → ℝ} (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1)
    (x : Fin (p+1) → ℝ) (hx : ∑ i, x i = 0) :
    massNorm ((transition b ^ (p+1)) x) ≤
      (1 - b (Fin.last p)^(p+1)) * massNorm x := by
  let θ := b (Fin.last p)^(p+1)
  have hbl : b (Fin.last p) ≤ 1 := hs ▸ Finset.single_le_sum (f := b) (fun i _ => hb i) (mem_univ _)
  apply matrix_mass_bound _ (θ • axis (Fin.last p))
  · intro j i
    by_cases hi : i = Fin.last p
    · subst i; simpa [θ, axis, sub_nonneg] using column_minorization hb hbl j
    · have h := iterate_nonneg hb (x := axis j) (fun i => by simp [axis]; split <;> norm_num) (p+1) i
      simpa [axis, hi] using h
  · intro j
    rw [sum_sub_distrib, iterate_sum _ _ hs]
    simp [axis, mul_ite, θ]
  · rw [hx, zero_smul]

#print axioms column_minorization
#print axioms block_contraction
end RauzyNonball.Markov
