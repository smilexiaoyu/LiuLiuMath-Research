import RauzyNonball.Model
import RauzyNonball.ModelMarkov
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Geometric decay in the original quotient and absolute convergence for all binary streams. -/

noncomputable section
namespace RauzyNonball
open Finset Set Filter
open scoped BigOperators Topology

theorem H_eq_transition {p : ℕ} (x : Plane (p+1)) :
    (H (p+1) x).val = Markov.transition (perronVector (p+1)) x.val := by
  have hs := plane_sum x
  have hdrop : (∑ i : Fin p, x.val i.castSucc) = -x.val (Fin.last p) := by
    rw [Fin.sum_univ_castSucc] at hs; linarith
  have hsum : (∑ i, companion x.val i) = -x.val (Fin.last p) := by
    rw [Fin.sum_univ_succ]; simp [hs, hdrop]
  funext i
  rw [H_apply, project_val]
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [hs, hsum]

theorem H_pow_eq_transition {p : ℕ} (k : ℕ) (x : Plane (p+1)) :
    ((H (p+1) ^ k) x).val = (Markov.transition (perronVector (p+1)) ^ k) x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, Module.End.mul_apply,
      H_eq_transition, ih]

private theorem geometric_of_block (u : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (r A : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1) (hA : 0 ≤ A)
    (hfirst : ∀ k < n, u k ≤ A) (hstep : ∀ k, u (n+k) ≤ r^n * u k) :
    ∀ k, u k ≤ (A / r^n) * r^k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < n
    · calc
        u k ≤ A := hfirst _ hk
        _ = A / r^n * r^n := (div_mul_cancel₀ A (pow_ne_zero _ hr.ne')).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr' hk.le)
          (div_nonneg hA (pow_nonneg hr.le _))
    · have he : n + (k-n) = k := by omega
      calc
        u k ≤ r^n * u (k-n) := by simpa only [he] using hstep (k-n)
        _ ≤ r^n * (A / r^n * r^(k-n)) := mul_le_mul_of_nonneg_left (ih _ (by omega))
          (pow_nonneg hr.le _)
        _ = A / r^n * r^(n+(k-n)) := by rw [pow_add]; ring
        _ = _ := by rw [he]

/-- A single geometric envelope in the induced ambient sup operator norm, uniform over the plane. -/
theorem H_geometric_bound {n : ℕ} (hn : 0 < n) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ k : ℕ, ‖H n ^ k‖ ≤ C*r^k := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let b := perronVector (p+1)
  let θ := b (Fin.last p) ^ (p+1)
  have hb (i : Fin (p+1)) : 0 < b i := perronVector_pos i
  have hs : ∑ i, b i = 1 := sum_perronVector (by omega)
  have hb1 : b (Fin.last p) ≤ 1 :=
    (Finset.single_le_sum (f := b) (fun i _ => (hb i).le) (mem_univ (Fin.last p))).trans_eq hs
  have hθ : 0 < θ := pow_pos (hb _) _
  have hθ1 : θ ≤ 1 := pow_le_one₀ (hb _).le hb1
  let q := 1-θ/2
  let r := q ^ (((p+1 : ℕ) : ℝ)⁻¹)
  have hq : 0 < q := by dsimp [q]; linarith
  have hq' : q < 1 := by dsimp [q]; linarith
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  have hr' : r < 1 := Real.rpow_lt_one hq.le hq' (by positivity)
  have hrpow : r ^ (p+1) = q := Real.rpow_inv_natCast_pow hq.le (by omega)
  refine ⟨(p+1 : ℕ) / r^(p+1), r, by positivity, hr, hr', fun k => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let u := fun k : ℕ => Markov.massNorm (((H (p+1) ^ k) x).val)
  have hf (j : ℕ) (_ : j < p+1) : u j ≤ (p+1 : ℕ)*‖x‖ := by
    dsimp only [u]
    rw [H_pow_eq_transition]
    exact (Markov.iterate_nonexpansive (fun i => (hb i).le) hs j x.val).trans
      (Markov.massNorm_le_norm x.val)
  have hstep (j : ℕ) : u (p+1+j) ≤ r^(p+1)*u j := by
    let y := (H (p+1) ^ j) x
    have h := Markov.block_contraction (fun i => (hb i).le) hs y.val (plane_sum y)
    change Markov.massNorm (((H (p+1) ^ (p+1+j)) x).val) ≤ r^(p+1)*Markov.massNorm y.val
    rw [pow_add, mul_apply_eq_comp, H_pow_eq_transition, hrpow]
    exact h.trans (mul_le_mul_of_nonneg_right (by change 1-θ ≤ 1-θ/2; linarith)
      (Markov.massNorm_nonneg _))
  have h := geometric_of_block u (p+1) (by omega) r _ hr hr'.le (by positivity) hf hstep k
  calc
    ‖(H (p+1)^k) x‖ ≤ u k := Markov.norm_le_massNorm _
    _ ≤ _ := h.trans_eq (by ring)

theorem summable_norm_H_pow {n : ℕ} (hn : 0 < n) :
    Summable (fun k : ℕ => ‖H n ^ k‖) := by
  obtain ⟨C,r,_,hr,hr',h⟩ := H_geometric_bound hn
  exact Summable.of_nonneg_of_le (fun k => (H n ^ k).opNorm_nonneg) h
    ((summable_geometric_of_lt_one hr.le hr').mul_left C)

theorem tendsto_H_pow {n : ℕ} (hn : 0 < n) : Tendsto (fun k : ℕ => H n ^ k) atTop (𝓝 0) :=
  (tendsto_zero_iff_norm_tendsto_zero (f := fun k : ℕ => H n ^ k)).mpr
    (summable_norm_H_pow hn).tendsto_atTop_zero

theorem summable_norm_orbit {n : ℕ} (hn : 0 < n) (x : Plane n) :
    Summable (fun k : ℕ => ‖(H n ^ k) x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => (H n ^ k).le_opNorm x)
    ((summable_norm_H_pow hn).mul_right ‖x‖)

theorem norm_digitTerm_le (n : ℕ) (a : ℕ → Bool) (k : ℕ) :
    ‖digitTerm n a k‖ ≤ ‖(H n ^ k) (digitPoint n)‖ := by
  cases ha : a k <;> simp [digitTerm, ha]

theorem summable_norm_digitTerm {n : ℕ} (hn : 0 < n) (a : ℕ → Bool) :
    Summable (fun k => ‖digitTerm n a k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_digitTerm_le n a)
    (summable_norm_orbit hn _)

theorem hasSum_address {n : ℕ} (hn : 0 < n) (a : ℕ → Bool) :
    HasSum (digitTerm n a) (address n a) := (summable_norm_digitTerm hn a).of_norm.hasSum

#print axioms H_eq_transition
#print axioms H_geometric_bound
#print axioms summable_norm_H_pow
#print axioms tendsto_H_pow
#print axioms hasSum_address
end RauzyNonball
