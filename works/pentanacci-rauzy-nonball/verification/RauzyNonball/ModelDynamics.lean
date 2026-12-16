import RauzyNonball.Model

/-! Bounds for the Perron root and invertibility of the genuine induced operator. -/

noncomputable section
namespace RauzyNonball
open Finset
open scoped BigOperators

private theorem half_rootSum (n : ℕ) :
    rootSum n (1/2) = 1-(1/2 : ℝ)^n := by
  induction n with
  | zero => simp [rootSum]
  | succ n ih =>
    have h : rootSum (n+1) (1/2) = rootSum n (1/2) + (1/2:ℝ)^(n+1) := by
      unfold rootSum
      rw [Fin.sum_univ_castSucc]; simp
    rw [h, ih, pow_succ]
    ring

theorem half_lt_rho {n : ℕ} (hn : 0 < n) : 1/2 < rho n := by
  by_contra! h
  have hle := (rootSum_strictMonoOn hn).monotoneOn (rho_spec hn).1.le
    (show (1/2:ℝ) ∈ Set.Ici 0 by norm_num) h
  rw [(rho_spec hn).2, half_rootSum] at hle
  linarith [show (0:ℝ) < (1/2:ℝ)^n by positivity]

theorem beta_mem_Ioo {n : ℕ} (hn : 2 ≤ n) : beta n ∈ Set.Ioo 1 2 := by
  have hr := (rho_spec (n := n) (by omega)).1
  have hh := half_lt_rho (n := n) (by omega)
  have h1 := rho_lt_one hn
  change 1 < (rho n)⁻¹ ∧ (rho n)⁻¹ < 2
  rw [inv_eq_one_div, lt_div_iff₀ hr, div_lt_iff₀ hr]
  constructor <;> linarith

/-- The reciprocal construction picks a root of the original n-bonacci polynomial. -/
theorem beta_root_equation {n : ℕ} (hn : 0 < n) :
    beta n ^ n = ∑ i : Fin n, beta n ^ i.val := by
  have hr : beta n * rho n = 1 := inv_mul_cancel₀ (rho_spec hn).1.ne'
  have e (i : Fin n) :
      beta n ^ n * perronVector n i = beta n ^ i.rev.val := by
    have hi : i.rev.val + (i.val+1) = n := by
      simp only [Fin.val_rev]; have := i.isLt; omega
    unfold perronVector
    calc
      _ = beta n ^ i.rev.val * (beta n * rho n)^(i.val+1) := by
        rw [mul_pow, ← mul_assoc, ← pow_add, hi]
      _ = _ := by rw [hr]; simp
  calc
    _ = beta n ^ n * ∑ i, perronVector n i := by rw [sum_perronVector hn, mul_one]
    _ = ∑ i : Fin n, beta n ^ i.rev.val := by rw [mul_sum]; exact sum_congr rfl fun i _ => e i
    _ = _ := Equiv.sum_comp (Fin.revPerm (n := n)) (fun i : Fin n => beta n ^ i.val)

theorem H_surjective (n : ℕ) : Function.Surjective (H n) := fun y =>
  ⟨project n (invCompanion y.val), by rw [H_project, companion_invCompanion, project_plane]⟩

theorem H_injective (n : ℕ) : Function.Injective (H n) :=
  (LinearMap.injective_iff_surjective (f := (H n).toLinearMap)).mpr (H_surjective n)

def HEquiv (n : ℕ) : Plane n ≃L[ℝ] Plane n :=
  (LinearEquiv.ofBijective (H n).toLinearMap ⟨H_injective n, H_surjective n⟩).toContinuousLinearEquiv

@[simp] theorem HEquiv_apply (n : ℕ) (x : Plane n) : HEquiv n x = H n x := rfl

theorem H_pow_project (n k : ℕ) (x : Fin n → ℝ) :
    (H n ^ k) (project n x) = project n (companion^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, H_project,
                      Function.iterate_succ_apply']

#print axioms half_lt_rho
#print axioms beta_root_equation
#print axioms H_injective
#print axioms HEquiv
#print axioms H_pow_project
end RauzyNonball
