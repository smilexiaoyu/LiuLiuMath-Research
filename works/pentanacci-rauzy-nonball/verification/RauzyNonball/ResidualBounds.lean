import RauzyNonball.ModelCoding
import RauzyNonball.LowSourcesModel

/-! The analytic bridge between actual infinite addresses and bounded integer carries.
No finite graph, periodicity, or source-exhaustion hypothesis is used here. -/

noncomputable section
namespace RauzyNonball
open Finset Filter
open scoped BigOperators Topology

theorem uniform_address_bound {n : ℕ} (hn : 0 < n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℕ → Bool, ‖address n a‖ ≤ B :=
  ⟨_, tsum_nonneg (fun _ => norm_nonneg _), norm_address_le hn⟩

theorem address_shift_one {n : ℕ} (hn : 0 < n) (w : ℕ → Bool) (t : ℕ) :
    address n (fun j => w (t+j)) =
      (if w t then digitPoint n else 0) + H n (address n (fun j => w (t+1+j))) := by
  simpa [digitTerm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    address_split hn (fun j => w (t+j)) 1

theorem projected_inverse_orbit {n : ℕ} (hn : 0 < n)
    (D : ℤ) (w : ℕ → Bool) (v : ℕ → Fin n → ℤ)
    (step : ∀ t, v (t+1) = carryStep (v t) (-(if w t then D else 0)))
    (init : project n (LowSources.realVec (v 0)) = (D:ℝ) • address n w) :
    ∀ t, project n (LowSources.realVec (v t)) =
      (D:ℝ) • address n (fun j => w (t+j)) := by
  apply LowSources.projected_trajectory D w v (fun t => address n (fun j => w (t+j))) step
  · exact address_shift_one hn w
  · simpa using init

/-- Every actual address of a rationally represented point gives a bounded integral orbit. -/
theorem integer_inverse_orbit_bounded {p : ℕ} (hp : 1 ≤ p)
    (D : ℤ) (w : ℕ → Bool) (v : ℕ → Fin (p+1) → ℤ)
    (step : ∀ t, v (t+1) = carryStep (v t) (-(if w t then D else 0)))
    (init : project (p+1) (LowSources.realVec (v 0)) = (D:ℝ) • address (p+1) w) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ t i, |v t i| ≤ C := by
  obtain ⟨B,hB,hbound⟩ := uniform_address_bound (Nat.succ_pos p)
  obtain ⟨C,hC,hhead⟩ := LowSources.head_bounded hp D w v step
    (|(D:ℝ)| * B) (mul_nonneg (abs_nonneg _) hB) (fun t => by
      rw [projected_inverse_orbit (Nat.succ_pos p) D w v step init t, norm_smul,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _))
  exact ⟨C,hC,LowSources.coordinates_bounded_of_head v _ step hhead⟩

theorem projected_difference_orbit {n : ℕ} (hn : 0 < n)
    (a w : ℕ → Bool) (v : ℕ → Fin n → ℤ)
    (step : ∀ t, v (t+1) = carryStep (v t)
      ((if a t then 1 else 0) - (if w t then 1 else 0)))
    (init : project n (LowSources.realVec (v 0)) = address n w - address n a) :
    ∀ t, project n (LowSources.realVec (v t)) =
      address n (fun j => w (t+j)) - address n (fun j => a (t+j)) := by
  intro t
  induction t with
  | zero => simpa using init
  | succ t ih =>
    apply H_injective n
    rw [step, LowSources.step_project, ih, map_sub,
      address_shift_one hn w t, address_shift_one hn a t]
    cases ha : a t <;> cases hw : w t <;> simp [ha,hw] <;> module

/-- Equality of arbitrary actual addresses bounds their entire integral comparison queue. -/
theorem difference_carry_bounded {p : ℕ} (hp : 1 ≤ p)
    (a w : ℕ → Bool) (v : ℕ → Fin (p+1) → ℤ)
    (step : ∀ t, v (t+1) = carryStep (v t)
      ((if a t then 1 else 0) - (if w t then 1 else 0)))
    (start : v 0 = 0) (equal : address (p+1) a = address (p+1) w) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ t i, |v t i| ≤ C := by
  obtain ⟨B,hB,hbound⟩ := uniform_address_bound (Nat.succ_pos p)
  have init : project (p+1) (LowSources.realVec (v 0)) =
      address (p+1) w - address (p+1) a := by
    rw [start, equal, sub_self]
    have hz : LowSources.realVec (0 : Fin (p+1) → ℤ) = 0 := by
      ext i
      simp [LowSources.realVec]
    rw [hz, map_zero]
  have projected (t : ℕ) : ‖project (p+1) (LowSources.realVec (v t))‖ ≤ 2*B := by
    rw [projected_difference_orbit (Nat.succ_pos p) a w v step init t]
    have h₁ := hbound (fun j => w (t+j))
    have h₂ := hbound (fun j => a (t+j))
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨C,hC,hhead⟩ := LowSources.head_bounded_of_bounded_digit hp v _ step
    1 zero_le_one (fun t => by cases ha : a t <;> cases hw : w t <;> norm_num [ha,hw])
    (2*B) (by positivity) projected
  exact ⟨C,hC,LowSources.coordinates_bounded_of_head v _ step hhead⟩

theorem inverse_orbit_prefix_identity {n : ℕ}
    (D : ℤ) (w : ℕ → Bool) (v : ℕ → Fin n → ℤ)
    (step : ∀ t, v (t+1) = carryStep (v t) (-(if w t then D else 0))) :
    ∀ h : ℕ, project n (LowSources.realVec (v 0)) =
      (D:ℝ) • (∑ j ∈ Finset.range h, digitTerm n w j) +
      (H n ^ h) (project n (LowSources.realVec (v h))) := by
  intro h
  induction h with
  | zero => simp
  | succ h ih =>
    have he : project n (LowSources.realVec (v h)) =
        (if w h then (D:ℝ) • digitPoint n else 0) +
        H n (project n (LowSources.realVec (v (h+1)))) := by
      have hs := LowSources.step_project (v h) (-(if w h then D else 0))
      rw [← step h] at hs
      cases hw : w h <;> simp [hw] at hs ⊢ <;> rw [hs] <;> module
    calc
      _ = (D:ℝ) • (∑ j ∈ Finset.range h, digitTerm n w j) +
          (H n ^ h) (project n (LowSources.realVec (v h))) := ih
      _ = _ := by
        rw [he, Finset.sum_range_succ]
        cases hw : w h <;>
          simp [digitTerm,hw,map_add,map_smul,smul_add,pow_succ,mul_apply_eq_comp] <;> module

/-- Any bounded integral inverse orbit converges to the original address series. -/
theorem address_of_bounded_inverse_orbit {n : ℕ} (hn : 0 < n)
    (D : ℤ) (w : ℕ → Bool) (v : ℕ → Fin n → ℤ)
    (step : ∀ t, v (t+1) = carryStep (v t) (-(if w t then D else 0)))
    (C : ℤ) (hC : 0 ≤ C) (bound : ∀ t i, |v t i| ≤ C) :
    project n (LowSources.realVec (v 0)) = (D:ℝ) • address n w := by
  have hC' : (0:ℝ) ≤ C := by exact_mod_cast hC
  have vn (t : ℕ) : ‖LowSources.realVec (v t)‖ ≤ (C:ℝ) := by
    apply (pi_norm_le_iff_of_nonneg hC').mpr
    intro i
    change ‖((v t i : ℤ) : ℝ)‖ ≤ (C : ℝ)
    rw [Real.norm_eq_abs]
    exact_mod_cast bound t i
  have pn (t : ℕ) : ‖project n (LowSources.realVec (v t))‖ ≤ ‖project n‖*(C:ℝ) :=
    ((project n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (vn t) (ContinuousLinearMap.opNorm_nonneg _))
  have rn (t : ℕ) : ‖(H n ^ t) (project n (LowSources.realVec (v t)))‖ ≤
      ‖H n ^ t‖ * (‖project n‖*(C:ℝ)) :=
    ((H n ^ t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (pn t) (ContinuousLinearMap.opNorm_nonneg _))
  have rem : Tendsto (fun t => (H n ^ t) (project n (LowSources.realVec (v t))))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) rn
      (by simpa using (summable_norm_H_pow hn).tendsto_atTop_zero.mul_const (‖project n‖*(C:ℝ)))
  have ht := ((hasSum_address hn w).tendsto_sum_nat.const_smul (D:ℝ)).add rem
  simp only [add_zero] at ht
  have eqfun : (fun t : ℕ => (D:ℝ) • (∑ j ∈ Finset.range t, digitTerm n w j) +
      (H n ^ t) (project n (LowSources.realVec (v t)))) =
      (fun _ : ℕ => project n (LowSources.realVec (v 0))) :=
    funext (fun t => (inverse_orbit_prefix_identity D w v step t).symm)
  rw [eqfun] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

#print axioms integer_inverse_orbit_bounded
#print axioms difference_carry_bounded
#print axioms address_of_bounded_inverse_orbit
end RauzyNonball
