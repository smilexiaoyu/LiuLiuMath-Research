import RauzyNonball.ModelDynamics
import RauzyNonball.ArithmeticLinear

namespace RauzyNonball.LowSources
open Finset Filter Topology
open scoped BigOperators
noncomputable section

def realVec {n : ℕ} (v : Fin n→ℤ) : Fin n→ℝ := fun i => v i

def mass {n : ℕ} (v : Fin n→ℤ) : ℝ := ∑ i,realVec v i

/-- Future heads of the integer carry recover every coordinate of the queue. -/
theorem future_head {p : ℕ} (v : ℕ→Fin (p+1)→ℤ) (δ : ℕ→ℤ)
    (step : ∀t, v (t+1)=carryStep (v t) (δ t)) (t j : ℕ) (hj : j<p+1) :
    v t ⟨j,hj⟩ = v (t+j) 0 := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    let i : Fin p := ⟨j,by omega⟩
    have eq : v (t+1) i.castSucc=v t i.succ := by rw [step,carryStep_castSucc]
    calc v t ⟨j+1,hj⟩ = v (t+1) i.castSucc := eq.symm
         _ = v (t+1+j) 0 := by
           change v (t+1) ⟨j,by omega⟩ = _
           exact ih (t+1) (by omega)
         _ = v (t+(j+1)) 0 := by rw [Nat.add_assoc, Nat.add_comm 1 j]

theorem coordinates_bounded_of_head {p : ℕ} (v : ℕ→Fin (p+1)→ℤ) (δ : ℕ→ℤ)
    (step : ∀t, v (t+1)=carryStep (v t) (δ t)) {C : ℤ} (bound : ∀t, |v t 0|≤C) :
    ∀ t i, |v t i|≤C := by
  intro t i
  change |v t ⟨i.val,i.isLt⟩|≤C
  rw [future_head v δ step t i.val i.isLt]
  exact bound _

theorem step_project {n : ℕ} (v : Fin n→ℤ) (δ : ℤ) :
    H n (project n (realVec (carryStep v δ))) = project n (realVec v) + (δ:ℝ) • digitPoint n := by
  rw [H_project]
  have hc : companion (realVec (carryStep v δ)) = realVec v + (δ:ℝ) • unitVec := by
    change companion (fun i => ((carryStep v δ i : ℤ) : ℝ)) = _
    rw [← intCast_companion (carryStep v δ),companion_carryStep]
    funext i; by_cases hi : i.val=0 <;> simp [realVec,Pi.smul_apply,unitVec,hi,zsmul_eq_mul]
  rw [hc,map_add,map_smul]; rfl

/-- Analytic projections of the inverse-companion orbit are the shifted address
values, provided the address has its defining one-digit recursion. -/
theorem projected_trajectory {n : ℕ} (D : ℤ) (w : ℕ→Bool)
    (v : ℕ→Fin n→ℤ) (A : ℕ→Plane n)
    (step : ∀t, v (t+1)=carryStep (v t) (-(if w t then D else 0)))
    (split : ∀t, A t=(if w t then digitPoint n else 0) + H n (A (t+1)))
    (init : project n (realVec (v 0)) = (D:ℝ) • A 0) :
    ∀ t,project n (realVec (v t)) = (D:ℝ) • A t := by
  intro t; induction t with
  | zero => exact init
  | succ t ih =>
    apply H_injective n
    rw [step,step_project,ih,split t,map_smul]
    cases hb : w t <;> simp [hb,smul_add,neg_smul] <;> module

theorem scalar_geometric_bound (s : ℕ→ℝ) {r C : ℝ} (hr : 0≤r) (hu : r<1) (hC : 0≤C)
    (step : ∀t, |s (t+1)|≤r*|s t|+C) : ∃ B : ℝ, 0≤B ∧ ∀t, |s t|≤B := by
  let B := max |s 0| (C/(1-r))
  have b₀ : |s 0|≤B := le_max_left ..
  have bg : C ≤ B*(1-r) := (div_le_iff₀ (by linarith)).mp (le_max_right .. : C/(1-r)≤B)
  refine ⟨B,(abs_nonneg _).trans b₀,?_⟩
  intro t; induction t with
  | zero => exact b₀
  | succ t ih =>
    have h := mul_le_mul_of_nonneg_left ih hr
    have k := step t
    nlinarith

/-- A bounded family of projected true tails bounds the integral raw heads.
The omitted Perron component obeys a one-dimensional forward contraction. -/
theorem head_bounded_of_bounded_digit {p : ℕ} (hp : 1≤p)
    (v : ℕ→Fin (p+1)→ℤ) (δ : ℕ→ℤ)
    (step : ∀t, v (t+1)=carryStep (v t) (δ t))
    (E : ℝ) (hE : 0≤E) (digits : ∀t, |(δ t:ℝ)|≤E)
    (A : ℝ) (hA : 0≤A) (projected : ∀t, ‖project (p+1) (realVec (v t))‖≤A) :
    ∃C:ℤ, 0≤C ∧ ∀t, |v t 0|≤C := by
  let r := rho (p+1)
  let s := fun t => mass (v t)
  let y := fun t => (project (p+1) (realVec (v t))).val 0
  have hr : 0≤r := (rho_spec (Nat.succ_pos p)).1.le
  have hu : r<1 := rho_lt_one (by omega)
  have hy (t : ℕ) : |y t|≤A := by
    have hp' : ‖(project (p+1) (realVec (v t))).val‖≤A := projected t
    exact (pi_norm_le_iff_of_nonneg hA).mp hp' 0
  have form (t : ℕ) : (v t 0:ℝ)= y t + r*s t := by
    simp [y,r,s,mass,project_val,perronVector,realVec]; ring
  have mass_step (t : ℕ) : s (t+1)=(v t 0:ℝ) + (δ t:ℝ) := by
    have hc := sum_carryStep (v t) (δ t)
    rw [←step t] at hc
    have cast := congrArg (fun k:ℤ => (k:ℝ)) hc
    simpa [s,mass,realVec] using cast
  have bd (t : ℕ) : |s (t+1)| ≤ r*|s t| + (A+E) := by
    rw [mass_step,form]
    have hh := abs_add_le (y t) (r*s t)
    rw [abs_mul,abs_of_nonneg hr] at hh
    have hi := abs_add_le (y t+r*s t) (δ t:ℝ)
    linarith [hy t,digits t]
  obtain ⟨B,hB,hbound⟩ := scalar_geometric_bound s hr hu (by positivity) bd
  let C : ℤ := ⌈A+r*B⌉
  have hfloor : A+r*B≤(C:ℝ) := Int.le_ceil _
  refine ⟨C,?_,?_⟩
  · exact_mod_cast (show (0:ℝ)≤(C:ℝ) by linarith [mul_nonneg hr hB])
  · intro t
    have H : |(v t 0:ℝ)|≤(C:ℝ) := by
      rw [form]
      calc |y t+r*s t| ≤ |y t|+|r*s t| := abs_add_le ..
           _ ≤ A+r*B := by rw [abs_mul,abs_of_nonneg hr]; exact add_le_add (hy t) (mul_le_mul_of_nonneg_left (hbound _) hr)
           _ ≤ _ := hfloor
    exact_mod_cast H

/-- Specialized numerator orbit for an arbitrary binary address. -/
theorem head_bounded {p : ℕ} (hp : 1≤p) (D : ℤ) (w : ℕ→Bool)
    (v : ℕ→Fin (p+1)→ℤ)
    (step : ∀t, v (t+1)=carryStep (v t) (-(if w t then D else 0)))
    (A : ℝ) (hA : 0≤A) (projected : ∀t, ‖project (p+1) (realVec (v t))‖≤A) :
    ∃C:ℤ, 0≤C ∧ ∀t, |v t 0|≤C := by
  apply head_bounded_of_bounded_digit hp v _ step |(D:ℝ)| (abs_nonneg _) _ A hA projected
  intro t
  cases h : w t <;> simp [h]

#print axioms coordinates_bounded_of_head
#print axioms projected_trajectory
#print axioms head_bounded_of_bounded_digit
#print axioms head_bounded
end
end RauzyNonball.LowSources
