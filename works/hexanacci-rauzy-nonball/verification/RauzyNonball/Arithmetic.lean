import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! The companion, its inverse, and the integral carry invariants, in alphabet coordinates. -/

namespace RauzyNonball
open Finset
open scoped BigOperators

variable {R : Type*} {n : ℕ}

/-- The incidence matrix of the standard substitution, acting on column vectors. -/
def companion [AddCommMonoid R] {n : ℕ} : (Fin n → R) → Fin n → R := by
  cases n with
  | zero => exact fun _ i => i.elim0
  | succ k => exact fun c => Fin.cases (∑ i, c i) (fun i => c i.castSucc)

@[simp] theorem companion_zero [AddCommMonoid R] (c : Fin (n+1) → R) :
    companion c 0 = ∑ i, c i := rfl

@[simp] theorem companion_succ [AddCommMonoid R] (c : Fin (n+1) → R) (i : Fin n) :
    companion c i.succ = c i.castSucc := by simp [companion]

def unitVec [Zero R] [One R] {n : ℕ} : Fin n → R := fun i => if i.val = 0 then 1 else 0

@[simp] theorem unitVec_zero [Zero R] [One R] : unitVec (R := R) (n := n+1) 0 = 1 := rfl

@[simp] theorem unitVec_succ [Zero R] [One R] (i : Fin n) :
    unitVec (R := R) i.succ = 0 := by simp [unitVec]

def invCompanion [AddCommGroup R] {n : ℕ} : (Fin n → R) → Fin n → R := by
  cases n with
  | zero => exact fun _ i => i.elim0
  | succ k => exact fun c =>
      Fin.lastCases (c 0 - ∑ i : Fin k, c i.succ) (fun i => c i.succ)

@[simp] theorem invCompanion_castSucc [AddCommGroup R] (c : Fin (n+1) → R) (i : Fin n) :
    invCompanion c i.castSucc = c i.succ := by simp [invCompanion]

@[simp] theorem invCompanion_last [AddCommGroup R] (c : Fin (n+1) → R) :
    invCompanion c (Fin.last n) = c 0 - ∑ i : Fin n, c i.succ := by simp [invCompanion]

@[simp] theorem sum_invCompanion [AddCommGroup R] (c : Fin (n+1) → R) :
    ∑ i, invCompanion c i = c 0 := by rw [Fin.sum_univ_castSucc]; simp

@[simp] theorem companion_invCompanion [AddCommGroup R] (c : Fin n → R) :
    companion (invCompanion c) = c := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ k => funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] theorem invCompanion_companion [AddCommGroup R] (c : Fin n → R) :
    invCompanion (companion c) = c := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.sum_univ_castSucc c]
    · simp

/-- The carry between two prefixes after reading the next digit difference. -/
def carryStep (c : Fin n → ℤ) (δ : ℤ) : Fin n → ℤ :=
  invCompanion (c + δ • unitVec)

@[simp] theorem companion_carryStep (c : Fin n → ℤ) (δ : ℤ) :
    companion (carryStep c δ) = c + δ • unitVec := companion_invCompanion _

@[simp] theorem carryStep_castSucc (c : Fin (n+1) → ℤ) (δ : ℤ) (i : Fin n) :
    carryStep c δ i.castSucc = c i.succ := by simp [carryStep]

@[simp] theorem sum_carryStep (c : Fin (n+1) → ℤ) (δ : ℤ) :
    ∑ i, carryStep c δ i = c 0 + δ := by simp [carryStep]

theorem carryStep_last (c : Fin (n+1) → ℤ) (δ : ℤ) :
    carryStep c δ (Fin.last n) = 2 * c 0 - (∑ i, c i) + δ := by
  simp [carryStep, Fin.sum_univ_succ c]
  ring

def nu (c : Fin n → ℤ) : ℤ := (∑ i, max (c i) 0) - max (∑ i, c i) 0

def energy (c : Fin n → ℤ) : ℤ := (∑ i, (c i)^2) - (∑ i, c i)^2

theorem nu_carryStep_sub (c : Fin (n+1) → ℤ) (δ : ℤ) :
    nu (carryStep c δ) - nu c =
      max (2 * c 0 - (∑ i, c i) + δ) 0 + max (∑ i, c i) 0 -
        max (c 0) 0 - max (c 0 + δ) 0 := by
  unfold nu
  rw [sum_carryStep, Fin.sum_univ_castSucc (fun i => max (carryStep c δ i) 0),
    Fin.sum_univ_succ (fun i => max (c i) 0), carryStep_last]
  simp only [carryStep_castSucc]
  ring

theorem nu_le_carryStep (c : Fin n → ℤ) {δ : ℤ} (h₁ : -1 ≤ δ) (h₂ : δ ≤ 1) :
    nu c ≤ nu (carryStep c δ) := by
  cases n with
  | zero => simp [nu]
  | succ k =>
    have h := nu_carryStep_sub c δ
    omega

theorem energy_carryStep_sub (c : Fin (n+1) → ℤ) (δ : ℤ) :
    energy (carryStep c δ) - energy c =
      2 * (c 0 - ∑ i, c i) * (c 0 - (∑ i, c i) + δ) := by
  unfold energy
  rw [sum_carryStep, Fin.sum_univ_castSucc (fun i => (carryStep c δ i)^2),
    Fin.sum_univ_succ (fun i => (c i)^2), carryStep_last]
  simp only [carryStep_castSucc]
  ring

private theorem prod_neighbor_nonneg (h δ : ℤ) (h₁ : -1 ≤ δ) (h₂ : δ ≤ 1) :
    0 ≤ 2*h*(h+δ) := by
  rcases lt_trichotomy h 0 with hn | rfl | hp
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · simp
  · exact mul_nonneg (by omega) (by omega)

theorem energy_le_carryStep (c : Fin n → ℤ) {δ : ℤ} (h₁ : -1 ≤ δ) (h₂ : δ ≤ 1) :
    energy c ≤ energy (carryStep c δ) := by
  cases n with
  | zero => simp [energy]
  | succ k =>
    have h := prod_neighbor_nonneg (c 0 - ∑ i, c i) δ h₁ h₂
    rw [← energy_carryStep_sub] at h
    omega

theorem energy_le_of_coord_bound (c : Fin n → ℤ) (B : ℤ) (hb : ∀ i, |c i| ≤ B) :
    energy c ≤ (n : ℤ)*B^2 := by
  have hc (i : Fin n) : (c i)^2 ≤ B^2 := by
    rcases abs_le.mp (hb i) with ⟨lo, hi⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ B + c i by omega)]
  calc
    energy c ≤ ∑ i, (c i)^2 := sub_le_self _ (sq_nonneg _)
    _ ≤ ∑ _ : Fin n, B^2 := Finset.sum_le_sum (fun i _ => hc i)
    _ = _ := by simp

/-- Uniformly bounded integer coordinates force all sufficiently late energies to agree. -/
theorem bounded_carry_eventually_flat (c : ℕ → Fin n → ℤ) (δ : ℕ → ℤ)
    (step : ∀ t, c (t+1) = carryStep (c t) (δ t))
    (digit : ∀ t, -1 ≤ δ t ∧ δ t ≤ 1)
    (bounded : ∃ B : ℤ, ∀ t i, |c t i| ≤ B) :
    ∃ T, ∀ t ≥ T, energy (c t) = energy (c T) := by
  obtain ⟨B, hb⟩ := bounded
  have hm : Monotone (fun t => energy (c t)) :=
    monotone_nat_of_le_succ fun t => by
      rw [step]
      exact energy_le_carryStep _ (digit t).1 (digit t).2
  have hbd : BddAbove (Set.range (fun t => energy (c t))) :=
    ⟨(n : ℤ)*B^2, fun _ ⟨t, ht⟩ => ht ▸ energy_le_of_coord_bound (c t) B (hb t)⟩
  obtain ⟨T, hT⟩ := Int.csSup_mem (Set.range_nonempty _) hbd
  refine ⟨T, fun t ht => le_antisymm ?_ (hm ht)⟩
  exact (le_csSup hbd (Set.mem_range_self t)).trans_eq hT.symm

theorem bounded_carry_eventually_product_zero (c : ℕ → Fin (n+1) → ℤ) (δ : ℕ → ℤ)
    (step : ∀ t, c (t+1) = carryStep (c t) (δ t))
    (digit : ∀ t, -1 ≤ δ t ∧ δ t ≤ 1)
    (bounded : ∃ B : ℤ, ∀ t i, |c t i| ≤ B) :
    ∃ T, ∀ t ≥ T, (c t 0 - ∑ i, c t i) * (c t 0 - (∑ i, c t i) + δ t) = 0 := by
  obtain ⟨T, hT⟩ := bounded_carry_eventually_flat c δ step digit bounded
  refine ⟨T, fun t ht => ?_⟩
  have h := energy_carryStep_sub (c t) (δ t)
  rw [← step, hT t ht, hT (t+1) (by omega)] at h
  nlinarith

#print axioms companion_invCompanion
#print axioms invCompanion_companion
#print axioms nu_carryStep_sub
#print axioms nu_le_carryStep
#print axioms energy_carryStep_sub
#print axioms energy_le_carryStep
#print axioms bounded_carry_eventually_flat
#print axioms bounded_carry_eventually_product_zero
end RauzyNonball
