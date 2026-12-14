/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.Digits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Height bounds with a fixed exponential rate

Once the base and digit bound are fixed, one rate works for every shift, every interval
and every support size. We absorb the coefficient and term-count factors into the rate
before choosing the density. In the full place product, scaling a block by the power
at its right endpoint costs nothing. Its cost thus depends only on its length.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence.FixedBase

public section

open NumberField Height Finset

open Real

variable {K ι : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {a : ℕ → ℤ} {b : K} {D : ℝ} {s l h : ℕ}

/-- The absolute values entering the finite product. -/
@[expose] def places (S : Finset (FinitePlace K)) : Set (AbsoluteValue K ℝ) :=
  Set.range (fun v : InfinitePlace K => v.1) ∪ (fun v : FinitePlace K => v.1) '' (S : Set _)

theorem inf_mem (S : Finset (FinitePlace K)) (v : InfinitePlace K) : v.1 ∈ places S :=
  Or.inl ⟨v, rfl⟩

theorem fin_mem {v : FinitePlace K} (hv : v ∈ S) : v.1 ∈ places S :=
  Or.inr ⟨v, hv, rfl⟩

theorem places_finite (S : Finset (FinitePlace K)) : (places S).Finite :=
  (Set.finite_range _).union (S.finite_toSet.image _)

theorem family_bound [Finite ι] (S : Finset (FinitePlace K)) (c : ι → K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ v ∈ places S, ∀ i, v (c i) ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_iUnion fun i =>
    (places_finite S).image (fun v => v (c i))).bddAbove
  exact ⟨max B 1, le_max_right _ _, fun v hv i =>
    (hB (Set.mem_iUnion.mpr ⟨i, v, hv, rfl⟩)).trans (le_max_left _ _)⟩

/-- A finite set of places and a bound, chosen independently of all the witnesses. -/
structure Control (b : K) (D : ℝ) where
  /-- Finite places outside which the base is a unit. -/
  S : Finset (FinitePlace K)
  /-- Simultaneous upper bound for the digits, base and inverse base at these places
  and the infinite places. -/
  B : ℝ
  one_le : 1 ≤ B
  digits_le : D ≤ B
  unit : ∀ v : FinitePlace K, v ∉ S → v b = 1
  forward : ∀ v ∈ places S, v b ≤ B
  backward : ∀ v ∈ places S, v b⁻¹ ≤ B

theorem control_exists (hb : b ≠ 0) (D : ℝ) : Nonempty (Control b D) := by
  obtain ⟨S, hu⟩ := exists_places hb
  obtain ⟨B, hB, h⟩ := family_bound S (fun i : Bool => if i then b else b⁻¹)
  exact ⟨S, max B D, hB.trans (le_max_left _ _), le_max_right _ _, hu,
    fun v hv => (h v hv true).trans (le_max_left _ _),
    fun v hv => (h v hv false).trans (le_max_left _ _)⟩

namespace Control

variable (q : Control b D)

/-- A local growth rate including the coefficient and the number of terms. -/
@[expose] def slope : ℝ := 1 + 2 * q.B

/-- The global rate includes the relative multiplicities. -/
@[expose] def rate : ℝ := weight q.S * q.slope

theorem slope_pos : 0 < q.slope := by
  unfold slope
  linarith [q.one_le]

theorem rate_pos : 0 < q.rate :=
  mul_pos (Nat.cast_pos.mpr (weight_pos q.S)) q.slope_pos

theorem pow_le (n : ℕ) : q.B ^ n ≤ exp (q.slope * n) := by
  have h : q.B ≤ exp q.slope := by
    refine le_trans ?_ (add_one_le_exp _)
    unfold slope
    linarith [q.one_le]
  rw [mul_comm, exp_nat_mul]
  exact pow_le_pow_left₀ (zero_le_one.trans q.one_le) h _

theorem count_le (ha : Digits a D) (n : ℕ) :
    n * (D * q.B ^ n) ≤ exp (q.slope * n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h0 := zero_le_one.trans q.one_le
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : q.B ≤ exp q.B := by linarith [add_one_le_exp q.B]
  have hD : D ≤ exp (n * q.B) := q.digits_le.trans
    (hB.trans (exp_le_exp.mpr (le_mul_of_one_le_left h0 h1)))
  have hN : (n : ℝ) ≤ exp n := by linarith [add_one_le_exp n]
  have hP : q.B ^ n ≤ exp (n * q.B) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ h0 hB _
  refine (mul_le_mul hN (mul_le_mul hD hP (pow_nonneg h0 _) (exp_pos _).le)
    (mul_nonneg (zero_le_one.trans ha.one_le) (pow_nonneg h0 _)) (exp_pos _).le).trans_eq ?_
  rw [← exp_add, ← exp_add, slope]
  congr 1
  ring

theorem scalar_le {x : K} (hx : integralAt q.S x) (n : ℕ)
    (hv : ∀ v ∈ places q.S, v x ≤ exp (q.slope * n)) :
    mulHeight₁ x ≤ exp (q.rate * n) := by
  rw [rate, mul_assoc, exp_nat_mul]
  exact scalar_bound hx (one_le_exp_iff.mpr (mul_nonneg q.slope_pos.le (Nat.cast_nonneg _)))
    (fun v => hv v.1 (inf_mem q.S v)) (fun v h => hv v.1 (fin_mem h))

theorem vector_le [Finite ι] {x : ι → K} (hx : x ≠ 0) (hS : ∀ i, integralAt q.S (x i))
    (n : ℕ) (hv : ∀ v ∈ places q.S, ∀ i, v (x i) ≤ exp (q.slope * n)) :
    mulHeight x ≤ exp (q.rate * n) := by
  rw [rate, mul_assoc, exp_nat_mul, ← volume_const q.S]
  refine (height_le_volume hx hS).trans (volume_mono
    (fun v => Real.iSup_nonneg fun _ => v.nonneg _) ?_ ?_)
  · exact fun v => Real.iSup_le (hv v.1 (inf_mem q.S v)) (exp_pos _).le
  · exact fun v h => Real.iSup_le (hv v.1 (fin_mem h)) (exp_pos _).le

theorem initial_at (ha : Digits a D) (s : ℕ) (v : AbsoluteValue K ℝ) (hv : v ∈ places q.S) :
    v (initial a b s) ≤ exp (q.slope * s) :=
  (initial_le ha v q.one_le (q.forward v hv) s).trans (q.count_le ha s)

theorem block_at (ha : Digits a D) (s : ℕ) (hlh : l ≤ h)
    (v : AbsoluteValue K ℝ) (hv : v ∈ places q.S) :
    v (block a b s l h) ≤ exp (q.slope * (h + 1 : ℕ)) := by
  refine (block_le ha v q.one_le (q.backward v hv) s hlh).trans
    (le_trans ?_ (q.count_le ha (h + 1)))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
    (mul_nonneg (zero_le_one.trans ha.one_le) (pow_nonneg (zero_le_one.trans q.one_le) _))

theorem initial_height (ha : Digits a D) (s : ℕ) :
    mulHeight₁ (initial a b s) ≤ exp (q.rate * s) :=
  q.scalar_le (integral_initial q.unit _ _) s (q.initial_at ha s)

theorem block_height (ha : Digits a D) (s : ℕ) (hlh : l ≤ h) :
    mulHeight₁ (block a b s l h) ≤ exp (q.rate * (h + 1 : ℕ)) :=
  q.scalar_le (integral_block q.unit _ _ _ _) (h + 1) (q.block_at ha s hlh)

/-- The distinguished nonzero block has an exponential lower bound in its endpoint. -/
theorem survivor (ha : Digits a D) (w : InfinitePlace K) (hlh : l ≤ h)
    (hne : block a b s l h ≠ 0) :
    exp (-(q.rate * (h + 1 : ℕ))) ≤ w (block a b s l h) ^ w.mult := by
  rw [exp_neg]
  exact ((inv_le_inv₀ (exp_pos _) (mulHeight₁_pos _)).mpr
    (q.block_height ha s hlh)).trans (lower_at_place w hne)

theorem base_mass (hb : b ≠ 0) (s : ℕ) : mass q.S (b ^ s) = 1 := by
  refine mass_eq_one (pow_ne_zero s hb) fun v hv => ?_
  rw [map_pow, q.unit v hv, one_pow]

/-- The endpoint cancels out of the product by the product formula. -/
theorem block_mass (ha : Digits a D) (hb : b ≠ 0) (s : ℕ) (hlh : l ≤ h) :
    mass q.S (block a b s l h) ≤ exp (q.rate * (h - l + 1 : ℕ)) := by
  rw [← one_mul (mass q.S _), ← q.base_mass hb (h + 1), ← mass_mul,
    rate, mul_assoc, exp_nat_mul, ← volume_const q.S]
  have H (v : AbsoluteValue K ℝ) (hv : v ∈ places q.S) :
      v (b ^ (h + 1) * block a b s l h) ≤ exp (q.slope * (h - l + 1 : ℕ)) :=
    (scale_block_le ha hb v q.one_le (q.forward v hv) s hlh).trans (q.count_le ha _)
  exact volume_mono (fun v => v.nonneg _) (fun v => H v.1 (inf_mem q.S v))
    fun v hv => H v.1 (fin_mem hv)

end Control

end

end Papers.periodic_ar_algebraic_transcendence.FixedBase
