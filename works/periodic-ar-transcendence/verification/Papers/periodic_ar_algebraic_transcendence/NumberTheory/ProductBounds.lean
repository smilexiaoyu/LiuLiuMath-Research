/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.Core
public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.LocalProducts
public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.Selection

/-!
# The two height and product estimates

The first application omits the prefix at the chosen place. The second omits the
fixed surviving block there. Its contribution is recovered using the lower bound
for the same nonzero coordinate. Both estimates allow the distinguished form to vanish.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence.FixedBase

public section

open NumberField Height Finset

open Real

variable {K ι : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {a : ℕ → ℤ} {b : K} {β : ℂ} {η D r : ℝ}

theorem cofactor_extend [Fintype ι] [DecidableEq ι] (S : Finset (FinitePlace K))
    (w : InfinitePlace K) (u z : K) (y : ι → K) :
    cofactor S w (pivot ι) (extend u z y) =
      rest S w z * (mass S u * ∏ i, mass S (y i)) := by
  have h1 : mass S 1 = 1 := mass_eq_one one_ne_zero fun v _ => map_one v.1
  rw [cofactor, ← filter_ne', prod_filter]
  simp [Fintype.prod_option, extend, pivot, h1]

theorem cofactor_mul [Fintype ι] [DecidableEq ι] (S : Finset (FinitePlace K))
    (w : InfinitePlace K) (k : ι) (y : ι → K) :
    cofactor S w k y * w (y k) ^ w.mult = ∏ i, mass S (y i) := by
  rw [cofactor, mul_right_comm, rest_mul, mul_prod_erase _ (fun i => mass S (y i)) (mem_univ k)]

namespace Selection

variable (p : Selection) (W : SparseMismatchWitness a β η)

/-- The discrepancy vector with all zero entries discarded. -/
@[expose] def blocks (b : K) (n : ℕ) : p.J → K := fun i => term W b n i

/-- The vector for the first application. -/
@[expose] def point (b : K) (n : ℕ) : Index p.J → K :=
  extend (b ^ W.shift n) (initial a b (W.shift n)) (p.blocks W b n)

omit [NumberField K] in
theorem blocks_ne {n : ℕ} (hn : p.active W b n) : p.blocks W b n ≠ 0 :=
  fun h => p.retained W hn p.k (congrFun h p.k)

omit [NumberField K] in
theorem point_ne (b : K) (n : ℕ) : p.point W b n ≠ 0 :=
  extend_ne_zero _ _ _

variable (q : Control b D) {n : ℕ}

theorem blocks_integral (n : ℕ) (i : p.J) : integralAt q.S (p.blocks W b n i) :=
  integral_block q.unit _ _ _ _

theorem point_integral (n : ℕ) (i : Index p.J) : integralAt q.S (p.point W b n i) := by
  rcases i with _ | (_ | (_ | i))
  · intro v hv
    change v (b ^ W.shift n) ≤ 1
    rw [map_pow, q.unit v hv, one_pow]
  · intro v _
    change v (1 : K) ≤ 1
    rw [map_one]
  · exact integral_initial q.unit _ _
  · exact p.blocks_integral W q n i

theorem blocks_at (ha : Digits a D) (n : ℕ) (v : AbsoluteValue K ℝ)
    (hv : v ∈ places q.S) (i : p.J) :
    v (p.blocks W b n i) ≤ exp (q.slope * (W.hi n p.m + 1 : ℕ)) := by
  exact (q.block_at ha _ (W.interval_nonempty n i) v hv).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.add_le_add_right (p.endpoint_le W n i) _)) q.slope_pos.le))

theorem blocks_height (ha : Digits a D) (hT : 1 ≤ W.hi n p.m) (hn : p.active W b n) :
    mulHeight (p.blocks W b n) ≤ exp (2 * q.rate * W.hi n p.m) := by
  refine (q.vector_le (p.blocks_ne W hn) (p.blocks_integral W q n) _
    (p.blocks_at W q ha n)).trans (exp_le_exp.mpr ?_)
  rw [Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm]
  have h1 : (1 : ℝ) ≤ W.hi n p.m := by exact_mod_cast hT
  exact mul_le_mul_of_nonneg_left (by linarith) q.rate_pos.le

theorem point_height (ha : Digits a D) (hT : 1 ≤ W.hi n p.m) (hs : W.shift n ≤ W.hi n p.m) :
    mulHeight (p.point W b n) ≤ exp (2 * q.rate * W.hi n p.m) := by
  refine (q.vector_le (p.point_ne W b n) (p.point_integral W q n) (W.hi n p.m + 1)
    ?_).trans (exp_le_exp.mpr ?_)
  · intro v hv i
    have he : exp (q.slope * W.shift n) ≤ exp (q.slope * (W.hi n p.m + 1 : ℕ)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) q.slope_pos.le)
    rcases i with _ | (_ | (_ | i))
    · change v (b ^ W.shift n) ≤ _
      rw [map_pow]
      exact (pow_le_pow_left₀ (v.nonneg _) (q.forward v hv) _).trans ((q.pow_le _).trans he)
    · change v (1 : K) ≤ _
      rw [map_one]
      exact one_le_exp_iff.mpr (mul_nonneg q.slope_pos.le (Nat.cast_nonneg _))
    · exact (q.initial_at ha _ v hv).trans he
    · exact p.blocks_at W q ha n v hv i
  · rw [Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm]
    have h1 : (1 : ℝ) ≤ W.hi n p.m := by exact_mod_cast hT
    exact mul_le_mul_of_nonneg_left (by linarith) q.rate_pos.le

theorem blocks_mass (ha : Digits a D) (hb : b ≠ 0) (hd : p.bounds W q.rate r n) :
    ∏ i, mass q.S (p.blocks W b n i) ≤ exp (r * W.hi n p.m) := by
  refine le_trans ?_ (exp_le_exp.mpr hd.2.2.2)
  rw [Finset.mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => mass_nonneg _ _) fun i _ =>
    q.block_mass ha hb _ (W.interval_nonempty n i)

theorem point_cofactor (ha : Digits a D) (hb : b ≠ 0) (w : InfinitePlace K)
    (hd : p.bounds W q.rate r n) :
    cofactor q.S w (pivot p.J) (p.point W b n) ≤ exp (2 * (r * W.hi n p.m)) := by
  rw [point, cofactor_extend, q.base_mass hb, one_mul, two_mul, exp_add]
  exact mul_le_mul ((rest_le_height w (integral_initial q.unit _ _)).trans
    ((q.initial_height ha _).trans (exp_le_exp.mpr hd.2.1))) (p.blocks_mass W q ha hb hd)
    (prod_nonneg fun _ _ => mass_nonneg _ _) (exp_pos _).le

theorem blocks_cofactor (ha : Digits a D) (hb : b ≠ 0) (w : InfinitePlace K)
    (hd : p.bounds W q.rate r n) (hn : p.active W b n) :
    cofactor q.S w p.k (p.blocks W b n) ≤ exp (2 * (r * W.hi n p.m)) := by
  have hlow : exp (-(r * W.hi n p.m)) ≤ w (p.blocks W b n p.k) ^ w.mult :=
    (exp_le_exp.mpr (neg_le_neg hd.2.2.1)).trans
      (q.survivor ha w (W.interval_nonempty n p.k) (p.retained W hn p.k))
  apply (mul_le_mul_iff_left₀ (exp_pos (-(r * W.hi n p.m)))).mp
  refine (mul_le_mul_of_nonneg_left hlow (cofactor_nonneg _ _ _ _)).trans ?_
  rw [cofactor_mul, ← exp_add, show 2 * (r * W.hi n p.m) + -(r * W.hi n p.m) =
    r * W.hi n p.m by ring]
  exact p.blocks_mass W q ha hb hd

end Selection

/-- The distinguished factor and the remaining coordinates give the same fixed
exponent in both applications. -/
theorem product_bound [Fintype ι] [DecidableEq ι] (S : Finset (FinitePlace K))
    (w : InfinitePlace K) (k : ι) {x : ι → K} {L t A : ℝ}
    (hL : 0 ≤ L) (hr : 0 < r) (ht : 0 ≤ t) (hA : 0 < A)
    (hx : mulHeight x ≤ exp (2 * A * t)) (hsmall : L ≤ exp (-(3 * (r * t))))
    (hrest : cofactor S w k x ≤ exp (2 * (r * t))) :
    L ^ w.mult * cofactor S w k x ≤ mulHeight x ^ (-(r / (2 * A))) := by
  have h1 : L ≤ 1 := hsmall.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  refine exponential_bound (mulHeight_pos x) (by positivity) hr hx ?_
  refine (mul_le_mul ((pow_le_of_le_one hL h1 w.mult_ne_zero).trans hsmall) hrest
    (cofactor_nonneg _ _ _ _) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end

end Papers.periodic_ar_algebraic_transcendence.FixedBase
