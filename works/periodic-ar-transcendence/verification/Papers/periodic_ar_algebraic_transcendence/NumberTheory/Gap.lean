/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.HeightEstimates
import Papers.periodic_ar_algebraic_transcendence.NumberTheory.IntervalCover
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Splitting a fixed number-field relation at its last active interval

The two cuts are just after the preceding interval and at the beginning of the last
interval with nonzero coefficient. Scale its contribution at the first cut. For absolute
values at most one on the base, the relation expresses this as a polynomial with only
nonnegative exponents. For the other absolute values the last interval already gives
a bound. At the chosen embedding it gains the entire gap between the cuts. This proves
the required Laurent gap argument directly for coefficients in the number field.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence.FixedBase

public section

open NumberField Height Finset

open Filter Real

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {a : ℕ → ℤ} {b : K} {D : ℝ} {β : ℂ} {η : ℝ}

/-- A linear gap eventually dominates every fixed power of the number of terms. -/
theorem growing_gap {r δ : ℝ} (hr : 1 < r) (hδ : 0 < δ) (M : ℝ) (k : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ g : ℕ, δ * s ≤ g → (M * s) ^ k < r ^ g := by
  let ρ := exp (δ * log r)
  have hρ : 1 < ρ := one_lt_exp_iff.mpr (mul_pos hδ (log_pos hr))
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k hρ).const_mul (M ^ k)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const zero_lt_one] with s hs
  intro g hg
  have h : (M * s) ^ k < ρ ^ s := by
    rw [mul_pow]
    simpa only [← mul_div_assoc, div_lt_one (pow_pos (zero_lt_one.trans hρ) s)] using hs
  refine h.trans_le ?_
  rw [show ρ = exp (δ * log r) from rfl, ← exp_nat_mul,
    ← exp_log (pow_pos (zero_lt_one.trans hr) g), log_pow, exp_le_exp]
  rw [← mul_assoc, mul_comm (s : ℝ)]
  exact mul_le_mul_of_nonneg_right hg (log_pos hr).le

/-- If an element has small height and its image after shifting across the gap is
still small, the element must vanish. -/
theorem gap_zero (w : InfinitePlace K) {x : K} {L : ℝ} {g : ℕ}
    (hx : integralAt S x) (hL : 1 ≤ L) (hv : ∀ v ∈ places S, v x ≤ L)
    (hw : w (b ^ g * x) ≤ L) (hgap : L ^ (weight S + 1) < w b ^ g) : x = 0 := by
  by_contra hne
  have hH := scalar_bound hx hL (fun v => hv v.1 (inf_mem S v))
    (fun v hv' => hv v.1 (fin_mem hv'))
  have hlow : (mulHeight₁ x)⁻¹ ≤ w x := by
    rcases le_total (w x) 1 with h | h
    · exact (lower_at_place w hne).trans (pow_le_of_le_one (w.1.nonneg _) h w.mult_ne_zero)
    · exact (inv_le_one_of_one_le₀ (one_le_mulHeight₁ x)).trans h
  rw [map_mul, map_pow] at hw
  have hh := (mul_inv_le_iff₀ (mulHeight₁_pos x)).mp
    ((mul_le_mul_of_nonneg_left hlow (pow_nonneg (w.1.nonneg b) g)).trans hw)
  rw [pow_succ'] at hgap
  exact hgap.not_ge (hh.trans (mul_le_mul_of_nonneg_left hH (zero_le_one.trans hL)))

/-- Discrepancy coordinate for a specified witness, valued in the number field. -/
@[expose] def term (W : SparseMismatchWitness a β η) (b : K) (n j : ℕ) : K :=
  block a b (W.shift n) (W.lo n j) (W.hi n j)

theorem cuts (W : SparseMismatchWitness a β η) (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∃ r g : ℕ,
      r + g = W.lo n j + 1 ∧ δ * W.shift n ≤ g ∧
      ∀ i < j, W.hi n i + 1 ≤ r := by
  obtain ⟨δ, hδ, he⟩ := W.lower_gaps
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [he] with n hn
  cases j with
  | zero =>
    exact ⟨0, W.lo n 0 + 1, by omega, hn.1.trans (Nat.cast_le.mpr (by omega)), by simp⟩
  | succ j =>
    have hj := W.interval_order n j
    refine ⟨W.hi n j + 1, W.lo n (j + 1) - W.hi n j, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub hj.le]
      exact hn.2 j
    · exact fun i hi => Nat.add_le_add_right ((W.hi_strictMono n).monotone
        (Nat.le_of_lt_succ hi)) _

omit [NumberField K] in
private theorem core_bound (ha : Digits a D) (v : AbsoluteValue K ℝ) (hbv : v b ≤ 1)
    {A B C : K} {U : ℝ} (hA : v A ≤ U) (hB : v B ≤ U) (hC : v C ≤ U)
    (s : ℕ) (hs : (1 : ℝ) ≤ s) :
    v (A * b ^ s + B + C * initial a b s) ≤ (U + U + U * D) * s := by
  have hp := initial_le ha v le_rfl hbv s
  rw [one_pow, mul_one] at hp
  have hu := (v.nonneg _).trans hA
  have h1 : v (A * b ^ s) ≤ U := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) hbv)).trans hA
  have h2 : v (C * initial a b s) ≤ U * (s * D) := by
    rw [map_mul]
    exact mul_le_mul hC hp (v.nonneg _) hu
  refine (v.add_le _ _).trans ((add_le_add ((v.add_le _ _).trans
    (add_le_add h1 hB)) h2).trans ?_)
  linarith [le_mul_of_one_le_right (add_nonneg hu hu) hs]

private theorem interval_size (W : SparseMismatchWitness a β η) {i j n : ℕ} (hij : i ≤ j)
    {P : ℝ} (hP : (W.hi n j : ℝ) + 1 ≤ P) :
    ((Icc (W.lo n i) (W.hi n i)).card : ℝ) ≤ P := by
  refine le_trans ?_ hP
  rw [Nat.card_Icc]
  have hm := (W.hi_strictMono n).monotone hij
  exact_mod_cast (show W.hi n i + 1 - W.lo n i ≤ W.hi n j + 1 by omega)

omit [NumberField K] in
private theorem bound_before (W : SparseMismatchWitness a β η) (ha : Digits a D) (hb : b ≠ 0)
    (v : AbsoluteValue K ℝ) (hbv : v b ≤ 1) {J : Finset ℕ} {c : J → K} {j : J}
    {n r : ℕ} (hr : ∀ i < j.val, W.hi n i + 1 ≤ r)
    (hj : ∀ i : J, c i ≠ 0 → i.val ≤ j.val)
    {U P : ℝ} (hu : 1 ≤ U) (hu' : ∀ i : J, v (c i) ≤ U)
    (hp : 0 < P) (hP : (W.hi n j : ℝ) + 1 ≤ P * W.shift n) :
    v (b ^ r * ∑ i ∈ univ.erase j, c i * term W b n i) ≤
      (J.card * (U * (P * D))) * W.shift n := by
  have hd := zero_lt_one.trans_le ha.one_le
  have hu0 := zero_lt_one.trans_le hu
  rw [Finset.mul_sum]
  have he : ((univ.erase j).card : ℝ) ≤ J.card := by
    exact_mod_cast (card_erase_le (s := univ) (a := j)).trans (Fintype.card_coe J).le
  refine (sum_bound v (C := U * (P * W.shift n * D)) ?_).trans ?_
  · intro i hi
    by_cases h : c i = 0
    · rw [h, zero_mul, mul_zero, map_zero]
      positivity
    have hij : i.val < j.val := lt_of_le_of_ne (hj i h)
      (fun heq => (mem_erase.mp hi).1 (Subtype.ext heq))
    rw [mul_left_comm, map_mul]
    exact mul_le_mul (hu' i) ((earlier_le ha hb v hbv _ (hr i hij)).trans
      (mul_le_mul_of_nonneg_right (interval_size W hij.le hP) hd.le)) (v.nonneg _) hu0.le
  · exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ U * (P * W.shift n * D))).trans_eq
      (by ring)

omit [NumberField K] in
private theorem bound_after (W : SparseMismatchWitness a β η) (ha : Digits a D) (hb : b ≠ 0)
    (v : AbsoluteValue K ℝ) (hbv : 1 ≤ v b) {j n r : ℕ} {c : K}
    (hr : r ≤ W.lo n j + 1) {U P : ℝ} (hu : 1 ≤ U) (hc : v c ≤ U)
    (hP : (W.hi n j : ℝ) + 1 ≤ P * W.shift n) :
    v (b ^ r * (c * term W b n j)) ≤ U * (P * D) * W.shift n := by
  rw [mul_left_comm, map_mul]
  refine (mul_le_mul hc ((later_le ha hb v hbv _ hr).trans
    (mul_le_mul_of_nonneg_right (interval_size W le_rfl hP) (zero_le_one.trans ha.one_le)))
      (v.nonneg _) (zero_le_one.trans hu)).trans_eq ?_
  ring

/-- A relation holding frequently with all retained block values nonzero can have
no nonzero coefficient on any of those blocks. This applies to both subspace steps. -/
theorem split_relation (W : SparseMismatchWitness a β η) (ha : Digits a D)
    (w : InfinitePlace K) (hw : 1 < w b) {J : Finset ℕ} {A B C : K} {c : J → K}
    (hf : ∃ᶠ n in atTop, (∀ i : J, term W b n i ≠ 0) ∧
      A * b ^ W.shift n + B + C * initial a b (W.shift n) +
        ∑ i : J, c i * term W b n i = 0) :
    c = 0 := by
  classical
  have hb : b ≠ 0 := by
    rintro rfl
    norm_num at hw
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let F := univ.filter (fun i : J => c i ≠ 0)
  have hF : F.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmax⟩ := F.exists_max_image Subtype.val hF
  have hcj := (mem_filter.mp hj).2
  have hlast (i : J) (h : c i ≠ 0) := hmax i (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨Su, hu⟩ := exists_places hb
  obtain ⟨Sc, hc⟩ := integralAt_family c
  let S := Su ∪ Sc
  let coeff : Option (Option (Option J)) → K :=
    fun i => i.elim A fun k => k.elim B fun t => t.elim C c
  obtain ⟨U, hU, hcoeff⟩ := family_bound S coeff
  obtain ⟨δ, hδ, hcut⟩ := cuts W j
  obtain ⟨P₀, hP₀, he⟩ := W.fixed_endpoint_bound j
  let P := P₀ + 1
  let M := (U + U + U * D) + (J.card + 1) * (U * (P * D))
  have hp : 0 < P := by unfold P; positivity
  have hd := zero_lt_one.trans_le ha.one_le
  have hu0 := zero_lt_one.trans_le hU
  have hM : 1 ≤ M := by
    unfold M
    have h1 : 0 ≤ (J.card + 1 : ℝ) * (U * (P * D)) := by positivity
    linarith [mul_pos hu0 hd]
  have hg := W.shift_tendsto.eventually (growing_gap hw hδ M (weight S + 1))
  obtain ⟨n, ⟨hn, hrel⟩, hcutn, hen, hsn, hgn⟩ :=
    (hf.and_eventually (hcut.and (he.and
      ((W.shift_tendsto.eventually (eventually_ge_atTop 1)).and hg)))).exists
  obtain ⟨r, g, hrg, hδg, hr⟩ := hcutn
  have hs : (1 : ℝ) ≤ W.shift n := by exact_mod_cast hsn
  have hP : (W.hi n j : ℝ) + 1 ≤ P * W.shift n := by unfold P; linarith
  let x := b ^ r * (c j * term W b n j)
  have hx : integralAt S x := by
    intro v hv
    have hvu : v ∉ Su := fun h => hv (mem_union_left _ h)
    have hvc : v ∉ Sc := fun h => hv (mem_union_right _ h)
    dsimp only [x]
    rw [map_mul, map_pow, hu v hvu, one_pow, one_mul, map_mul]
    exact (mul_le_of_le_one_left (v.1.nonneg _) (hc j v hvc)).trans
      (integral_block hu _ _ _ _ v hvu)
  have hM' : U * (P * D) ≤ M := by
    unfold M
    linarith [mul_pos hu0 hd,
      show 0 ≤ (J.card : ℝ) * (U * (P * D)) by positivity]
  have hafter (v : AbsoluteValue K ℝ) (hv : v ∈ places S) (hbv : 1 ≤ v b)
      (t : ℕ) (ht : t ≤ W.lo n j + 1) :
      v (b ^ t * (c j * term W b n j)) ≤ M * W.shift n :=
    (bound_after W ha hb v hbv ht hU
      (hcoeff v hv (some (some (some j)))) hP).trans
        (mul_le_mul_of_nonneg_right hM' (Nat.cast_nonneg _))
  have hvol (v : AbsoluteValue K ℝ) (hv : v ∈ places S) : v x ≤ M * W.shift n := by
    rcases le_total 1 (v b) with h | h
    · exact hafter v hv h r (by omega)
    let core := A * b ^ W.shift n + B + C * initial a b (W.shift n)
    let prev := ∑ i ∈ univ.erase j, c i * term W b n i
    have hneg : x = -(b ^ r * core + b ^ r * prev) := by
      rw [← sum_erase_add _ _ (mem_univ j), ← add_assoc] at hrel
      have eq : c j * term W b n j = -(core + prev) := eq_neg_of_add_eq_zero_left
        (by rw [add_comm]; exact hrel)
      dsimp only [x]
      rw [eq, mul_neg, mul_add]
    have hc0 : v core ≤ (U + U + U * D) * W.shift n :=
      core_bound ha v h (hcoeff v hv none) (hcoeff v hv (some none))
        (hcoeff v hv (some (some none))) _ hs
    have hc1 : v (b ^ r * core) ≤ (U + U + U * D) * W.shift n := by
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) h)).trans hc0
    have hc2 := bound_before W ha hb v h hr hlast hU
      (fun i => hcoeff v hv (some (some (some i)))) hp hP
    rw [hneg, v.map_neg]
    refine (v.add_le _ _).trans ((add_le_add hc1 hc2).trans ?_)
    unfold M
    linarith [show 0 ≤ U * (P * D) * W.shift n by positivity]
  have hwg : w (b ^ g * x) ≤ M * W.shift n := by
    dsimp only [x]
    rw [← mul_assoc, ← pow_add, Nat.add_comm g r]
    exact hafter w.1 (inf_mem S w) hw.le _ hrg.le
  have hx0 := gap_zero w hx (one_le_mul_of_one_le_of_one_le hM hs) hvol hwg (hgn g hδg)
  exact (mul_ne_zero (pow_ne_zero r hb) (mul_ne_zero hcj (hn j))) hx0

end

end Papers.periodic_ar_algebraic_transcendence.FixedBase
