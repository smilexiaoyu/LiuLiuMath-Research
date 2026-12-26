-- SPDX-License-Identifier: Apache-2.0
-- ATG P2, companion sources for the manuscript by Chunqing Liu and Chuyu Liu.
-- Based on the ATG-LocalGlobal archive of 2026-12-23. See source-index.md.
module

public import ATG.Separation
public import P2.Localization
public import P2.Marked

/-! P2 statements in the notation of the manuscript. No numerical example
or fixed auxiliary format enters the general equivalences. -/

public section
noncomputable section
open ATG ATG.Local ATG.Tran ATG.Series
namespace ATG.P2

variable {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
variable {X Y : i → j → k → ℤ} {W D : ℕ}

/-- W can be any positive denominator feasible at all completions.
The gcd is specified by ATG.Local.dvd_localProduct_iff. -/
theorem divisibility (hw : 0 < W) (h : Everywhere W X Y)
    (hn : (spectrum X Y).Nonempty) :
    productAt W X Y ∣ localProduct X Y ∧ localProduct X Y ∣ minimum X Y := by
  refine ⟨(dvd_localProduct_iff _).mpr ?_, localProduct_dvd (minimum_spec hn).1⟩
  intro d hd
  exact (everywhere_product hw h hd.1).mp (everywhere_of_all (allPrimes_of_feas hd.2))

theorem descent_iff (hw : 0 < W) (h : Everywhere W X Y)
    (hn : (spectrum X Y).Nonempty) :
    Descent X Y ↔ productAt W X Y = localProduct X Y := by
  have hb := productAt_positive W X Y
  constructor
  · intro e
    apply Nat.dvd_antisymm (divisibility hw h hn).1
    apply (allPrimes_iff hb).mp
    have he := (everywhere_product hw h hb).mpr dvd_rfl
    intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    exact e p _ hb (he p)
  · intro he p hp d hd hdloc
    apply (atPrime_iff hp.out hn hd).mpr
    rw [← localProduct_val hp.out hn, ← he, productAt_val hw h hp.out]
    exact (padic_iff hw (h p) hd).mp hdloc

/-- Theorem 2.1, including the numerical and logical equivalences. -/
theorem obstruction_chain (hw : 0 < W) (h : Everywhere W X Y)
    (hn : (spectrum X Y).Nonempty) :
    (productAt W X Y ∣ localProduct X Y ∧ localProduct X Y ∣ minimum X Y) ∧
    (Descent X Y ↔ productAt W X Y = localProduct X Y) ∧
    (LocalGlobal X Y ↔ localProduct X Y = minimum X Y) ∧
    (LocalGlobal X Y ↔ GcdClosed X Y) ∧
    (ExactEverywhere X Y ↔ Descent X Y ∧ LocalGlobal X Y) ∧
    (ExactEverywhere X Y ↔ productAt W X Y = minimum X Y) := by
  refine ⟨divisibility hw h hn, descent_iff hw h hn, (product_eq_minimum_iff hn).symm,
    localGlobal_iff_gcdClosed, ?_, (product_eq_global hw h hn).symm⟩
  rw [localGlobal_iff_gcdClosed]
  exact two_obstructions hn

/-- No extra local feasibility hypothesis is needed for Theorem 2.1. -/
theorem obstructions_of_nonempty (hn : (spectrum X Y).Nonempty) :
    let B := productAt (minimum X Y) X Y
    let G := localProduct X Y
    let M := minimum X Y
    (B ∣ G ∧ G ∣ M) ∧ (Descent X Y ↔ B = G) ∧ (LocalGlobal X Y ↔ G = M) ∧
    (LocalGlobal X Y ↔ GcdClosed X Y) ∧
    (ExactEverywhere X Y ↔ Descent X Y ∧ LocalGlobal X Y) ∧
    (ExactEverywhere X Y ↔ B = M) := by
  have hm := (minimum_spec hn).1
  exact obstruction_chain hm.1 (everywhere_of_all (allPrimes_of_feas hm.2)) hn

/-- No spectrum nonemptiness assumption. -/
theorem vacuity :
    ExactEverywhere X Y ↔
      (¬ ∃ d, 0 < d ∧ Everywhere d X Y) ∨ (Descent X Y ∧ LocalGlobal X Y) := by
  rw [localGlobal_iff_gcdClosed]
  exact exact_everywhere_iff

theorem diagonal_values :
    productAt 1 sixSource sixTarget = 1 ∧
    localProduct sixSource sixTarget = 1 ∧ minimum sixSource sixTarget = 2 := by
  have e := everywhere_of_all six_local
  exact ⟨Nat.eq_one_of_dvd_one ((everywhere_product Nat.one_pos e Nat.one_pos).mp e),
    six_product, six_counterexample.2.2.2⟩

/-- Positive-denominator version of the existential equivalence in Theorem 4.1. -/
theorem common_iff (hd : 0 < D) :
    D ∈ spectrum X Y ↔ CommonSeries D X Y :=
  ⟨fun h => common_series_iff.mp h.2, fun h => ⟨hd, common_series_iff.mpr h⟩⟩

/-- Theorem 4.1 stated for each fixed rational coefficient table. -/
theorem fixed_series_iff (hd : 0 < D) (T : Word i → Word j → Word k → ℚ)
    (hz : T [] [] [] ≠ 0) :
    (∃ N : Mark ℤ i j k, N.Solves D X Y ∧ N.out [] [] [] ≠ 0 ∧
      ∀ u v w, (N.out u v w : ℚ) = T u v w) ↔
    (∀ (p : ℕ) [_hp : Fact p.Prime], ∃ M : Mark ℤ_[p] i j k, M.Solves D X Y ∧
      ∀ u v w, (T u v w : ℚ_[p]) = ((M.out u v w : ℤ_[p]) : ℚ_[p])) := by
  refine ⟨?_, common_series_marked hd T hz⟩
  rintro ⟨N,hn,_,he⟩ p hp
  refine ⟨N.map (Int.castRingHom ℤ_[p]), hn.map _, ?_⟩
  intro u v w
  rw [← he]
  simp only [Mark.map_out, Int.coe_castRingHom, Rat.cast_intCast, PadicInt.coe_intCast]

/-- Theorem 5.1 for a specified rational solution and its own set of places. -/
theorem fixed_reference_iff (hd : 0 < D) {M : Mark ℚ i j k} (hm : M.Solves D X Y)
    (hz : M.out [] [] [] ≠ 0) :
    (∃ N : Mark ℤ i j k, N.Solves D X Y ∧ N.out [] [] [] ≠ 0 ∧
      ∀ u v w, (N.out u v w : ℚ) = M.out u v w) ↔
    (∀ (p : ℕ) [_hp : Fact p.Prime], p ∈ places M → Compatible M D X Y p) := by
  refine ⟨?_, finite_reference_marked hd hm hz⟩
  rintro ⟨N,hn,hnz,he⟩ p hp _
  refine ⟨N.map (Int.castRingHom ℤ_[p]), hn.map _, ?_, ?_⟩
  · rw [Mark.map_out]
    exact Int.cast_ne_zero.mpr hnz
  · apply shortEq_iff.mpr
    funext u v w
    rw [Mark.map_out, Mark.map_out, Mark.map_out, ← he]
    simp only [Int.coe_castRingHom, map_intCast]

/-- The purely rational test in Section 5. This states the equivalence for
a given reference. It makes no assertion about finding a reference. -/
theorem fixed_reference_integral_iff (hd : 0 < D) {M : Mark ℚ i j k}
    (hm : M.Solves D X Y) (hz : M.out [] [] [] ≠ 0) :
    (∀ (p : ℕ) [_hp : Fact p.Prime], p ∈ places M → Compatible M D X Y p) ↔
      ∀ u v w, ∃ n : ℤ, M.out u v w = (n : ℚ) := by
  constructor
  · intro h u v w
    obtain ⟨N, _, _, he⟩ := (fixed_reference_iff hd hm hz).mpr h
    exact ⟨N.out u v w, (he u v w).symm⟩
  · intro h
    exact (fixed_reference_iff hd hm hz).mp (integral_output_marked hd hm hz h)

/-- Existential form with the integer left hand side and a positive D. -/
theorem finite_iff (hd : 0 < D) :
    Feas D X Y ↔ ∃ M : Mark ℚ i j k, M.Solves D X Y ∧ M.out [] [] [] ≠ 0 ∧
      ∀ (p : ℕ) [_hp : Fact p.Prime], p ∈ places M → Compatible M D X Y p :=
  (qfeas_iff hd).symm.trans (finite_compatible_iff hd)

end ATG.P2
