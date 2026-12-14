/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.LocalProducts
import Papers.periodic_ar_algebraic_transcendence.NumberTheory.FiniteCover
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace

/-!
# A single distinguished form in the relative subspace theorem

The points and the resulting relation are over the ground number field. The form is
allowed coefficients from a number field extension with a compatible complex embedding.
At all other places the forms are the coordinate projections.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence.FixedBase

public section

open NumberField Height Finset

open Filter Module

variable {K F ι : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [Algebra.IsAlgebraic K F]

private theorem extend_places (φ : K →+* ℂ) (ψ : F →+* ℂ)
    (hψ : ∀ x, ψ (algebraMap K F x) = φ x) (S : Finset (FinitePlace K)) :
    ∃ e : AbsoluteValue K ℝ → AbsoluteValue F ℝ,
      e (InfinitePlace.mk φ).1 = (InfinitePlace.mk ψ).1 ∧
        ∀ v ∈ places S, (e v).LiesOver v := by
  classical
  let w := (InfinitePlace.mk φ).1
  let u := (InfinitePlace.mk ψ).1
  have h0 : u.LiesOver w := by
    refine ⟨AbsoluteValue.ext fun x => ?_⟩
    change ‖ψ (algebraMap K F x)‖ = ‖φ x‖
    rw [hψ]
  have hex (v : AbsoluteValue K ℝ) :
      ∃ a : AbsoluteValue F ℝ, (v = w → a = u) ∧ (v ∈ places S → a.LiesOver v) := by
    by_cases hv : v = w
    · subst v
      exact ⟨u, fun _ => rfl, fun _ => h0⟩
    by_cases hs : v ∈ places S
    · have hl : ∃ a : AbsoluteValue F ℝ, a.LiesOver v := by
        rcases hs with ⟨t, rfl⟩ | ⟨t, _, rfl⟩
        · obtain ⟨a, ha⟩ := InfinitePlace.comap_surjective (K := F) t
          exact ⟨a.1, ⟨congrArg Subtype.val ha⟩⟩
        · obtain ⟨a, ha⟩ := nonempty_setOf_liesOver_finitePlace_mk F t.maximalIdeal
          have ht : a.LiesOver t.1 := (congrArg Subtype.val t.mk_maximalIdeal) ▸ ha
          exact ⟨a, ht⟩
      exact ⟨hl.choose, fun h => (hv h).elim, fun _ => hl.choose_spec⟩
    exact ⟨u, fun _ => rfl, fun h => (hs h).elim⟩
  choose e he using hex
  exact ⟨e, (he w).1 rfl, fun v hv => (he v).2 hv⟩

/-- The relative, single-form version of the subspace theorem, followed by finite-cover
extraction. The extra predicate records a previously selected frequent set. -/
theorem affine_relation [Fintype ι] [DecidableEq ι] (hι : 2 ≤ Fintype.card ι)
    (φ : K →+* ℂ) (ψ : F →+* ℂ) (hψ : ∀ x, ψ (algebraMap K F x) = φ x)
    (S : Finset (FinitePlace K)) (k : ι) (L : Dual F (ι → F))
    (hL : L (Pi.single k 1) ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {x : ℕ → ι → K} {p : ℕ → Prop} (hp : ∃ᶠ n in atTop, p n)
    (hx : ∀ n, p n → x n ≠ 0) (hint : ∀ n i, integralAt S (x n i))
    (hprod : ∀ᶠ n in atTop, p n →
      ‖ψ (L (fun i => algebraMap K F (x n i)))‖ ^ (InfinitePlace.mk φ).mult *
        cofactor S (InfinitePlace.mk φ) k (x n) ≤ mulHeight (x n) ^ (-ε)) :
    ∃ c : ι → K, c ≠ 0 ∧ ∃ᶠ n in atTop, p n ∧ ∑ i, c i * x n i = 0 := by
  obtain ⟨e, he0, he⟩ := extend_places φ ψ hψ S
  let w := InfinitePlace.mk φ
  obtain ⟨T, hT, hcov⟩ := NumberField.schmidt_subspace_theorem hι univ S e
    (fun v _ => he v.1 (inf_mem S v)) (fun v hv => he v.1 (fin_mem hv))
    (forms w.1 k L) (fun _ _ => forms_independent _ _ _ hL _)
    (fun _ _ => forms_independent _ _ _ hL _) hε
  refine exists_ne_zero_relation_frequently_of_finite_cover hp T hT ?_
  filter_upwards [hprod] with n hn hpn
  apply hcov (x n) (hx n hpn)
  have hem (v : AbsoluteValue K ℝ) (hv : v ∈ places S) (t : K) :
      e v (algebraMap K F t) = v t :=
    DFunLike.congr_fun (he v hv).under_eq t
  rw [NumberField.approxProd_def]
  change volume S (fun v => ∏ i, e v (forms w.1 k L v i
    (fun j => algebraMap K F (x n j))) / (⨆ j, v (x n j))) ≤ _
  rw [factor_volume w k L e hem]
  have h0 : e w.1 = (InfinitePlace.mk ψ).1 := he0
  rw [h0]
  exact normalized_bound (hx n hpn) (hint n)
    (mul_nonneg (pow_nonneg ((InfinitePlace.mk ψ).1.nonneg _) _)
      (cofactor_nonneg _ _ _ _)) (hn hpn)

end

end Papers.periodic_ar_algebraic_transcendence.FixedBase
