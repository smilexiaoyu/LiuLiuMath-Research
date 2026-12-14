/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Fixed relations extracted from finite subspace covers

This is the elementary extraction step used after each application of the
Subspace Theorem. A predicate `p` preserves a previously selected common
subsequence, including both required nonzero mismatch witnesses.

No Diophantine approximation theorem is assumed or proved in this module.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

open Filter
open scoped BigOperators

/-- After finitely many coordinates have been chosen, their nonzero support
can be fixed on a frequent set without losing a previous predicate `p`. -/
theorem exists_frequently_fixed_nonzero_support
    {K ι γ : Type*} [Zero K] [Finite ι]
    {l : Filter γ} {x : γ → ι → K} {p : γ → Prop}
    (hp : ∃ᶠ n in l, p n) :
    ∃ J : Finset ι, ∃ᶠ n in l, p n ∧ ∀ i, i ∈ J ↔ x n i ≠ 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let support (n : γ) : Finset ι := Finset.univ.filter fun i => x n i ≠ 0
  have hfreq : ∃ᶠ n in l, ∃ J ∈ (Finset.univ : Finset ι).powerset,
      p n ∧ ∀ i, i ∈ J ↔ x n i ≠ 0 := hp.mono fun n hn => by
    refine ⟨support n, Finset.mem_powerset.mpr (Finset.subset_univ _), hn, ?_⟩
    intro i
    simp [support]
  obtain ⟨J, _, hJ⟩ := (frequently_exists_finset (Finset.univ : Finset ι).powerset).1 hfreq
  exact ⟨J, hJ⟩

/-- Two simultaneously nonzero coordinates remain in the fixed support.
In particular the resulting coordinate type has cardinality at least two,
as required for the second application of the Subspace Theorem. -/
theorem exists_frequently_fixed_nonzero_support_of_two
    {K ι γ : Type*} [Zero K] [Finite ι]
    {l : Filter γ} {x : γ → ι → K} {p : γ → Prop} {i₀ i₁ : ι}
    (hne : i₀ ≠ i₁) (hp : ∃ᶠ n in l, p n ∧ x n i₀ ≠ 0 ∧ x n i₁ ≠ 0) :
    ∃ J : Finset ι, i₀ ∈ J ∧ i₁ ∈ J ∧ 2 ≤ J.card ∧
      ∃ᶠ n in l, p n ∧ ∀ i, i ∈ J ↔ x n i ≠ 0 := by
  classical
  obtain ⟨J, hJ⟩ := exists_frequently_fixed_nonzero_support (x := x) hp
  obtain ⟨n, hn⟩ := hJ.exists
  have hi₀ : i₀ ∈ J := (hn.2 i₀).2 hn.1.2.1
  have hi₁ : i₁ ∈ J := (hn.2 i₁).2 hn.1.2.2
  have hsub : ({i₀, i₁} : Finset ι) ⊆ J := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hi₀
    · exact hi₁
  have hcard : 2 ≤ J.card := by
    simpa [hne] using Finset.card_le_card hsub
  exact ⟨J, hi₀, hi₁, hcard, hJ.mono fun n hn => ⟨hn.1.1, hn.2⟩⟩

/-- A finite cover by proper subspaces gives one fixed nonzero linear
functional vanishing frequently, while retaining the predicate `p`. -/
theorem exists_ne_zero_dual_frequently_of_finite_cover
    {K V γ : Type*} [Field K] [AddCommGroup V] [Module K V]
    {l : Filter γ} {x : γ → V} {p : γ → Prop}
    (hp : ∃ᶠ n in l, p n)
    (T : Finset (Submodule K V)) (hT : ∀ W ∈ T, W ≠ ⊤)
    (hcover : ∀ᶠ n in l, p n → ∃ W ∈ T, x n ∈ W) :
    ∃ f : Module.Dual K V, f ≠ 0 ∧ ∃ᶠ n in l, p n ∧ f (x n) = 0 := by
  classical
  have hcovered : ∃ᶠ n in l, ∃ W ∈ T, p n ∧ x n ∈ W :=
    (hp.and_eventually hcover).mono fun n hn => by
      obtain ⟨W, hWT, hxW⟩ := hn.2 hn.1
      exact ⟨W, hWT, hn.1, hxW⟩
  obtain ⟨W, hWT, hWfreq⟩ := (frequently_exists_finset T).1 hcovered
  obtain ⟨f, hf, hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (hT W hWT))
  exact ⟨f, hf, hWfreq.mono fun n hn => ⟨hn.1, hker hn.2⟩⟩

/-- Coordinate form of the finite-cover extraction, with coefficients in
the base field of the subspaces. The coefficient vector is fixed and nonzero. -/
theorem exists_ne_zero_relation_frequently_of_finite_cover
    {K ι γ : Type*} [Field K] [Fintype ι]
    {l : Filter γ} {x : γ → ι → K} {p : γ → Prop}
    (hp : ∃ᶠ n in l, p n)
    (T : Finset (Submodule K (ι → K))) (hT : ∀ W ∈ T, W ≠ ⊤)
    (hcover : ∀ᶠ n in l, p n → ∃ W ∈ T, x n ∈ W) :
    ∃ c : ι → K, c ≠ 0 ∧ ∃ᶠ n in l, p n ∧ ∑ i, c i * x n i = 0 := by
  classical
  obtain ⟨f, hf, hfreq⟩ := exists_ne_zero_dual_frequently_of_finite_cover hp T hT hcover
  let c : ι → K := fun i => f (Pi.single i 1)
  have hdecomp (y : ι → K) : y = ∑ i, y i • Pi.single i (1 : K) := by
    ext j
    simp [Pi.single_apply, mul_ite]
  have heval (y : ι → K) : f y = ∑ i, c i * y i := by
    calc
      f y = f (∑ i, y i • Pi.single i (1 : K)) := congrArg f (hdecomp y)
      _ = ∑ i, y i * c i := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [c, smul_eq_mul]
      _ = ∑ i, c i * y i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hc : c ≠ 0 := by
    intro hc0
    apply hf
    apply LinearMap.ext
    intro y
    change f y = 0
    rw [heval]
    simp [hc0]
  exact ⟨c, hc, hfreq.mono fun n hn => ⟨hn.1, (heval (x n)).symm.trans hn.2⟩⟩

/-- A strict subsequence version for natural-number indices. In particular,
it preserves two nonzero block conditions encoded together in `p`. -/
theorem exists_ne_zero_relation_subsequence_of_finite_cover
    {K ι : Type*} [Field K] [Fintype ι]
    {x : ℕ → ι → K} {p : ℕ → Prop}
    (hp : ∃ᶠ n in atTop, p n)
    (T : Finset (Submodule K (ι → K))) (hT : ∀ W ∈ T, W ≠ ⊤)
    (hcover : ∀ᶠ n in atTop, p n → ∃ W ∈ T, x n ∈ W) :
    ∃ (c : ι → K) (ρ : ℕ → ℕ), c ≠ 0 ∧ StrictMono ρ ∧
      ∀ n, p (ρ n) ∧ ∑ i, c i * x (ρ n) i = 0 := by
  obtain ⟨c, hc, hfreq⟩ := exists_ne_zero_relation_frequently_of_finite_cover hp T hT hcover
  obtain ⟨ρ, hρ, hρrel⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨c, ρ, hc, hρ, hρrel⟩

end

end Papers.periodic_ar_algebraic_transcendence
