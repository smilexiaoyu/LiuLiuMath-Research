import LiuLiuMath.CRC.Levels
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# From a bound on rational cochain classes to integral stable rank

For a direct limit, an element represented at stage zero is zero only
if it vanishes at every sufficiently large stage. Only this implication
is needed. No compatible splitting over the integers is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Filter
variable {A V L H : Type*} [AddCommGroup L] [AddCommGroup V] [AddCommGroup H]
  [Module ℚ H] [Module.Finite ℚ H]

theorem pullback_surjective [Module.Finite ℤ L] [Module.Free ℤ L]
    (P : V →ₗ[ℤ] L) (M : ℕ → V →ₗ[ℤ] V)
    (cover : ∀ n v, ∃ (k : ℕ) (x : V), k ≠ 0 ∧ P (M n x) = k • v)
    (q : (V →ₗ[ℤ] ℚ) →ₗ[ℚ] H)
    (vanish : ∀ f, q f = 0 → ∀ᶠ n in atTop, ∀ x, f (M n x) = 0)
    (dim : Module.finrank ℚ H ≤ Module.finrank ℤ L) :
    Function.Surjective (q.comp (LinearMap.lcomp ℚ ℚ P)) := by
  let b := Module.Free.chooseBasis ℤ L
  let : Finite (Module.Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ L)
  let e : (Module.Free.ChooseBasisIndex ℤ L → ℚ) ≃ₗ[ℚ] (L →ₗ[ℤ] ℚ) := b.constr ℚ
  let F := q.comp (LinearMap.lcomp ℚ ℚ P)
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro f hf
    obtain ⟨n,hn⟩ := (vanish (f.comp P) hf).exists
    apply LinearMap.ext
    intro v
    obtain ⟨k,x,hk,hx⟩ := cover n v
    have h := hn x
    rw [LinearMap.comp_apply,hx,map_nsmul,nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hk)
  have hl := LinearMap.finrank_le_finrank_of_injective
    (f := F.rangeRestrict.comp e.toLinearMap)
    (fun _ _ h => e.injective (inj (congrArg Subtype.val h)))
  rw [Module.finrank_pi, ← Module.finrank_eq_card_basis b] at hl
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (le_antisymm F.range.finrank_le (dim.trans hl)))

theorem stable_rank_from_classes [Module.Finite ℤ L] [Module.Free ℤ L] [Finite A]
    (P : (A →₀ ℤ) →ₗ[ℤ] L) (onto : Function.Surjective P)
    (M : ℕ → (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ))
    (cover : ∀ n v, ∃ (k : ℕ) (x : A →₀ ℤ), k ≠ 0 ∧ P (M n x) = k • v)
    (preserve : ∀ n x, P x = 0 → P (M n x) = 0)
    (q : ((A →₀ ℤ) →ₗ[ℤ] ℚ) →ₗ[ℚ] H)
    (vanish : ∀ f, q f = 0 → ∀ᶠ n in atTop, ∀ x, f (M n x) = 0)
    (dim : Module.finrank ℚ H ≤ Module.finrank ℤ L) :
    ∃ n, Module.finrank ℤ (M n).range ≤ Module.finrank ℤ L := by
  have surj := pullback_surjective P M cover q vanish dim
  have hall : ∀ᶠ n in atTop, ∀ i : A, ∀ x, P x = 0 → M n x i = 0 := by
    apply eventually_all.mpr
    intro i
    let f : (A →₀ ℤ) →ₗ[ℤ] ℚ :=
      (Int.castAddHom ℚ).toIntLinearMap.comp (Finsupp.lapply i)
    obtain ⟨l,hl⟩ := surj (q f)
    have hz : q (f-l.comp P) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hl.symm
    filter_upwards [vanish _ hz] with n hn
    intro x hx
    have h := hn x
    rw [LinearMap.sub_apply,LinearMap.comp_apply l P,preserve n x hx,map_zero,sub_zero] at h
    exact (Int.cast_eq_zero (α := ℚ)).mp h
  obtain ⟨n,hn⟩ := hall.exists
  obtain ⟨J,hJ⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have incl : (M n).range ≤ ((M n).comp J).range := by
    rintro _ ⟨x,rfl⟩
    refine ⟨P x,?_⟩
    have hx : P (J (P x)-x) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr (LinearMap.congr_fun hJ _)
    have h : M n (J (P x)-x) = 0 := Finsupp.ext fun i => hn i _ hx
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  exact ⟨n,(Submodule.finrank_mono incl).trans (LinearMap.finrank_range_le _)⟩

end LiuLiuMath.CRC
