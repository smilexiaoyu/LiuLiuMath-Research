import LiuLiuMath.CRC.Words
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Module.Projective

/-!
# Integral factorization of the incidence matrix

A single block of sufficiently small rank forces its populations to factor
through lengths over the integers. No division by a lattice index is made.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC

variable {L V A : Type*} [AddCommGroup L] [AddCommGroup V]

theorem factor_integer [Module.Finite ℤ L] [Module.Free ℤ L]
    [Module.Finite ℤ V] [Module.IsTorsionFree ℤ V]
    (P : V →ₗ[ℤ] L) (M : V →ₗ[ℤ] V) (B : L →+ L)
    (onto : Function.Surjective P) (inj : Function.Injective B)
    (comm : ∀ x, P (M x) = B (P x))
    (rank : Module.finrank ℤ M.range ≤ Module.finrank ℤ L) :
    ∃ C : L →ₗ[ℤ] V, ∀ x, C (P x) = M x := by
  obtain ⟨J,hJ⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (v : L) : P (J v) = v := LinearMap.congr_fun hJ v
  have trivialKer (y : V) (hy : P y = 0) : M y = 0 := by
    by_contra hn
    let g : (L × ℤ) →ₗ[ℤ] M.range :=
      (AddMonoidHom.mk' (fun t : L × ℤ => M.rangeRestrict (J t.1 + t.2 • y)) (by
        intro x z
        rw [Prod.fst_add, Prod.snd_add, map_add J, add_smul, add_add_add_comm, map_add])).toIntLinearMap
    have hg : Function.Injective g := by
      apply (injective_iff_map_eq_zero g).mpr
      rintro ⟨v,n⟩ h
      have h₀ : M (J v + n • y) = 0 := congrArg Subtype.val h
      have hv := congrArg P h₀
      rw [comm, map_add, map_zsmul, hy, smul_zero, add_zero, split, map_zero] at hv
      have he := inj (hv.trans (map_zero B).symm)
      subst v
      rw [map_zero, zero_add, map_zsmul] at h₀
      exact Prod.ext rfl ((smul_eq_zero.mp h₀).resolve_right hn)
    have hl := (LinearMap.finrank_le_finrank_of_injective hg).trans rank
    rw [Module.finrank_prod, Module.finrank_self] at hl
    exact (Nat.not_succ_le_self _) hl
  refine ⟨M.comp J, fun x => ?_⟩
  have h := trivialKer (J (P x) - x) (by rw [map_sub, split, sub_self])
  rw [map_sub] at h
  exact sub_eq_zero.mp h

def incidence (σ : A → List A) : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.lift _ ℤ A (fun i => pop (σ i))

def lengthMap (ℓ : A → L) : (A →₀ ℤ) →ₗ[ℤ] L := Finsupp.lift L ℤ A ℓ

lemma length_pop (ℓ : A → L) (w : List A) : lengthMap ℓ (pop w) = total ℓ w := by
  induction w with
  | nil => simp [total,pop]
  | cons i w ih =>
    rw [pop, map_add, ih, total]
    simp [lengthMap, Finsupp.lift_apply]

lemma length_onto (ℓ : A → L) (h : AddSubgroup.closure (Set.range ℓ) = ⊤) :
    Function.Surjective (lengthMap ℓ) := by
  intro v
  have hv : v ∈ AddSubgroup.closure (Set.range ℓ) := h.symm ▸ AddSubgroup.mem_top _
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨Finsupp.single i 1, by simp [lengthMap,Finsupp.lift_apply]⟩
  | zero => exact ⟨0,map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add ..⟩
  | neg x _ hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨-a,map_neg ..⟩

theorem counts_of_rank [Finite A] [Module.Finite ℤ L] [Module.Free ℤ L]
    (ℓ : A → L) (gen : AddSubgroup.closure (Set.range ℓ) = ⊤)
    (B : L →+ L) (inj : Function.Injective B) (σ : A → List A)
    (lengths : ∀ i, total ℓ (σ i) = B (ℓ i))
    (rank : Module.finrank ℤ (incidence σ).range ≤ Module.finrank ℤ L) :
    ∃ C : L →+ (A →₀ ℤ), ∀ i, C (ℓ i) = pop (σ i) := by
  have comm : (lengthMap ℓ).comp (incidence σ) = B.toIntLinearMap.comp (lengthMap ℓ) := by
    apply Finsupp.lhom_ext
    intro i n
    change lengthMap ℓ (incidence σ (Finsupp.single i n)) = B (lengthMap ℓ (Finsupp.single i n))
    have h₁ : incidence σ (Finsupp.single i n) = n • pop (σ i) := by
      simp [incidence,Finsupp.lift_apply]
    have h₂ : lengthMap ℓ (Finsupp.single i n) = n • ℓ i := by
      simp [lengthMap,Finsupp.lift_apply]
    rw [h₁,h₂,map_zsmul,length_pop,lengths,map_zsmul]
  obtain ⟨C,hC⟩ := factor_integer (lengthMap ℓ) (incidence σ) B (length_onto ℓ gen) inj
    (LinearMap.congr_fun comm) rank
  exact ⟨C.toAddMonoidHom,fun i => by
    simpa [lengthMap,incidence,Finsupp.lift_apply] using hC (Finsupp.single i 1)⟩

end LiuLiuMath.CRC
