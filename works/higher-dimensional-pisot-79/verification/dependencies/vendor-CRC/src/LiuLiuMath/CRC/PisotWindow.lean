import LiuLiuMath.CRC.Offsets
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Localization.Integer

/-!
# Contracting windows from the nonprincipal embeddings

The lattice may have denominators in the number field. Clear one common
denominator on the finite alphabet, then use generation to clear it on
the entire lattice. The norm of the tuple of all other embeddings is
the internal size, including the empty tuple in degree one.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Tiles
open NumberField
open scoped nonZeroDivisors Classical

variable {L T A K : Type*} [AddCommGroup L] [AddAction L T] [Field K]

/-- The diagonal map with the physical coordinate removed. -/
def otherEmbeddings (ι : K →+* ℂ) : K →+* ({φ : K →+* ℂ // φ ≠ ι} → ℂ) where
  toFun x φ := φ.val x
  map_one' := funext fun φ => map_one φ.val
  map_zero' := funext fun φ => map_zero φ.val
  map_add' x y := funext fun φ => map_add φ.val x y
  map_mul' x y := funext fun φ => map_mul φ.val x y

variable [NumberField K] [Finite A] (S : Tiles L T A)
include S

/-- Any field-valued additive coordinate has uniformly bounded denominators. -/
theorem clear_length_denominators (f : L →+ K) :
    ∃ d : K, d ≠ 0 ∧ ∀ v, IsIntegral ℤ (d * f v) := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (𝓞 K)⁰ (fun i => f (S.ℓ i))
  refine ⟨algebraMap (𝓞 K) K b.val,
    RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero b.property), ?_⟩
  intro v
  have hv : v ∈ AddSubgroup.closure (Set.range S.ℓ) := S.gen.symm ▸ AddSubgroup.mem_top _
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨a,ha⟩ := hb i
    rw [Algebra.smul_def] at ha
    rw [← ha]
    exact a.isIntegral_coe
  | zero => rw [map_zero,mul_zero]; exact isIntegral_zero
  | add x y _ _ hx hy => rw [map_add,mul_add]; exact hx.add hy
  | neg x _ hx => rw [map_neg,mul_neg]; exact hx.neg

/-- A bounded region for all embeddings cuts out a finite subset of the lattice. -/
theorem finite_embedding_box (f : L →+ K) (hf : Function.Injective f) (B : ℝ) :
    {v | ∀ φ : K →+* ℂ, ‖φ (f v)‖ ≤ B}.Finite := by
  obtain ⟨d,hd,hi⟩ := S.clear_length_denominators f
  let g : L → K := fun v => d * f v
  have hg : Function.Injective g := fun _ _ h => hf (mul_left_cancel₀ hd h)
  let C := ‖fun φ : K →+* ℂ => φ d‖
  refine Set.Finite.of_finite_image (f := g) ?_ hg.injOn
  refine (Embeddings.finite_of_norm_le K ℂ (C * B)).subset ?_
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨hi v,fun φ => ?_⟩
  change ‖φ (d * f v)‖ ≤ C * B
  rw [map_mul,norm_mul]
  exact mul_le_mul (norm_le_pi_norm (fun ψ : K →+* ℂ => ψ d) φ) (hv φ)
    (norm_nonneg _) (norm_nonneg _)

/-- Field coordinates are normalized only at the physical embedding.
The action at every other embedding and the finite window follow. -/
def internalOfNumberField (ι : K →+* ℂ) (α : K) (hα : ι α = (S.ρ : ℂ))
    (hconj : ∀ φ : K →+* ℂ, φ ≠ ι → ‖φ α‖ < 1)
    (f : L →+ K) (c : ℂ) (hc : c ≠ 0)
    (hphysical : ∀ v, ι (f v) = c * (S.D.len v : ℂ)) : Internal S where
  size v := ‖otherEmbeddings ι (f v)‖
  r := ‖otherEmbeddings ι α‖
  nonneg := norm_nonneg _
  lt := (pi_norm_lt_iff one_pos).mpr fun φ => hconj φ.val φ.property
  add x y := by rw [map_add,map_add]; exact norm_add_le _ _
  sub x y := by rw [map_sub,map_sub]; exact norm_sub_le _ _
  contract v := by
    have he : f (S.B v) = α * f v := by
      apply ι.injective
      rw [hphysical,S.scale,Complex.ofReal_mul,map_mul,hα,hphysical,mul_left_comm]
    rw [he,map_mul]
    exact norm_mul_le _ _
  finite R := by
    have hf : Function.Injective f := by
      intro x y h
      have e := congrArg ι h
      rw [hphysical,hphysical] at e
      exact S.D.faithful (Complex.ofReal_injective (mul_left_cancel₀ hc e))
    refine (S.finite_embedding_box f hf (max ‖c‖ R)).subset ?_
    rintro v ⟨hv,hr⟩ φ
    by_cases he : φ = ι
    · rw [he,hphysical,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg c) hv.le).trans (le_max_left ..)
    · exact (norm_le_pi_norm (otherEmbeddings ι (f v)) ⟨φ,he⟩).trans
        (hr.trans (le_max_right ..))

end LiuLiuMath.CRC.Tiles
