import Mathlib.Algebra.Module.CharacterModule

/-! The coefficient group in R148 section 11 is the existing rational
circle.  Mathlib's character-separation theorem applies to every abelian
group, including torsion groups and groups that are not finitely generated.

This file only packages the algebraic detection and extension statements.
It makes no claim about a universal coefficient or Alexander comparison.
-/

noncomputable section
namespace RauzyN4.R148InjectiveCogenerator

set_option autoImplicit false
set_option Elab.async false

universe u v

/-- The additive coefficient group `ℚ / ℤ`, with its canonical `ℤ`-module. -/
abbrev QZ : Type := AddCircle (1 : ℚ)

/-- The existing rational-circle instance supplies integer divisibility. -/
def qz_divisible : DivisibleBy QZ ℤ := inferInstance

/-- Divisibility implies Baer's actual ideal-extension condition. -/
theorem qz_baer : Module.Baer ℤ QZ :=
  Module.Baer.of_divisible QZ

/-- The precise module injectivity used for coefficient extension. -/
theorem qz_module_injective : Module.Injective ℤ QZ :=
  qz_baer.injective

/-- The same coefficient is an injective object of integer modules. -/
theorem qz_moduleCat_injective :
    CategoryTheory.Injective (ModuleCat.of ℤ QZ) :=
  (Module.injective_iff_injective_object ℤ QZ).mp qz_module_injective

/-- The same coefficient is an injective object of abelian groups. -/
theorem qz_addCommGrpCat_injective :
    CategoryTheory.Injective (AddCommGrpCat.of QZ) :=
  AddCommGrpCat.injective_of_divisible QZ

section Detection

variable {A : Type u} [AddCommGroup A]

/-- View Mathlib's additive rational-circle character as an integer-linear map. -/
def characterToLinear (c : CharacterModule A) : A →ₗ[ℤ] QZ :=
  (show A →+ AddCircle (1 : ℚ) from c).toIntLinearMap

@[simp] theorem characterToLinear_apply (c : CharacterModule A) (a : A) :
    characterToLinear c a = c a := rfl

/-- Every nonzero element is detected by an actual integer-linear character. -/
theorem exists_qz_linear_apply_ne_zero {a : A} (ha : a ≠ 0) :
    ∃ χ : A →ₗ[ℤ] QZ, χ a ≠ 0 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
  exact ⟨characterToLinear c, by simpa only [characterToLinear_apply] using hc⟩

/-- Vanishing of all rational-circle evaluations detects a zero element. -/
theorem eq_zero_of_qz_linear_apply {a : A}
    (h : ∀ χ : A →ₗ[ℤ] QZ, χ a = 0) : a = 0 := by
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  simpa only [characterToLinear_apply] using h (characterToLinear c)

/-- The concrete R148 cogenerator implication `Hom_ℤ(A, ℚ/ℤ) = 0 ⇒ A = 0`. -/
theorem subsingleton_of_qz_linearHom_eq_zero
    (h : ∀ χ : A →ₗ[ℤ] QZ, χ = 0) : Subsingleton A := by
  have hz (a : A) : a = 0 := by
    apply eq_zero_of_qz_linear_apply
    intro χ
    rw [h χ]
    rfl
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- Zero integer-linear dual and zero abelian group are equivalent. -/
theorem qz_linearHom_eq_zero_iff :
    (∀ χ : A →ₗ[ℤ] QZ, χ = 0) ↔ Subsingleton A := by
  constructor
  · exact subsingleton_of_qz_linearHom_eq_zero
  · intro h χ
    letI : Subsingleton A := h
    ext a
    have ha : a = 0 := Subsingleton.elim _ _
    simp only [ha, map_zero, LinearMap.zero_apply]

/-- Typeclass form for use when the character group has already been killed. -/
theorem qz_linearHom_subsingleton_iff :
    Subsingleton (A →ₗ[ℤ] QZ) ↔ Subsingleton A := by
  constructor
  · intro h
    letI : Subsingleton (A →ₗ[ℤ] QZ) := h
    exact subsingleton_of_qz_linearHom_eq_zero (fun χ => Subsingleton.elim χ 0)
  · intro h
    have hz := qz_linearHom_eq_zero_iff.mpr h
    exact ⟨fun χ ψ => (hz χ).trans (hz ψ).symm⟩

/-- Explicit zero-element form, without introducing a `Subsingleton` instance. -/
theorem eq_zero_of_qz_linearHom_eq_zero
    (h : ∀ χ : A →ₗ[ℤ] QZ, χ = 0) (a : A) : a = 0 := by
  letI : Subsingleton A := subsingleton_of_qz_linearHom_eq_zero h
  exact Subsingleton.elim _ _

end Detection

section Maps

variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]

/-- Injectivity supplies actual extensions across arbitrary injective maps.
The source and target may inhabit universes larger than the coefficient group. -/
theorem qz_extension_property (f : A →ₗ[ℤ] B) (hf : Function.Injective f)
    (χ : A →ₗ[ℤ] QZ) : ∃ ψ : B →ₗ[ℤ] QZ, ψ.comp f = χ :=
  qz_baer.extension_property f hf χ

/-- Rational-circle characters also detect zero maps, so inclusion maps are
not replaced by an unrelated comparison of groups. -/
theorem linearMap_eq_zero_of_qz_postcomp_eq_zero (f : A →ₗ[ℤ] B)
    (h : ∀ χ : B →ₗ[ℤ] QZ, χ.comp f = 0) : f = 0 := by
  ext a
  apply eq_zero_of_qz_linear_apply
  intro χ
  have heq := LinearMap.congr_fun (h χ) a
  exact heq

end Maps

end RauzyN4.R148InjectiveCogenerator
