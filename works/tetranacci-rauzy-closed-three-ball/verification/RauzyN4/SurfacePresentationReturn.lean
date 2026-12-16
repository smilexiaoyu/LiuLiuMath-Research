import RauzyN4.SurfacePresentationMaps

/-! Construct a map BACK to the literal presented group. The equivariance
condition needed by the semidirect product is proved from the one relator. -/
noncomputable section
namespace RauzyN4.SurfacePresentationReturn
open SurfacePresentationGoal SurfaceFreeShift SurfacePresentationMaps GroupIntertwining
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {A : Type*} (twisted : Bool) (w : FreeGroup A)

def kernelEvaluation : F A →* SurfaceGroup twisted w :=
  FreeGroup.lift (fun s => match s with
    | none => sourceB twisted w
    | some (k,a) => sourceT twisted w ^ k * sourceA twisted w a * (sourceT twisted w ^ k)⁻¹)

@[simp] theorem kernelEvaluation_meridian :
    kernelEvaluation twisted w meridian = sourceB twisted w := FreeGroup.lift_apply_of

@[simp] theorem kernelEvaluation_letter (k : ℤ) (a : A) :
    kernelEvaluation twisted w (letter k a) =
      sourceT twisted w ^ k * sourceA twisted w a * (sourceT twisted w ^ k)⁻¹ :=
  FreeGroup.lift_apply_of

@[simp] theorem kernelEvaluation_layer_zero (u : FreeGroup A) :
    kernelEvaluation twisted w (layer 0 u) = sourceWord twisted w u := by
  have he : (kernelEvaluation twisted w).comp (layer 0) =
      FreeGroup.lift (sourceA twisted w) := by
    apply FreeGroup.ext_hom
    intro a
    change kernelEvaluation twisted w (letter 0 a) = sourceA twisted w a
    simp
  exact DFunLike.congr_fun he u

theorem kernelEvaluation_shift (u : F A) :
    kernelEvaluation twisted w (shift twisted w u) =
      sourceT twisted w * kernelEvaluation twisted w u * (sourceT twisted w)⁻¹ := by
  have he : (kernelEvaluation twisted w).comp (shift twisted w).toMonoidHom =
      (MulAut.conj (sourceT twisted w)).toMonoidHom.comp (kernelEvaluation twisted w) := by
    apply FreeGroup.ext_hom
    intro a
    cases a with
    | none =>
      change kernelEvaluation twisted w (forward twisted w meridian) =
        sourceT twisted w * kernelEvaluation twisted w meridian * (sourceT twisted w)⁻¹
      rw [forward_meridian,map_mul,map_inv,kernelEvaluation_layer_zero,
        kernelEvaluation_meridian,source_conjugation]
      cases twisted <;> simp
    | some p =>
      rcases p with ⟨k,a⟩
      change kernelEvaluation twisted w (forward twisted w (letter k a)) =
        sourceT twisted w * kernelEvaluation twisted w (letter k a) * (sourceT twisted w)⁻¹
      rw [forward_letter,kernelEvaluation_letter,kernelEvaluation_letter]
      have hpow : sourceT twisted w ^ (k+1) = sourceT twisted w * sourceT twisted w ^ k := by
        rw [show k+1 = 1+k by omega,zpow_add,zpow_one]
      rw [hpow]
      group
  exact DFunLike.congr_fun he u

def backToPresentation : Model twisted w →* SurfaceGroup twisted w :=
  SemidirectProduct.lift (kernelEvaluation twisted w) (cyclicHom (sourceT twisted w))
    (by
      intro n
      apply MonoidHom.ext
      intro u
      exact conjugation_zpow (kernelEvaluation twisted w) (shift twisted w)
        (sourceT twisted w) (kernelEvaluation_shift twisted w) (Multiplicative.toAdd n) u)

/-- No statement about the original quotient being free-by-cyclic is an input. -/
theorem return_after_into :
    (backToPresentation twisted w).comp (intoModel twisted w) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro a
  cases a with
  | inl z =>
    cases z <;> simp [intoModel_of,modelGenerator,T,B,backToPresentation,
      cyclicHom,kernelEvaluation_meridian,sourceT,sourceB]
  | inr a =>
    simp [intoModel_of,modelGenerator,backToPresentation,kernelEvaluation_letter,sourceA]

theorem intoModel_injective : Function.Injective (intoModel twisted w) := by
  intro x y hxy
  have hx := DFunLike.congr_fun (return_after_into twisted w) x
  have hy := DFunLike.congr_fun (return_after_into twisted w) y
  exact hx.symm.trans ((congrArg (backToPresentation twisted w) hxy).trans hy)

end RauzyN4.SurfacePresentationReturn
