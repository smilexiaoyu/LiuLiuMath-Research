import RauzyN4.SurfacePresentationNormalForm
import RauzyN4.NonorientablePresentation

/-! Exact free basis of the actual integer-character kernel. This upgrades
an abstract Nielsen-Schreier conclusion to a constructed group equivalence. -/
noncomputable section
namespace RauzyN4.SurfaceExactKernel
open SurfacePresentationGoal SurfaceFreeShift SurfacePresentationMaps
open SurfacePresentationReturn SurfacePresentationKernel SurfacePresentationNormalForm
open FreeKernelPerfectExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {A : Type*} (twisted : Bool) (w : FreeGroup A)

def kernelCoordinates : (exponent twisted w).ker →* F A :=
  (kernelLeft (action twisted w)).comp (kernelIntoModel twisted w)

theorem kernelCoordinates_bijective : Function.Bijective (kernelCoordinates twisted w) := by
  refine ⟨(kernelLeft_injective _).comp (kernelIntoModel_injective twisted w),?_⟩
  intro u
  let x := backToPresentation twisted w (SemidirectProduct.inl u)
  have he : intoModel twisted w x = SemidirectProduct.inl u :=
    DFunLike.congr_fun (into_after_return twisted w) (SemidirectProduct.inl u)
  have hx : x ∈ (exponent twisted w).ker := by
    change SemidirectProduct.rightHom (intoModel twisted w x) = 1
    rw [he]
    rfl
  refine ⟨⟨x,hx⟩,?_⟩
  change (intoModel twisted w x).left = u
  rw [he]
  rfl

def kernelEquivFree : (exponent twisted w).ker ≃* F A :=
  MulEquiv.ofBijective (kernelCoordinates twisted w) (kernelCoordinates_bijective twisted w)

def explicitKernelBasis : FreeGroupBasis (Basis A) (exponent twisted w).ker :=
  FreeGroupBasis.ofRepr (kernelEquivFree twisted w)

/-- The all-squares presentation is genuinely equivalent, not just mapped. -/
theorem twisted_after_square :
    (NonorientablePresentation.intoTwisted w).comp (NonorientablePresentation.fromTwisted w) =
      MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro a
  cases a with
  | inl z =>
    cases z <;> simp [NonorientablePresentation.intoTwisted_of,
      NonorientablePresentation.fromTwisted_of,
      NonorientablePresentation.intoTwistedGenerator,NonorientablePresentation.fromTwistedGenerator,
      sourceT,sourceB,NonorientablePresentation.squareT,NonorientablePresentation.squareB]
  | inr a =>
    simp [NonorientablePresentation.intoTwisted_of,NonorientablePresentation.fromTwisted_of,
      NonorientablePresentation.intoTwistedGenerator,NonorientablePresentation.fromTwistedGenerator,
      sourceA,NonorientablePresentation.squareA]

def squareEquivTwisted : SquareGroup w ≃* SurfaceGroup true w where
  toFun := NonorientablePresentation.intoTwisted w
  invFun := NonorientablePresentation.fromTwisted w
  left_inv x := DFunLike.congr_fun (NonorientablePresentation.return_after_into w) x
  right_inv x := DFunLike.congr_fun (twisted_after_square w) x
  map_mul' := (NonorientablePresentation.intoTwisted w).map_mul

def squareEquivModel : SquareGroup w ≃* Model true w :=
  (squareEquivTwisted w).trans (presentationEquivModel true w)

end RauzyN4.SurfaceExactKernel
