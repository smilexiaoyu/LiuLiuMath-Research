import RauzyN4.FreeKernelPerfectExclusion

/-! The product-of-squares quotient is handled by an explicit Tietze
change of generators a=t, b=t^-1*c. Both relation checks and the return
map on every original generator are proved. -/
noncomputable section
namespace RauzyN4.NonorientablePresentation
open SurfacePresentationGoal SurfacePresentationMaps SurfacePresentationReturn
open FreeKernelPerfectExclusion EndImageFillingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {A : Type*} (w : FreeGroup A)

def squareT : SquareGroup w := PresentedGroup.of (Sum.inl false)
def squareB : SquareGroup w := PresentedGroup.of (Sum.inl true)
def squareA (a : A) : SquareGroup w := PresentedGroup.of (Sum.inr a)
def squareWord (u : FreeGroup A) : SquareGroup w := FreeGroup.lift (squareA w) u

theorem square_relation : squareT w ^ 2 * squareB w ^ 2 * squareWord w w = 1 := by
  let m := PresentedGroup.mk ({squareRelator w} : Set (FreeGroup (Letters A)))
  have he : m.comp extras = FreeGroup.lift (squareA w) := by
    apply FreeGroup.ext_hom
    intro a
    rfl
  have h := PresentedGroup.one_of_mem (rels := ({squareRelator w} : Set (FreeGroup (Letters A))))
    (Set.mem_singleton (squareRelator w))
  change m (t ^ 2 * SurfacePresentationGoal.b ^ 2 * extras w) = 1 at h
  have ht : m t = squareT w := rfl
  have hb : m SurfacePresentationGoal.b = squareB w := rfl
  have hw : m (extras w) = squareWord w w := DFunLike.congr_fun he w
  simpa only [map_mul,map_pow,ht,hb,hw] using h

def intoTwistedGenerator : Letters A → SurfaceGroup true w
  | Sum.inl false => sourceT true w
  | Sum.inl true => (sourceT true w)⁻¹ * sourceB true w
  | Sum.inr a => sourceA true w a

theorem intoTwisted_relation : FreeGroup.lift (intoTwistedGenerator w) (squareRelator w) = 1 := by
  have hw : FreeGroup.lift (intoTwistedGenerator w) (extras w) = sourceWord true w w :=
    lift_extras _ _
  simp only [squareRelator,map_mul,map_pow,SurfacePresentationGoal.t,SurfacePresentationGoal.b,
    FreeGroup.lift_apply_of,intoTwistedGenerator,hw]
  calc
    _ = sourceT true w * sourceB true w * (sourceT true w)⁻¹ * sourceB true w * sourceWord true w w := by simp only [pow_two]; group
    _ = 1 := source_relation true w

def intoTwisted : SquareGroup w →* SurfaceGroup true w :=
  PresentedGroup.toGroup (f := intoTwistedGenerator w)
    (by intro r hr; rcases Set.mem_singleton_iff.mp hr with rfl; exact intoTwisted_relation w)

@[simp] theorem intoTwisted_of (a : Letters A) :
    intoTwisted w (PresentedGroup.of a) = intoTwistedGenerator w a := PresentedGroup.toGroup.of _

def fromTwistedGenerator : Letters A → SquareGroup w
  | Sum.inl false => squareT w
  | Sum.inl true => squareT w * squareB w
  | Sum.inr a => squareA w a

theorem fromTwisted_relation : FreeGroup.lift (fromTwistedGenerator w) (relator true w) = 1 := by
  have hw : FreeGroup.lift (fromTwistedGenerator w) (extras w) = squareWord w w := lift_extras _ _
  simp only [relator,ite_true,map_mul,map_inv,SurfacePresentationGoal.t,SurfacePresentationGoal.b,
    FreeGroup.lift_apply_of,fromTwistedGenerator,hw]
  calc
    _ = squareT w ^ 2 * squareB w ^ 2 * squareWord w w := by simp only [pow_two]; group
    _ = 1 := square_relation w

def fromTwisted : SurfaceGroup true w →* SquareGroup w :=
  PresentedGroup.toGroup (f := fromTwistedGenerator w)
    (by intro r hr; rcases Set.mem_singleton_iff.mp hr with rfl; exact fromTwisted_relation w)

@[simp] theorem fromTwisted_of (a : Letters A) :
    fromTwisted w (PresentedGroup.of a) = fromTwistedGenerator w a := PresentedGroup.toGroup.of _

theorem return_after_into : (fromTwisted w).comp (intoTwisted w) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro a
  cases a with
  | inl z =>
    cases z <;> simp [intoTwisted_of,fromTwisted_of,intoTwistedGenerator,fromTwistedGenerator,
      sourceT,sourceB,squareT,squareB]
  | inr a =>
    simp [intoTwisted_of,fromTwisted_of,intoTwistedGenerator,fromTwistedGenerator,sourceA,squareA]

theorem intoTwisted_injective : Function.Injective (intoTwisted w) := by
  intro x y hxy
  have hx := DFunLike.congr_fun (return_after_into w) x
  have hy := DFunLike.congr_fun (return_after_into w) y
  exact hx.symm.trans ((congrArg (fromTwisted w) hxy).trans hy)

theorem original_frozen_goal : FrozenSquarePresentationGoal := by
  intro A w
  exact noPerfect_of_injective (intoTwisted w) (intoTwisted_injective w)
    (FreeKernelPerfectExclusion.original_frozen_goal A true w)

end RauzyN4.NonorientablePresentation
