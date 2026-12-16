import RauzyN4.OriginalCollarlessM1Certified
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SemidirectProduct

/-! Literal one-relator targets. Nothing here assumes a free kernel, an
embedding, a surface classification, or the absence of perfect subgroups.
These quotient groups cover both orientable and nonorientable standard words.
Their identification with actual C0 surface fundamental groups remains separate. -/
noncomputable section
namespace RauzyN4.SurfacePresentationGoal
open EndImageFillingGoal
set_option autoImplicit false
set_option Elab.async false

abbrev Letters (A : Type*) := Bool ⊕ A

def t {A : Type*} : FreeGroup (Letters A) := FreeGroup.of (Sum.inl false)
def b {A : Type*} : FreeGroup (Letters A) := FreeGroup.of (Sum.inl true)
def extras {A : Type*} : FreeGroup A →* FreeGroup (Letters A) := FreeGroup.map Sum.inr

def relator {A : Type*} (twisted : Bool) (w : FreeGroup A) : FreeGroup (Letters A) :=
  t * b * t⁻¹ * (if twisted then b else b⁻¹) * extras w

abbrev SurfaceGroup {A : Type*} (twisted : Bool) (w : FreeGroup A) :=
  PresentedGroup ({relator twisted w} : Set (FreeGroup (Letters A)))

def squareRelator {A : Type*} (w : FreeGroup A) : FreeGroup (Letters A) :=
  t ^ 2 * b ^ 2 * extras w

abbrev SquareGroup {A : Type*} (w : FreeGroup A) :=
  PresentedGroup ({squareRelator w} : Set (FreeGroup (Letters A)))

def FrozenSurfacePresentationGoal : Prop :=
  ∀ (A : Type) (twisted : Bool) (w : FreeGroup A),
    NoPerfectSubgroups (SurfaceGroup twisted w)

def FrozenSurfaceKernelGoal : Prop :=
  ∀ (A : Type) (twisted : Bool) (w : FreeGroup A),
    ∃ chi : SurfaceGroup twisted w →* Multiplicative ℤ,
      Function.Surjective chi ∧ IsFreeGroup chi.ker ∧
      ∃ sectionMap : Multiplicative ℤ →* SurfaceGroup twisted w,
        chi.comp sectionMap = MonoidHom.id _

def FrozenSquarePresentationGoal : Prop :=
  ∀ (A : Type) (w : FreeGroup A), NoPerfectSubgroups (SquareGroup w)

end RauzyN4.SurfacePresentationGoal
