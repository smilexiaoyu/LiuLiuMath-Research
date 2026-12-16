import RauzyN4.NonorientablePresentation
import RauzyN4.SurfacePresentationKernel

/-! All standard CLOSED surface group words, with no bound on genus.
The words are literal FreeGroup products, not pre-labelled good groups.
Identification with a topological surface's pi1 is NOT silently assumed. -/
noncomputable section
namespace RauzyN4.StandardSurfaceModels
open SurfacePresentationGoal EndImageFillingGoal OriginalKernelImageDetection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

def handleWord (n : ℕ) : FreeGroup (Fin n × Bool) :=
  (List.ofFn (fun i : Fin n =>
    FreeGroup.of (i,false) * FreeGroup.of (i,true) *
      (FreeGroup.of (i,false))⁻¹ * (FreeGroup.of (i,true))⁻¹)).prod

def crosscapWord (n : ℕ) : FreeGroup (Fin n) :=
  (List.ofFn (fun i : Fin n => FreeGroup.of i ^ 2)).prod

/-- Genus n+1, with a leading commutator and n more handle commutators. -/
abbrev Orientable (n : ℕ) := SurfaceGroup false (handleWord n)

/-- Nonorientable genus n+2, as a literal product of n+2 squares. -/
abbrev Nonorientable (n : ℕ) := SquareGroup (crosscapWord n)

abbrev Projective := PresentedGroup ({FreeGroup.of () ^ 2} : Set (FreeGroup Unit))

/-- The two low-complexity exceptional closed surfaces are included. -/
inductive Kind
  | sphere
  | projective
  | orientable (extraHandles : ℕ)
  | nonorientable (extraCrosscaps : ℕ)

def GroupOf : Kind → Type
  | .sphere => PUnit
  | .projective => Projective
  | .orientable n => Orientable n
  | .nonorientable n => Nonorientable n

instance groupOfGroup (k : Kind) : Group (GroupOf k) := by
  cases k <;> dsimp only [GroupOf] <;> infer_instance

theorem orientable_noPerfect (n : ℕ) : NoPerfectSubgroups (Orientable n) :=
  FreeKernelPerfectExclusion.original_frozen_goal _ false (handleWord n)

theorem nonorientable_noPerfect (n : ℕ) : NoPerfectSubgroups (Nonorientable n) :=
  NonorientablePresentation.original_frozen_goal _ (crosscapWord n)

theorem projective_noPerfect : NoPerfectSubgroups Projective := by
  let e := FreeGroup.mulEquivIntOfUnique (α := Unit)
  letI : Group.IsSolvable (FreeGroup Unit) :=
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  letI : Group.IsSolvable Projective :=
    Group.isSolvable_of_surjective (f := PresentedGroup.mk _) (PresentedGroup.mk_surjective _)
  exact noPerfectSubgroups_of_solvable Projective

/-- Arbitrary subgroups are tested, including infinitely generated ones. -/
theorem every_standard_model_noPerfect (k : Kind) : NoPerfectSubgroups (GroupOf k) := by
  cases k with
  | sphere => exact noPerfectSubgroups_of_solvable PUnit
  | projective => exact projective_noPerfect
  | orientable n => exact orientable_noPerfect n
  | nonorientable n => exact nonorientable_noPerfect n

theorem every_perfect_map_is_trivial (k : Kind) (P : Type*) [Group P]
    (hp : commutator P = ⊤) (f : P →* GroupOf k) : f = 1 :=
  perfect_hom_eq_one hp (every_standard_model_noPerfect k) f

end RauzyN4.StandardSurfaceModels
