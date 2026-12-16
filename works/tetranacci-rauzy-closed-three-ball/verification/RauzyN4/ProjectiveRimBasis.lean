import RauzyN4.ProjectiveRimHomeomorph
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-! Bijectivity of the EXISTING edge evaluation, not a new chosen map.
The inverse-path convention is explicit and its winding number is -1. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ProjectiveRimBasis
open CanonicalRim CanonicalRimStandard ClosedRimEdges RimTraversal
open ProjectiveRimGeometry
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def geometricGroupEquiv : FundamentalGroup Rim (nBase 1) ≃* FundamentalGroup Circle (1:Circle) :=
  fundamentalGroupMulEquivOfHomotopyEquiv originalHomeomorph.toHomotopyEquiv
    (nBase 1) 1 originalHomeomorph_base

/-- The SAME complete actual edge path becomes the explicit one-turn loop. -/
theorem original_edge_path :
    ((nArc 1 (0:Fin 1) 0 1).map originalHomeomorph.continuous).cast
      originalHomeomorph_base.symm originalHomeomorph_base.symm = Hatcher.Circle.loopOfInt 1 := by
  apply Path.ext
  funext t
  simp only [Path.cast_coe,Path.map_coe,Function.comp_apply,nArc_apply]
  rw [originalHomeomorph_point]
  norm_num [Hatcher.Circle.loopOfInt,Hatcher.Circle.expMap,Real.fourierChar_apply']

theorem geometricGroupEquiv_edge :
    geometricGroupEquiv (cClass 1 (0:Fin 1)) = oneTurnClass⁻¹ := by
  change FundamentalGroup.mapOfEq (originalHomeomorph : C(Rim,Circle))
    originalHomeomorph_base (cClass 1 (0:Fin 1)) = _
  rw [FundamentalGroup.mapOfEq_apply]
  change (Path.Homotopic.Quotient.mk
    (((nArc 1 (0:Fin 1) 0 1).symm.map originalHomeomorph.continuous).cast
      originalHomeomorph_base.symm originalHomeomorph_base.symm) : FundamentalGroup Circle 1) = _
  rw [← Path.map_symm,Path.cast_symm,original_edge_path]
  rfl

def windingEquiv : FundamentalGroup Rim (nBase 1) ≃* Multiplicative ℤ :=
  geometricGroupEquiv.trans Hatcher.Circle.fundamentalGroupEquivInt

theorem winding_original_edge : windingEquiv (cClass 1 (0:Fin 1)) = Multiplicative.ofAdd (-1:ℤ) := by
  change Hatcher.Circle.fundamentalGroupEquivInt (geometricGroupEquiv (cClass 1 (0:Fin 1))) = _
  rw [geometricGroupEquiv_edge,map_inv]
  have hg : Hatcher.Circle.fundamentalGroupEquivInt oneTurnClass = Multiplicative.ofAdd (1:ℤ) :=
    congrArg Multiplicative.ofAdd Hatcher.Circle.windingNumberFun_loopOfInt_one
  rw [hg]
  rfl

def reverseIntegers : Multiplicative ℤ ≃* Multiplicative ℤ where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := fun a b => by simp [mul_comm]

def freeIntegerEquiv : FreeGroup (Fin 1) ≃* Multiplicative ℤ :=
  (FreeGroup.mulEquivIntOfUnique (α := Fin 1)).trans reverseIntegers

theorem freeInteger_generator : freeIntegerEquiv (FreeGroup.of (0:Fin 1)) = Multiplicative.ofAdd (-1:ℤ) := by
  simp [freeIntegerEquiv,reverseIntegers,FreeGroup.mulEquivIntOfUnique,FreeGroup.equivIntOfUnique]

/-- Full map identity; no free-basis, generation or no-extra-relation premise. -/
theorem original_evaluation_diagram :
    windingEquiv.toMonoidHom.comp (ClosedRimEvaluation.nonorientable 1) =
      freeIntegerEquiv.toMonoidHom := by
  apply FreeGroup.ext_hom
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change windingEquiv (ClosedRimEvaluation.nonorientable 1 (FreeGroup.of 0)) = _
  rw [ClosedRimEvaluation.nonorientable_c,winding_original_edge]
  exact freeInteger_generator.symm

/-- The actual missing basis condition is now proved for the first nonorientable
closed model, with the EXACT evaluation used by the accepted relator theorem. -/
theorem original_evaluation_bijective : Function.Bijective (ClosedRimEvaluation.nonorientable 1) := by
  have he : ∀ w, windingEquiv (ClosedRimEvaluation.nonorientable 1 w) = freeIntegerEquiv w :=
    fun w => congrArg (fun f : FreeGroup (Fin 1) →* Multiplicative ℤ => f w) original_evaluation_diagram
  constructor
  · intro x y h
    apply freeIntegerEquiv.injective
    rw [← he x,← he y,h]
  · intro y
    obtain ⟨w,hw⟩ := freeIntegerEquiv.surjective (windingEquiv y)
    exact ⟨w,windingEquiv.injective ((he w).trans hw)⟩

def originalBasis : FreeGroup (Fin 1) ≃* FundamentalGroup Rim (nBase 1) :=
  MulEquiv.ofBijective (ClosedRimEvaluation.nonorientable 1) original_evaluation_bijective

theorem originalBasis_is_existing_evaluation :
    originalBasis.toMonoidHom = ClosedRimEvaluation.nonorientable 1 := rfl

end RauzyN4.ProjectiveRimBasis
