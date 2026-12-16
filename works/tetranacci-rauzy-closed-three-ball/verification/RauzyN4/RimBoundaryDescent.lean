import RauzyN4.CanonicalRimUniversal

/-! Universal descent from the ACTUAL boundary circle using the raw benchmark
relation. No classification of its equivalence classes is assumed. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.RimBoundaryDescent
open CanonicalRim
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X : Type*} [TopologicalSpace X]
def rawValue (f : C(Circle,X)) (b : X) (z : Disk) : X :=
  if hz : ‖(z:ℂ)‖ = 1 then f ⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩ else b

@[simp] theorem rawValue_circle (f : C(Circle,X)) (b : X) (z : Circle) :
    rawValue f b (diskOfCircle z) = f z := by
  unfold rawValue
  split_ifs with h
  · apply congrArg f
    apply Circle.ext
    rfl
  · exact False.elim (h z.norm_coe)

@[simp] theorem rawValue_bdy (f : C(Circle,X)) (b : X) (a : ℝ) :
    rawValue f b (Complex.ClosedUnitDisc.bdyPtOfReal a) = f (Real.fourierChar a) :=
  rawValue_circle f b (Real.fourierChar a)

variable (R : Disk → Disk → Prop) (hR : BoundaryOnly R) (f : C(Circle,X)) (b : X)
variable (hf : ∀ x y, R x y → rawValue f b x = rawValue f b y)

theorem factorsThroughRim (b : X)
    (hf : ∀ x y, R x y → rawValue f b x = rawValue f b y) : Function.FactorsThrough f (rimCircleMap R hR) := by
  intro z w he
  have hgen := (boundary_identification_exact R hR z w).mp he
  have hs : ∀ x y, Relation.EqvGen R x y → rawValue f b x = rawValue f b y := by
    intro x y h
    induction h with
    | rel x y h => exact hf x y h
    | refl x => rfl
    | symm x y h ih => exact ih.symm
    | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz
  simpa only [rawValue_circle] using hs (diskOfCircle z) (diskOfCircle w) hgen

def descend : C(↥(rim R hR),X) :=
  (rimCircleMap_quotient R hR).lift f (factorsThroughRim R hR f b hf)

theorem descend_original_point (z : Circle) :
    descend R hR f b hf (rimCircleMap R hR z) = f z :=
  congrArg (fun g : C(Circle,X) => g z)
    ((rimCircleMap_quotient R hR).lift_comp f (factorsThroughRim R hR f b hf))

end RauzyN4.RimBoundaryDescent
