import RBPhaseLength
import Mathlib.Analysis.Complex.Trigonometric

namespace RationalBase

noncomputable def realUnitExp (x : ℝ) : UnitPhase :=
  ⟨Units.mk0 (Complex.exp ((x:ℂ)*Complex.I)) (Complex.exp_ne_zero _),
    Complex.norm_exp_ofReal_mul_I x⟩

@[simp] theorem phaseValue_realUnitExp (x : ℝ) :
    phaseValue (realUnitExp x)=Complex.exp ((x:ℂ)*Complex.I) := rfl

theorem phaseValue_injective : Function.Injective phaseValue := by
  intro x y h
  exact Subtype.ext (Units.ext h)

theorem realUnitExp_zero : realUnitExp 0=1 := by
  apply phaseValue_injective
  rw [phaseValue_realUnitExp]
  change Complex.exp (((0:ℝ):ℂ)*Complex.I)=1
  simp

theorem realUnitExp_add (x y : ℝ) : realUnitExp (x+y)=realUnitExp x*realUnitExp y := by
  apply phaseValue_injective
  change phaseValue (realUnitExp (x+y)) = phaseValue (realUnitExp x)*phaseValue (realUnitExp y)
  rw [phaseValue_realUnitExp,phaseValue_realUnitExp,phaseValue_realUnitExp,
    Complex.ofReal_add,add_mul,Complex.exp_add]

/-- For arbitrary real θ, χ(t)=exp(i θ t) on rational arguments.
This controls all real frequencies, not only rational ones. -/
noncomputable def realFrequency (θ : ℝ) : ℚ →+ Additive UnitPhase where
  toFun t := Additive.ofMul (realUnitExp (θ*(t:ℝ)))
  map_zero' := by
    change realUnitExp (θ*((0:ℚ):ℝ))=1
    rw [Rat.cast_zero,mul_zero,realUnitExp_zero]
  map_add' x y := by
    change realUnitExp (θ*((x+y:ℚ):ℝ))=realUnitExp (θ*(x:ℝ))*realUnitExp (θ*(y:ℝ))
    rw [Rat.cast_add,mul_add,realUnitExp_add]

#print axioms realFrequency
end RationalBase
