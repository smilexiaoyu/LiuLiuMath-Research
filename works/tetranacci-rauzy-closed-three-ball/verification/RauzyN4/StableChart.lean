import RauzyN4.Algebra

/-! An actual coordinate homeomorphism of the original stable hyperplane
with three-dimensional real coordinate space. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4

abbrev R3Coordinates := Fin 3 → ℝ

def stableChart : stablePlane ≃ₜ R3Coordinates where
  toFun x := ![(x : R4) 0,(x : R4) 1,(x : R4) 2]
  invFun y := ⟨![y 0,y 1,y 2,-y 0-y 1-y 2],by simp [stablePlane,total]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have hx : (x : R4) 0+(x : R4) 1+(x : R4) 2+(x : R4) 3=0 := x.property
    fin_cases i <;> simp <;> linarith
  right_inv y := by funext i; fin_cases i <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : stablePlane => (x : R4) 0)
      exact (continuous_apply 0).comp continuous_subtype_val
    · change Continuous (fun x : stablePlane => (x : R4) 1)
      exact (continuous_apply 1).comp continuous_subtype_val
    · change Continuous (fun x : stablePlane => (x : R4) 2)
      exact (continuous_apply 2).comp continuous_subtype_val
  continuous_invFun := by fun_prop

end RauzyN4
