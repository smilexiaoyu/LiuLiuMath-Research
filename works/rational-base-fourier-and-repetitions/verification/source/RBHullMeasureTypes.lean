import RBWindowHull
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open scoped Topology
open Set Filter MeasureTheory

namespace RationalBase

def HasInvariantProbability {A I : Type*} [AddCommMonoidWithOne I]
    [TopologicalSpace A] (x : Nat→A) : Prop :=
  let Y := WindowHull (I:=I) x
  letI : MeasurableSpace Y := borel Y
  ∃ μ : Measure Y,IsProbabilityMeasure μ ∧ MeasurePreserving (hullStep x) μ μ

def HasUniqueInvariantProbability {A I : Type*} [AddCommMonoidWithOne I]
    [TopologicalSpace A] (x : Nat→A) : Prop :=
  let Y := WindowHull (I:=I) x
  letI : MeasurableSpace Y := borel Y
  ∃! μ : Measure Y,IsProbabilityMeasure μ ∧ MeasurePreserving (hullStep x) μ μ

def hullShiftHomeomorphInt {A : Type*} [TopologicalSpace A] (x : Nat→A) :
    WindowHull (I:=Int) x ≃ₜ WindowHull (I:=Int) x where
  toFun := hullStep x
  invFun := fun y=>⟨fun a=>y.val (-1+a),windowHull_shift x (-1) y⟩
  left_inv := by
    intro y
    apply Subtype.ext
    funext a
    change y.val (1+(-1+a))=y.val a
    rw [←add_assoc,show (1:Int)+(-1)=0 by decide,zero_add]
  right_inv := by
    intro y
    apply Subtype.ext
    funext a
    change y.val (-1+(1+a))=y.val a
    rw [←add_assoc,show (-1:Int)+1=0 by decide,zero_add]
  continuous_toFun := hullStep_continuous x
  continuous_invFun := by
    have h : Continuous (fun (y : WindowHull (I:=Int) x) (a : Int) => y.val (-1+a)) :=
      continuous_pi (fun a => (continuous_apply (-1+a)).comp continuous_subtype_val)
    exact h.subtype_mk _

#print axioms hullShiftHomeomorphInt
end RationalBase
