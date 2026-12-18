import RBHullUnique
import RBHullExistence
import RBWordFrequencies

open scoped Topology
open Set Filter MeasureTheory

namespace RationalBase

/-- Both genuine closed language hulls are minimal and uniquely ergodic. The
alphabet has the discrete topology; the probability is Borel and invariant
under the usual shift. -/
theorem Base.rationalBaseJoint_dynamics_5_1 (b : Base) (hc : Nat.Coprime b.p b.q)
    (m : Nat) [NeZero m] :
    letI : TopologicalSpace (ZMod m) := ⊥
    let x := b.digitResidues m
    (∀ y : WindowHull (I:=Nat) x,DenseRange (fun j : Nat=>(hullStep x)^[j] y)) ∧
      HasUniqueInvariantProbability (I:=Nat) x ∧
    (∀ y : WindowHull (I:=Int) x,DenseRange (fun j : Nat=>(hullStep x)^[j] y)) ∧
      HasUniqueInvariantProbability (I:=Int) x := by
  letI : TopologicalSpace (ZMod m) := ⊥
  letI : DiscreteTopology (ZMod m) := ⟨rfl⟩
  let x := b.digitResidues m
  have hx : HasUniformOffsetFrequencies x := b.digitResidues_uniform_offset_frequencies hc m
  letI : Nonempty (WindowHull (I:=Nat) x) := windowHull_nat_nonempty x
  letI : Nonempty (WindowHull (I:=Int) x) := windowHull_int_nonempty x
  exact ⟨windowHull_minimal finiteWindows_nat x hx.recurrent,
    windowHull_unique_probability finiteWindows_nat x hx (windowHull_exists_prob x),
    windowHull_minimal finiteWindows_int x hx.recurrent,
    windowHull_unique_probability finiteWindows_int x hx (windowHull_exists_prob x)⟩

#print axioms Base.rationalBaseJoint_dynamics_5_1
#print axioms hullShiftHomeomorphInt
end RationalBase
