import Mathlib.GroupTheory.GroupAction.Defs

/-! Actual orbit representatives and transports, with a prescribed root
representative and identity transports at every representative.  These
are produced for the given action, rather than supplied as a normal-form
hypothesis. -/

noncomputable section
open MulAction

namespace RauzyN4.ActionOrbitData

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u

structure System (K X : Type u) [Group K] [MulAction K X] (x₀ : X) where
  Index : Type u
  index : X → Index
  rep : Index → X
  index_rep : ∀ i, index (rep i) = i
  rep_root : rep (index x₀) = x₀
  index_smul : ∀ k : K, ∀ x : X, index (k • x) = index x
  transport : X → K
  transport_smul : ∀ x, transport x • rep (index x) = x
  transport_rep : ∀ i, transport (rep i) = 1

/-- Choose the prescribed point on its orbit and genuine representatives
on every other orbit; transport each representative by the identity. -/
def canonical (K X : Type u) [Group K] [MulAction K X] (x₀ : X) :
    System K X x₀ := by
  classical
  let I := MulAction.orbitRel.Quotient K X
  let index : X → I := Quotient.mk (MulAction.orbitRel K X)
  let rep : I → X := fun i => if i = index x₀ then x₀ else Quotient.out i
  have index_rep : ∀ i, index (rep i) = i := by
    intro i
    by_cases hi : i = index x₀
    · change index (if i = index x₀ then x₀ else Quotient.out i) = i
      rw [if_pos hi]
      exact hi.symm
    · simp only [rep, if_neg hi]
      exact Quotient.out_eq' i
  have witness : ∀ x : X, ∃ k : K, k • rep (index x) = x := by
    intro x
    have he : index x = index (rep (index x)) := (index_rep (index x)).symm
    exact Quotient.exact he
  let transport : X → K := fun x =>
    if x = rep (index x) then 1 else Classical.choose (witness x)
  have transport_smul : ∀ x, transport x • rep (index x) = x := by
    intro x
    by_cases hx : x = rep (index x)
    · simp only [transport, if_pos hx, one_smul]
      exact hx.symm
    · simpa only [transport, if_neg hx] using Classical.choose_spec (witness x)
  have transport_rep : ∀ i, transport (rep i) = 1 := by
    intro i
    have hi : rep i = rep (index (rep i)) := by rw [index_rep]
    exact if_pos hi
  exact {
    Index := I
    index := index
    rep := rep
    index_rep := index_rep
    rep_root := by simp only [rep, if_pos rfl]
    index_smul := fun _ _ => MulAction.orbitRel.Quotient.quotient_smul_eq
    transport := transport
    transport_smul := transport_smul
    transport_rep := transport_rep
  }

end RauzyN4.ActionOrbitData
