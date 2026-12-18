import Moments

namespace SmoothWords

/-! A *checkable* sufficient finite-graph certificate for the frequency input.
No 33-level table or universal potential is assumed true in this file. -/

structure Arc (State : Type) where
  src : State
  dst : State
  length : Int
  bias : Int

inductive Walk {State : Type} (edge : Arc State → Prop) :
    State → State → Int → Int → Prop
  | empty (s : State) : Walk edge s s 0 0
  | cons {e : Arc State} {t : State} {l b : Int} (he : edge e)
      (tail : Walk edge e.dst t l b) :
      Walk edge e.src t (e.length+l) (e.bias+b)

/-- Verified dual certificate: every edge obeys the same potential-difference
inequality, so it telescopes along *all* paths. -/
theorem walk_charge {State : Type} {edge : Arc State → Prop}
    (v : State → Int)
    (he : ∀ e, edge e → 6270 * e.bias ≤ e.length + v e.dst - v e.src)
    {x y : State} {L B : Int} (h : Walk edge x y L B) :
    6270 * B ≤ L + v y - v x := by
  induction h with
  | empty s => omega
  | @cons e t l b good _ ih =>
    have hh := he e good
    omega

/-- Pairing the two signs does not require any symmetry assumption. -/
theorem walk_neg_charge {State : Type} {edge : Arc State → Prop}
    (v : State → Int)
    (he : ∀ e, edge e → -(6270 * e.bias) ≤ e.length + v e.dst - v e.src)
    {x y : State} {L B : Int} (h : Walk edge x y L B) :
    -(6270 * B) ≤ L + v y - v x := by
  induction h with
  | empty s => omega
  | @cons e t l b good _ ih =>
    have hh := he e good
    omega

/-- Arbitrary bounded end loss disappears once 20 L >= 6250 A.
This is stated only as a theorem about supplied arithmetic bounds. -/
theorem absorb_frequency_error {L B A : Int}
    (up : 6270*B ≤ L+A) (dn : -(6270*B) ≤ L+A) (long : 6250*A ≤ 20*L) :
    6250*B ≤ L ∧ -(6250*B) ≤ L := by omega

theorem rao33_strict_slack : (6270:Nat)*4403 < 27627163 := by decide
theorem rao32_too_coarse : (6250:Nat)*(2*3845003-7688497) > 7688497 := by decide

#print axioms walk_charge
#print axioms walk_neg_charge
#print axioms absorb_frequency_error
#print axioms rao33_strict_slack
#print axioms rao32_too_coarse
end SmoothWords
