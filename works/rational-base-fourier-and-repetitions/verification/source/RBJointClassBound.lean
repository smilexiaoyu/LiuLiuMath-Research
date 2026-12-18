import RBJointClass
import RBJointTailCount
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace RationalBase.Base

def jointPatternAt (b : Base) {k H m : Nat} (u : JointState k H m) (target : Fin k→ZMod m)
    (n : Nat) : Prop :=
  ∀ i, (b.digitSum (n+(u.1 i).val):ZMod m)+u.2 i=target i

noncomputable def jointClassCount (b : Base) {k H m : Nat} (u : JointState k H m)
    (target : Fin k→ZMod m) (d w X L : Nat) : Nat := by
  classical
  exact ((Finset.range L).filter (fun j => (X+j)%b.p^d=w ∧ b.jointPatternAt u target (X+j))).card

def commonResidueRequest {k m : Nat} (target lowSums : Fin k→ZMod m) (i : Fin k) : Prop :=
  ∀ j,target j-lowSums j=target i-lowSums i

noncomputable instance commonResidueRequestDecidable {k m : Nat} (target lowSums : Fin k→ZMod m)
    (i : Fin k) : Decidable (commonResidueRequest target lowSums i) := Classical.propDecidable _

noncomputable def classReferenceProbability {k m : Nat} (target lowSums : Fin k→ZMod m)
    (i : Fin k) : ℝ := by
  classical
  exact if commonResidueRequest target lowSums i then (m:ℝ)⁻¹ else 0

theorem joint_good_class_indicator (b : Base) {k H m : Nat} [NeZero m]
    (u : JointState k H m) (target : Fin k→ZMod m) (d w n : Nat) (i : Fin k)
    (hn : n%b.p^d=w) (hAbs : jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d w) u)) :
    let lowSums := (b.jointRun k H m (b.lowDigitList d w) u).2
    b.jointPatternAt u target n ↔
      commonResidueRequest target lowSums i ∧
        b.digitSum (b.parent d n)%m = (target i-lowSums i).val := by
  let lowSums := (b.jointRun k H m (b.lowDigitList d w) u).2
  have ee : n=w+b.p^d*(n/b.p^d) := by
    simpa only [hn] using (Nat.mod_add_div n (b.p^d)).symm
  have hw (j : Fin k) : (b.digitSum (n+(u.1 j).val):ZMod m)+u.2 j =
      lowSums j+(b.digitSum (b.parent d n):ZMod m) := by
    rw [ee,b.parent_stride]
    exact b.joint_tail_common_for_class k H m d w (n/b.p^d) u hAbs j
  change (∀ j, (b.digitSum (n+(u.1 j).val):ZMod m)+u.2 j=target j) ↔ _
  simp_rw [hw]
  change (∀ j, lowSums j+(b.digitSum (b.parent d n):ZMod m)=target j) ↔
      commonResidueRequest target lowSums i ∧ _
  have eq (a : Nat) (z : ZMod m) : a%m=z.val ↔ (a:ZMod m)=z := by
    constructor
    · intro h
      apply (ZMod.val_injective m)
      simpa only [ZMod.val_natCast] using h
    · intro h
      simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  rw [eq]
  constructor
  · intro h
    have h' (j : Fin k) : (b.digitSum (b.parent d n):ZMod m)=target j-lowSums j := by
      exact (eq_sub_iff_add_eq).mpr (by rw [add_comm]; exact h j)
    exact ⟨fun j => (h' j).symm.trans (h' i),h' i⟩
  · rintro ⟨hr,hc⟩ j
    rw [hc,←hr j,add_comm,sub_add_cancel]

theorem classReferenceProbability_diff_invariant {k m : Nat}
    (target s t : Fin k→ZMod m) (i : Fin k) (h : ∀ j,s j-s i=t j-t i) :
    classReferenceProbability target s i=classReferenceProbability target t i := by
  classical
  unfold classReferenceProbability
  have convert (a b c d e f : ZMod m)
    (h1 : a-b=c-d) (h2 : b-d=e-f) : a-e=c-f := by
    linear_combination h1 + h2
  have h' : commonResidueRequest target s i ↔ commonResidueRequest target t i := by
    unfold commonResidueRequest
    exact ⟨fun hh j => convert _ _ _ _ _ _ (hh j) (h j),
      fun hh j => convert _ _ _ _ _ _ (hh j) (h j).symm⟩
  simp only [h']

#print axioms joint_good_class_indicator
end RationalBase.Base
