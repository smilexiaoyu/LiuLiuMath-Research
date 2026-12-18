import RBJointRate

open scoped BigOperators Topology

namespace RationalBase.Base

/-- The joint frequencies of the actual ordinary rational-base digit sums:
the exact rational probability is the unique harmonic extension for the
finite carry chain, with one independent uniform common residue after
absorption. The error is uniform in the start and the prescribed target,
and all targets observed in the actual sequence have positive frequency. -/
theorem rationalBaseJoint_theorem_5_1 (b : Base) (hc : Nat.Coprime b.p b.q)
    (m H : Nat) [NeZero m] :
    ∃ δ C : ℝ,0<δ ∧ δ≤1/2 ∧ 0≤C ∧
      ∀ (k : Nat) (offset : Fin (k+1)→Fin (H+1)),
        let u := initialJointState (m:=m) offset
        let i : Fin (k+1) := 0
        let f := fun t : Fin (k+1)→ZMod m => b.jointHarmonic t i u
        (∀ t,0≤f t ∧ f t≤1) ∧ (∑ t,f t)=1 ∧
          (∀ t (X L : ℝ),0≤X→2≤L→
            |(b.jointCountReal u t X L:ℝ)-L*(f t:ℝ)|≤C*L^(1-δ)) ∧
          (∀ t n,(∀ j : Fin (k+1),(b.digitSum (n+(offset j).val):ZMod m)=t j) → 0<f t) := by
  obtain ⟨δ,C,hδ,hδ',hC,h⟩ := b.joint_count_rate_real hc m H
  refine ⟨δ,C,hδ,hδ',hC,fun k offset=>?_⟩
  let u : JointState (k+1) H m := initialJointState offset
  let i : Fin (k+1) := 0
  refine ⟨fun t=>b.jointHarmonic_bounds t i u,b.jointHarmonic_mass_one i u,
    fun t X L hx hL=>h (k+1) u t i X L hx hL,fun t n ht=>?_⟩
  have hx : b.jointPatternAt u t n := by
    intro j
    simpa only [initialJointState,u,add_zero] using ht j
  exact b.harmonic_actual_occurrence_positive (k+1) H m t i u n hx _
    (b.jointHarmonic_eq_step t i) (b.jointHarmonic_eq_boundary t i)

#print axioms rationalBaseJoint_theorem_5_1
end RationalBase.Base
