import RBTransferDepth

open scoped BigOperators
namespace RationalBase.Base

@[instance_reducible] noncomputable def pathFintype (b : Base) : (d : Nat) → Fintype (b.DigitPath d)
  | 0 => inferInstanceAs (Fintype PUnit)
  | d+1 =>
    letI : Fintype (b.DigitPath d) := pathFintype b d
    inferInstanceAs (Fintype (Fin b.p × b.DigitPath d))

noncomputable instance (b : Base) (d : Nat) : Fintype (b.DigitPath d) := b.pathFintype d

theorem card_digitPath (b : Base) (d : Nat) : Fintype.card (b.DigitPath d)=b.p^d := by
  induction d with
  | zero =>
    change Fintype.card PUnit = b.p^0
    rw [Fintype.card_punit,pow_zero]
  | succ d ih =>
    change Fintype.card (Fin b.p × b.DigitPath d)=b.p^(d+1)
    rw [Fintype.card_prod,Fintype.card_fin,ih,Nat.pow_succ,Nat.mul_comm]

noncomputable def complexPathPhase (b : Base) (phase : Nat → Fin b.p → ℂ) :
    (a d : Nat) → b.DigitPath d → ℂ
  | _, 0, _ => 1
  | a, d+1, w => phase a w.1*complexPathPhase b phase (a+1) d w.2

theorem complexPathPhase_unit (b : Base) (phase : Nat → Fin b.p → ℂ)
    (hphase : ∀ a d,Complex.normSq (phase a d)=1) (a d : Nat) (w : b.DigitPath d) :
    Complex.normSq (b.complexPathPhase phase a d w)=1 := by
  induction d generalizing a with
  | zero => simp [complexPathPhase]
  | succ d ih => simp only [complexPathPhase,Complex.normSq_mul,hphase,ih,one_mul]

theorem branchPath_step (b : Base) (hc : Nat.Coprime b.p b.q) (a d : Nat)
    (x : b.Residues a) (j : Fin b.p) (w : b.DigitPath d) :
    b.branchPath hc a (d+1) x (j,w)=
      b.successorIndexEquiv a d (b.branchPath hc (a+1) d (b.nextBranch hc a x j) w) := rfl

/-- Expand the actual composition into all p^d paths, with the time-varying
phases in chronological order. -/
theorem actual_transfer_depth_path_expansion (b : Base) (hc : Nat.Coprime b.p b.q)
    (phase : Nat → Fin b.p → ℂ) (a d : Nat) (x : b.Residues a) (F : b.Residues (a+d)→ℂ) :
    b.complexTransferDepth hc phase a d F x =
      ∑ w : b.DigitPath d, ((b.p:ℂ)^d)⁻¹ *
        (b.complexPathPhase phase a d w*F (b.branchPath hc a d x w)) := by
  induction d generalizing a with
  | zero =>
    change F x = ∑ _w : PUnit, ((b.p:ℂ)^0)⁻¹ * (1*F x)
    simp
  | succ d ih =>
    rw [complexTransferDepth,actualTransfer]
    change (∑ j : Fin b.p, (((b.p:ℝ)⁻¹:ℝ):ℂ) *
      (phase a j*b.complexTransferDepth hc phase (a+1) d
        (fun z => F (b.successorIndexEquiv a d z)) (b.nextBranch hc a x j))) =
      ∑ w : Fin b.p × b.DigitPath d, ((b.p:ℂ)^(d+1))⁻¹ *
        (b.complexPathPhase phase a (d+1) w*F (b.branchPath hc a (d+1) x w))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ih,Complex.ofReal_inv,Complex.ofReal_natCast,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [show b.complexPathPhase phase a (d+1) (j,w)=
      phase a j*b.complexPathPhase phase (a+1) d w from rfl,
      b.branchPath_step,pow_succ,mul_inv_rev]
    ring

#print axioms actual_transfer_depth_path_expansion
end RationalBase.Base

