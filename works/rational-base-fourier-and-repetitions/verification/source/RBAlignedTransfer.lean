import RBAlignedBlock
import RBBlockGap
import Mathlib.Logic.Equiv.Fin.Basic

open scoped BigOperators

namespace RationalBase.Base

noncomputable def twistedInteger (b : Base) (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase)
    (a n : Nat) : ℂ :=
  phaseValue (ω^(b.digitSum n)*(χ ((((b.p:ℚ)/(b.q:ℚ))^a)*(n:ℚ))).toMul)

theorem norm_twistedInteger (b : Base) (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase)
    (a n : Nat) : ‖b.twistedInteger ω χ a n‖=1 := phaseValue_norm_one _

noncomputable def shiftedCylinderSum (b : Base) (ω : UnitPhase)
    (χ : ℚ →+ Additive UnitPhase) (d t H : Nat) (y : b.Residues (0+d)) : ℂ :=
  ∑ j ∈ Finset.range H,b.twistedInteger ω χ d (y.val+b.q^d*(t+j))

theorem norm_shiftedCylinderSum (b : Base) (ω : UnitPhase)
    (χ : ℚ →+ Additive UnitPhase) (d t H : Nat) (y : b.Residues (0+d)) :
    ‖b.shiftedCylinderSum ω χ d t H y‖≤H := by
  unfold shiftedCylinderSum
  exact (norm_sum_le _ _).trans_eq (by simp only [b.norm_twistedInteger,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one])

theorem twistedInteger_split (b : Base) (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase)
    (d n : Nat) :
    b.twistedInteger ω χ 0 n =
      phaseValue (b.pathFactor ω χ 0 d (b.actualDigitPath d n))*
      b.twistedInteger ω χ d (b.parent d n) := by
  unfold twistedInteger
  rw [b.pathFactor_formula,b.actualDigitPath_sum,pow_zero,one_mul,one_mul]
  rw [b.digitSum_prefix_then_tail d n,
    pow_add ω (b.prefixDigits d n).sum (b.digitSum (b.parent d n))]
  have h := b.pathPayload_with_tail d n
  rw [h,map_add,toMul_add]
  have merge (u v : UnitPhase) : phaseValue (u*v)=phaseValue u*phaseValue v := rfl
  rw [←merge]
  apply congrArg phaseValue
  have swap (u v w z : UnitPhase) :
      (u*v)*(w*z)=(u*w)*(v*z) := by ac_rfl
  exact swap _ _ _ _

theorem alignedBranch_factor (b : Base) (hc : Nat.Coprime b.p b.q)
    (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase) (d t H : Nat) (n : Fin (b.p^d)) :
    (∑ j ∈ Finset.range H,b.twistedInteger ω χ 0 (n.val+b.p^d*(t+j))) =
      b.complexPathPhase (b.twistedDigitPhase ω χ) 0 d (b.actualLowPathEquiv hc d n)*
        b.shiftedCylinderSum ω χ d t H
          (b.branchPath hc 0 d b.startResidue (b.actualLowPathEquiv hc d n)) := by
  rw [shiftedCylinderSum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [b.twistedInteger_split ω χ d,b.actualDigitPath_stride,b.parent_stride,
    b.twistedPathPhase,b.actual_branch_parent_base hc d n]
  rfl

/-- Exact reduction to the transfer system for an aligned interval, before
removing at most two partial blocks from an arbitrary interval. -/
theorem alignedInterval_transfer (b : Base) (hc : Nat.Coprime b.p b.q)
    (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase) (d t H : Nat) :
    (∑ n ∈ Finset.range (H*(b.p^d)),b.twistedInteger ω χ 0 ((b.p^d)*t+n)) =
      (b.p:ℂ)^d*(b.complexTransferDepth hc (b.twistedDigitPhase ω χ) 0 d
        (b.shiftedCylinderSum ω χ d t H) b.startResidue) := by
  classical
  rw [←Fin.sum_univ_eq_sum_range,
      ← finProdFinEquiv.sum_comp (fun n : Fin (H*(b.p^d)) =>
        b.twistedInteger ω χ 0 ((b.p^d)*t+n.val)),Fintype.sum_prod_type,Finset.sum_comm]
  simp only [finProdFinEquiv_apply_val]
  have he (n : Fin (b.p^d)) (j : Fin H) :
      (b.p^d)*t+(n.val+(b.p^d)*j.val)=n.val+(b.p^d)*(t+j.val) := by ring
  simp only [he]
  have hh (n : Fin (b.p^d)) : (∑ j : Fin H,b.twistedInteger ω χ 0 (n.val+(b.p^d)*(t+j.val)))=
      b.complexPathPhase (b.twistedDigitPhase ω χ) 0 d (b.actualLowPathEquiv hc d n)*
        b.shiftedCylinderSum ω χ d t H (b.branchPath hc 0 d b.startResidue (b.actualLowPathEquiv hc d n)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : Nat => b.twistedInteger ω χ 0 (n.val+(b.p^d)*(t+j))) H]
    exact b.alignedBranch_factor hc ω χ d t H n
  simp_rw [hh]
  rw [(b.actualLowPathEquiv hc d).sum_comp (fun w =>
    b.complexPathPhase (b.twistedDigitPhase ω χ) 0 d w*
      b.shiftedCylinderSum ω χ d t H (b.branchPath hc 0 d b.startResidue w))]
  rw [b.actual_transfer_depth_path_expansion,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt b.p_pos))),one_mul]

#print axioms alignedInterval_transfer
end RationalBase.Base
