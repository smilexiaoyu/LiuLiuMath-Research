import RBPathExpansion
open scoped BigOperators
namespace RationalBase.Base

private theorem diff_norm_sq_comm (x y : ℂ) : Complex.normSq (x-y) = Complex.normSq (y-x) := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem realTransferDepth_paths (b : Base) (hc : Nat.Coprime b.p b.q)
    (a d : Nat) (x : b.Residues a) (F : b.Residues (a+d)→ℝ) :
    b.realTransferDepth hc a d F x =
      ∑ w : b.DigitPath d, ((b.p:ℝ)^d)⁻¹*F (b.branchPath hc a d x w) := by
  induction d generalizing a with
  | zero =>
    change F x = ∑ _w : PUnit, ((b.p:ℝ)^0)⁻¹ * F x
    simp
  | succ d ih =>
    rw [realTransferDepth,realTransfer]
    change (∑ j : Fin b.p, (b.p:ℝ)⁻¹ *
      b.realTransferDepth hc (a+1) d (fun z => F (b.successorIndexEquiv a d z))
        (b.nextBranch hc a x j)) =
      ∑ w : Fin b.p × b.DigitPath d, ((b.p:ℝ)^(d+1))⁻¹*F (b.branchPath hc a (d+1) x w)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ih,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [b.branchPath_step,pow_succ,mul_inv_rev]
    ring

noncomputable def pathSample (b : Base) (hc : Nat.Coprime b.p b.q)
    (phase : Nat → Fin b.p → ℂ) (a d : Nat) (F : b.Residues (a+d)→ℂ)
    (w : b.DigitPath d) (x : b.Residues a) :=
  b.complexPathPhase phase a d w*F (b.branchPath hc a d x w)

theorem pathSample_variance (b : Base) (hc : Nat.Coprime b.p b.q)
    (phase : Nat → Fin b.p → ℂ) (hphase : ∀ a j,Complex.normSq (phase a j)=1)
    (a d : Nat) (F : b.Residues (a+d)→ℂ) :
    let f := b.complexTransferDepth hc phase a d F
    let Z := b.pathSample hc phase a d F
    finiteNormSq (b.atomWeight (a+d)) F-finiteNormSq (b.atomWeight a) f =
      ((b.p:ℝ)^d)⁻¹ *
        ∑ w : b.DigitPath d,finiteNormSq (b.atomWeight a) (fun x => f x-Z w x) := by
  let f := b.complexTransferDepth hc phase a d F
  let Z := b.pathSample hc phase a d F
  let c : ℝ := ((b.p:ℝ)^d)⁻¹
  change finiteNormSq (b.atomWeight (a+d)) F-finiteNormSq (b.atomWeight a) f =
    c*∑ w : b.DigitPath d,finiteNormSq (b.atomWeight a) (fun x => f x-Z w x)
  have hp : (b.p:ℝ)^d≠0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt b.p_pos))
  have hs : ∑ _w : b.DigitPath d,c=1 := by
    simp [c,b.card_digitPath,Nat.cast_pow,hp]
  have vv (x : b.Residues a) :
      (∑ w, c*Complex.normSq (f x-Z w x)) =
        b.realTransferDepth hc a d (fun y => Complex.normSq (F y)) x-Complex.normSq (f x) := by
    have h := complex_weighted_variance (fun _w : b.DigitPath d => c) (fun w => Z w x) hs
    have hf : (∑ w : b.DigitPath d,(c:ℂ)*Z w x)=f x := by
      unfold f Z c pathSample
      simpa only [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast]
        using (b.actual_transfer_depth_path_expansion hc phase a d x F).symm
    rw [hf] at h
    rw [b.realTransferDepth_paths hc a d]
    simp_rw [diff_norm_sq_comm (f x)]
    simpa only [c,Z,pathSample,Complex.normSq_mul,b.complexPathPhase_unit phase hphase,one_mul] using h
  unfold finiteNormSq
  rw [← b.realTransferDepth_expectation hc a d (fun y => Complex.normSq (F y)),
      ← Finset.sum_sub_distrib,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_sub,← vv x,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

#print axioms pathSample_variance
end RationalBase.Base
