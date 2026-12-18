import RBFiniteBranch
import RBFiniteGap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators
namespace RationalBase.Base

theorem atom_incoming_sum (b : Base) (a : Nat) (z : b.Residues (a+1)) :
    ∑ r : b.Incoming a (z.val:Int), b.atomWeight a r.val.1/(b.p:ℝ) =
      b.atomWeight (a+1) z := by
  unfold atomWeight
  simp only [div_div,pow_succ]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have he := b.stationary_integer_branch_weights a (z.val:Int)
  have he' : (∑ r : b.Incoming a (z.val:Int), (b.inverseWidth a (r.val.1.val:Int):ℝ)) =
      (b.inverseWidth (a+1) (z.val:Int):ℝ) := by exact_mod_cast he
  rw [he']

theorem atom_branch_sum (b : Base) (hc : Nat.Coprime b.p b.q) (a : Nat)
    (z : b.Residues (a+1)) :
    ∑ r : b.Residues a × Fin b.p,
      (if b.nextBranch hc a r.1 r.2=z then b.atomWeight a r.1/(b.p:ℝ) else 0) =
      b.atomWeight (a+1) z := by
  classical
  simp only [b.nextBranch_eq_iff hc]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  rw [Finset.subtype_univ]
  exact b.atom_incoming_sum a z

theorem atom_pushforward_real (b : Base) (hc : Nat.Coprime b.p b.q) (a : Nat)
    (f : b.Residues (a+1) → ℝ) :
    ∑ r : b.Residues a × Fin b.p,
      (b.atomWeight a r.1/(b.p:ℝ))*f (b.nextBranch hc a r.1 r.2) =
      ∑ z, b.atomWeight (a+1) z*f z := by
  classical
  calc
    _ = ∑ r : b.Residues a × Fin b.p, ∑ z : b.Residues (a+1),
        (if b.nextBranch hc a r.1 r.2=z then b.atomWeight a r.1/(b.p:ℝ) else 0)*f z := by
      apply Finset.sum_congr rfl
      intro r _
      symm
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,b.atom_branch_sum hc a]

noncomputable def actualTransfer (b : Base) (hc : Nat.Coprime b.p b.q)
    (a : Nat) (phase : Fin b.p → ℂ) (F : b.Residues (a+1) → ℂ) (x : b.Residues a) : ℂ :=
  ∑ d, (((b.p:ℝ)⁻¹:ℝ):ℂ)*(phase d*F (b.nextBranch hc a x d))

theorem one_step_actual_variance (b : Base) (hc : Nat.Coprime b.p b.q) (a : Nat)
    (phase : Fin b.p → ℂ) (hphase : ∀ d,Complex.normSq (phase d)=1)
    (F : b.Residues (a+1) → ℂ) :
    let f := b.actualTransfer hc a phase F
    finiteNormSq (b.atomWeight (a+1)) F-finiteNormSq (b.atomWeight a) f =
      ∑ x, ∑ d, (b.atomWeight a x/(b.p:ℝ))*
          Complex.normSq (phase d*F (b.nextBranch hc a x d)-f x) := by
  let f := b.actualTransfer hc a phase F
  change finiteNormSq (b.atomWeight (a+1)) F-finiteNormSq (b.atomWeight a) f = _
  have hp : (b.p:ℝ)≠0 := ne_of_gt (Nat.cast_pos.mpr b.p_pos)
  have hs : ∑ _d : Fin b.p, (b.p:ℝ)⁻¹=1 := by simp [hp]
  have variance (x : b.Residues a) :
      (∑ d, (b.p:ℝ)⁻¹*Complex.normSq (phase d*F (b.nextBranch hc a x d)-f x)) =
      (∑ d, (b.p:ℝ)⁻¹*Complex.normSq (F (b.nextBranch hc a x d)))-Complex.normSq (f x) := by
    have h := complex_weighted_variance (fun _d : Fin b.p => (b.p:ℝ)⁻¹)
      (fun d => phase d*F (b.nextBranch hc a x d)) hs
    change (∑ d, (b.p:ℝ)⁻¹*Complex.normSq (phase d*F (b.nextBranch hc a x d)-f x)) =
      (∑ d, (b.p:ℝ)⁻¹*Complex.normSq (phase d*F (b.nextBranch hc a x d)))-
      Complex.normSq (f x) at h
    simpa only [Complex.normSq_mul,hphase,one_mul] using h
  unfold finiteNormSq
  rw [← b.atom_pushforward_real hc a (fun x => Complex.normSq (F x))]
  rw [Fintype.sum_prod_type,← Finset.sum_sub_distrib]
  congr 1
  funext x
  simp only [div_eq_mul_inv,mul_assoc,← Finset.mul_sum,←mul_sub]
  have h := (variance x).symm
  simp only [← Finset.mul_sum] at h
  exact congrArg (fun z => b.atomWeight a x*z) h

theorem actual_transfer_nonexpanding (b : Base) (hc : Nat.Coprime b.p b.q) (a : Nat)
    (phase : Fin b.p → ℂ) (hphase : ∀ d,Complex.normSq (phase d)=1)
    (F : b.Residues (a+1) → ℂ) :
    finiteNormSq (b.atomWeight a) (b.actualTransfer hc a phase F)≤finiteNormSq (b.atomWeight (a+1)) F := by
  have hv := b.one_step_actual_variance hc a phase hphase F
  dsimp at hv
  have hn : 0≤∑ x, ∑ d, (b.atomWeight a x/(b.p:ℝ))*
      Complex.normSq (phase d*F (b.nextBranch hc a x d)-(b.actualTransfer hc a phase F) x) := by
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro d _
    apply mul_nonneg
    · exact div_nonneg (b.atomWeight_nonnegative a x) (Nat.cast_nonneg _)
    · exact Complex.normSq_nonneg _
  linarith

#print axioms atom_pushforward_real
#print axioms one_step_actual_variance
#print axioms actual_transfer_nonexpanding

end RationalBase.Base

