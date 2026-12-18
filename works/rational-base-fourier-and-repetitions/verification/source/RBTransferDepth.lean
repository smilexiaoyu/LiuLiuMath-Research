import RBBranchPath
import RBTransfer

open scoped BigOperators
namespace RationalBase.Base

/-- Only reindexes the target level; the residue representative is unchanged. -/
def successorIndexEquiv (b : Base) (a d : Nat) :
    b.Residues ((a+1)+d) ≃ b.Residues (a+(d+1)) where
  toFun z := ⟨z.val,by rw [show a+(d+1)=(a+1)+d by omega]; exact z.isLt⟩
  invFun z := ⟨z.val,by rw [show (a+1)+d=a+(d+1) by omega]; exact z.isLt⟩
  left_inv z := Fin.ext rfl
  right_inv z := Fin.ext rfl

theorem atomWeight_reindex_successor (b : Base) (a d : Nat)
    (z : b.Residues ((a+1)+d)) :
    b.atomWeight (a+(d+1)) (b.successorIndexEquiv a d z)=b.atomWeight ((a+1)+d) z := by
  unfold atomWeight
  change (b.inverseWidth (a+(d+1)) (z.val:Int):ℝ)/(b.p:ℝ)^(a+(d+1)) =
    (b.inverseWidth ((a+1)+d) (z.val:Int):ℝ)/(b.p:ℝ)^((a+1)+d)
  rw [show a+(d+1)=(a+1)+d by omega]

noncomputable def realTransfer (b : Base) (hc : Nat.Coprime b.p b.q) (a : Nat)
    (F : b.Residues (a+1) → ℝ) (x : b.Residues a) : ℝ :=
  ∑ d : Fin b.p, (b.p:ℝ)⁻¹*F (b.nextBranch hc a x d)

theorem realTransfer_expectation (b : Base) (hc : Nat.Coprime b.p b.q) (a : Nat)
    (F : b.Residues (a+1) → ℝ) :
    ∑ x, b.atomWeight a x*b.realTransfer hc a F x=
      ∑ z, b.atomWeight (a+1) z*F z := by
  rw [← b.atom_pushforward_real hc a F,Fintype.sum_prod_type]
  simp only [realTransfer, Finset.mul_sum, div_eq_mul_inv, mul_assoc]

noncomputable def realTransferDepth (b : Base) (hc : Nat.Coprime b.p b.q) :
    (a d : Nat) → (b.Residues (a+d)→ℝ) → b.Residues a → ℝ
  | _, 0, F => F
  | a, d+1, F =>
    realTransfer b hc a (realTransferDepth b hc (a+1) d (fun z => F (b.successorIndexEquiv a d z)))

theorem realTransferDepth_expectation (b : Base) (hc : Nat.Coprime b.p b.q) (a d : Nat)
    (F : b.Residues (a+d)→ℝ) :
    ∑ x,b.atomWeight a x*b.realTransferDepth hc a d F x =
      ∑ z,b.atomWeight (a+d) z*F z := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    rw [realTransferDepth,b.realTransfer_expectation,ih]
    refine Fintype.sum_equiv (b.successorIndexEquiv a d) _ _ (fun z => ?_)
    rw [b.atomWeight_reindex_successor a d z]

noncomputable def complexTransferDepth (b : Base) (hc : Nat.Coprime b.p b.q)
    (phase : Nat → Fin b.p → ℂ) :
    (a d : Nat) → (b.Residues (a+d)→ℂ) → b.Residues a → ℂ
  | _, 0, F => F
  | a, d+1, F =>
    actualTransfer b hc a (phase a)
      (complexTransferDepth b hc phase (a+1) d (fun z => F (b.successorIndexEquiv a d z)))

theorem complexTransferDepth_nonexpanding (b : Base) (hc : Nat.Coprime b.p b.q)
    (phase : Nat → Fin b.p → ℂ) (hphase : ∀ a d, Complex.normSq (phase a d)=1)
    (a d : Nat) (F : b.Residues (a+d)→ℂ) :
    finiteNormSq (b.atomWeight a) (b.complexTransferDepth hc phase a d F)≤
      finiteNormSq (b.atomWeight (a+d)) F := by
  induction d generalizing a with
  | zero => exact le_rfl
  | succ d ih =>
    rw [complexTransferDepth]
    apply (b.actual_transfer_nonexpanding hc a (phase a) (hphase a) _).trans
    apply (ih (a+1) _).trans
    apply le_of_eq
    unfold finiteNormSq
    refine Fintype.sum_equiv (b.successorIndexEquiv a d) _ _ (fun z => ?_)
    rw [b.atomWeight_reindex_successor a d z]

#print axioms realTransferDepth_expectation
#print axioms complexTransferDepth_nonexpanding
end RationalBase.Base

