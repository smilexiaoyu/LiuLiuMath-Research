import RBBlockGap

open scoped BigOperators

namespace RationalBase.Base

/-- Reindex by the canonical residue of a natural representative. -/
def asResidue (b : Base) (a n : Nat) : b.Residues a :=
  ⟨n%(b.q^a),Nat.mod_lt _ (Nat.pow_pos b.q_pos)⟩

theorem asResidue_val (b : Base) (a : Nat) (x : b.Residues a) :
    b.asResidue a x.val=x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

noncomputable def rawTransfer (b : Base) (hc : Nat.Coprime b.p b.q)
    (phase : Nat → Fin b.p → ℂ) (a d : Nat) (F : Nat→ℂ) (x : b.Residues a) : ℂ :=
  b.complexTransferDepth hc phase a d (fun y => F y.val) x

noncomputable def rawAt (b : Base) (hc : Nat.Coprime b.p b.q)
    (phase : Nat → Fin b.p → ℂ) (a d : Nat) (F : Nat→ℂ) (n : Nat) : ℂ :=
  b.rawTransfer hc phase a d F (b.asResidue a n)

theorem rawTransfer_step (b : Base) (hc : Nat.Coprime b.p b.q)
    (phase : Nat → Fin b.p → ℂ) (a d : Nat) (F : Nat→ℂ) (x : b.Residues a) :
    b.rawTransfer hc phase a (d+1) F x =
      ∑ j : Fin b.p, (((b.p:ℝ)⁻¹:ℝ):ℂ)*
        (phase a j*b.rawTransfer hc phase (a+1) d F (b.nextBranch hc a x j)) := rfl

theorem rawTransfer_append (b : Base) (hc : Nat.Coprime b.p b.q)
    (phase : Nat → Fin b.p → ℂ) (a d e : Nat) (F : Nat→ℂ) (x : b.Residues a) :
    b.rawTransfer hc phase a (d+e) F x =
      b.rawTransfer hc phase a d (b.rawAt hc phase (a+d) e F) x := by
  induction d generalizing a with
  | zero =>
    rw [Nat.zero_add,Nat.add_zero]
    change b.rawTransfer hc phase a e F x = b.rawAt hc phase a e F x.val
    rw [rawAt,b.asResidue_val]
  | succ d ih =>
    rw [Nat.succ_add,b.rawTransfer_step,b.rawTransfer_step]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ih]
    rw [show a+(d+1)=(a+1)+d by omega]

noncomputable def rawNorm (b : Base) (a : Nat) (F : Nat→ℂ) :=
  finiteNormSq (b.atomWeight a) (fun y : b.Residues a => F y.val)

theorem rawAt_norm_le (b : Base) (hc : Nat.Coprime b.p b.q)
    (phase : Nat → Fin b.p → ℂ) (hphase : ∀ a j,Complex.normSq (phase a j)=1)
    (a d : Nat) (F : Nat→ℂ) :
    b.rawNorm a (b.rawAt hc phase a d F)≤b.rawNorm (a+d) F := by
  unfold rawNorm rawAt
  simp_rw [b.asResidue_val]
  exact b.complexTransferDepth_nonexpanding hc phase hphase a d _

theorem rawAt_append (b : Base) (hc : Nat.Coprime b.p b.q)
    (phase : Nat → Fin b.p → ℂ) (a d e : Nat) (F : Nat→ℂ) :
    b.rawAt hc phase a (d+e) F =
      b.rawAt hc phase a d (b.rawAt hc phase (a+d) e F) := by
  funext n
  exact b.rawTransfer_append hc phase a d e F _

/-- An exact power of the block factor controls m genuine blocks. -/
theorem iterate_twisted_block_gap (b : Base) (hc : Nat.Coprime b.p b.q)
    {D : Nat} {A : ℝ} (hA : 0≤A)
    (gap : ∀ (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase) (a : Nat) (F : b.Residues (a+D)→ℂ),
        (1+A*phaseLength (ω^(b.p-b.q))^2)*
          finiteNormSq (b.atomWeight a) (b.complexTransferDepth hc (b.twistedDigitPhase ω χ) a D F)
        ≤ finiteNormSq (b.atomWeight (a+D)) F)
    (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase) (a m : Nat) (F : Nat→ℂ) :
    (1+A*phaseLength (ω^(b.p-b.q))^2)^m *
      b.rawNorm a (b.rawAt hc (b.twistedDigitPhase ω χ) a (D*m) F)≤b.rawNorm (a+D*m) F := by
  let phase := b.twistedDigitPhase ω χ
  let K := 1+A*phaseLength (ω^(b.p-b.q))^2
  have hK : 0≤K := add_nonneg (by norm_num) (mul_nonneg hA (sq_nonneg _))
  have hG (a : Nat) (F : Nat→ℂ) : K*b.rawNorm a (b.rawAt hc phase a D F)≤b.rawNorm (a+D) F := by
    unfold rawNorm rawAt
    simp_rw [b.asResidue_val]
    exact gap ω χ a _
  change K^m*b.rawNorm a (b.rawAt hc phase a (D*m) F)≤_
  induction m generalizing a with
  | zero =>
    rw [Nat.mul_zero,pow_zero,one_mul,Nat.add_zero]
    unfold rawNorm rawAt
    simp_rw [b.asResidue_val]
    exact le_rfl
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (D*m) D,b.rawAt_append,pow_succ,mul_assoc,←Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (hG a _) (pow_nonneg hK _)).trans (ih (a+D))

#print axioms iterate_twisted_block_gap
end RationalBase.Base
