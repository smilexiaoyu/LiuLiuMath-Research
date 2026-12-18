import RBIteration
import RBAlignedTransfer
import RBIntervalCover
import RBQuantitative

open scoped BigOperators

namespace RationalBase.Base

private theorem zeroResidue_value (b : Base) (x : b.Residues 0) : x.val=0 := by
  have h := x.isLt
  change x.val<1 at h
  omega

theorem rawNorm_zero (b : Base) (F : Nat→ℂ) :
    b.rawNorm 0 F=Complex.normSq (F 0) := by
  unfold rawNorm finiteNormSq
  calc
    _ = ∑ x : b.Residues 0,b.atomWeight 0 x*Complex.normSq (F 0) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change b.atomWeight 0 x*Complex.normSq (F x.val)=b.atomWeight 0 x*Complex.normSq (F 0)
      rw [b.zeroResidue_value x]
    _ = _ := by rw [←Finset.sum_mul,b.atomWeight_normalized,one_mul]

theorem rawNorm_bounded (b : Base) (a : Nat) (F : Nat→ℂ) (T : ℝ)
    (hT : 0≤T) (h : ∀ x : b.Residues a, ‖F x.val‖≤T) : b.rawNorm a F≤T^2 := by
  unfold rawNorm finiteNormSq
  calc
    _ ≤ ∑ x : b.Residues a,b.atomWeight a x*T^2 := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (b.atomWeight_nonnegative a x)
      rw [←Complex.sq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) hT).mpr (h x)
    _ = _ := by rw [← Finset.sum_mul,b.atomWeight_normalized,one_mul]

theorem phase_gap_le_four (b : Base) (ω : UnitPhase) :
    phaseLength (ω^(b.p-b.q))^2≤4 := by
  have H := norm_sub_le (1:ℂ) (phaseValue (ω^(b.p-b.q)))
  rw [norm_one,phaseValue_norm_one] at H
  have H0 : 0≤phaseLength (ω^(b.p-b.q)) := norm_nonneg _
  have H1 : phaseLength (ω^(b.p-b.q))≤2 := by
    change ‖1-phaseValue (ω^(b.p-b.q))‖≤2
    convert H using 1; norm_num
  nlinarith [mul_self_le_mul_self H0 H1]

/-- Exact aligned block norm energy, including all true input terms. -/
theorem aligned_interval_energy (b : Base) (hc : Nat.Coprime b.p b.q)
    {D : Nat} {A : ℝ} (hA : 0≤A)
    (gap : ∀ (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase) (a : Nat) (F : b.Residues (a+D)→ℂ),
      (1+A*phaseLength (ω^(b.p-b.q))^2)*
        finiteNormSq (b.atomWeight a) (b.complexTransferDepth hc (b.twistedDigitPhase ω χ) a D F)
      ≤ finiteNormSq (b.atomWeight (a+D)) F)
    (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase) (m t H : Nat) :
    (1+A*phaseLength (ω^(b.p-b.q))^2)^m*
      ‖finiteIntervalSum (b.twistedInteger ω χ 0) ((b.p^(D*m))*t) (H*(b.p^(D*m)))‖^2
        ≤ ((H*(b.p^(D*m)):Nat):ℝ)^2 := by
  let d := D*m
  let f := b.shiftedCylinderSum ω χ d t H
  let F (n : Nat) := f (b.asResidue (0+d) n)
  let phase := b.twistedDigitPhase ω χ
  let K := 1+A*phaseLength (ω^(b.p-b.q))^2
  have he := b.iterate_twisted_block_gap hc hA gap ω χ 0 m F
  simp only [b.rawNorm_zero] at he
  have e1 : b.rawNorm (0+d) F≤(H:ℝ)^2 := by
    apply b.rawNorm_bounded (0+d) F (H:ℝ) (Nat.cast_nonneg _)
    intro x
    unfold F
    rw [b.asResidue_val]
    exact b.norm_shiftedCylinderSum ω χ d t H x
  have hz : b.asResidue 0 0=b.startResidue := Fin.ext rfl
  have hf : (fun y : b.Residues (0+d) => F y.val) = f := by
    -- Finite levels are reindexed only by equality of their moduli.
    funext y
    exact congrArg f (b.asResidue_val (0+d) y)
  change K^m*Complex.normSq (b.rawAt hc phase 0 d F 0)≤b.rawNorm (0+d) F at he
  rw [rawAt,hz,rawTransfer,hf] at he
  have eq := he.trans e1
  change K^m*‖∑ n ∈ Finset.range (H*(b.p^d)),b.twistedInteger ω χ 0 ((b.p^d)*t+n)‖^2 ≤ _
  rw [b.alignedInterval_transfer hc ω χ d t H,norm_mul,norm_pow,Complex.norm_natCast,
    mul_pow,Nat.cast_mul,Nat.cast_pow,mul_pow]
  rw [←Complex.sq_norm] at eq
  calc
    _ = ((b.p:ℝ)^d)^2*(K^m*‖b.complexTransferDepth hc phase 0 d f b.startResidue‖^2) := by ring
    _ ≤ _ := by
      rw [mul_comm ((H:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left eq (sq_nonneg _)

#print axioms aligned_interval_energy
end RationalBase.Base
