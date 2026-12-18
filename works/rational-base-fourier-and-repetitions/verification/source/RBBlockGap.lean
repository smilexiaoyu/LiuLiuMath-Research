import RBCommonBank
import RBOverlapLoss
import RBOverlapPos
import RBGapScalar
import RBPathVariance
import RBShiftOverlap

open scoped BigOperators
namespace RationalBase.Base

/-- Actual, frequency-uniform block contraction prior to quantitative
iteration and the reduction of ordinary interval sums to the residue system. -/
theorem actual_twisted_block_gap (b : Base) (hc : Nat.Coprime b.p b.q) :
    ∃ D : Nat, 0<D ∧ ∃ A : ℝ, 0<A ∧
      ∀ (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase) (a : Nat) (F : b.Residues (a+D)→ℂ),
        (1+A*phaseLength (ω^(b.p-b.q))^2)*
          finiteNormSq (b.atomWeight a) (b.complexTransferDepth hc (b.twistedDigitPhase ω χ) a D F)
        ≤ finiteNormSq (b.atomWeight (a+D)) F := by
  obtain ⟨C,hC,D,hD,bank⟩ := b.common_terminal_bank hc b.q
  let u := ((b.q:ℝ)-b.widthBound)/(1+b.widthBound)
  let P : ℝ := (b.p:ℝ)^D
  let K : ℝ := 8*(b.q:ℝ)*P
  have hu : 0<u := div_pos (sub_pos.mpr b.widthBound_lt_q)
    (by have := b.widthBound_nonneg; linarith)
  have hp : 0<P := pow_pos (Nat.cast_pos.mpr b.p_pos) _
  have hk : 0<K := mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr b.q_pos)) hp
  refine ⟨D,hD,u/(C^2*K),div_pos hu (mul_pos (pow_pos hC _) hk),fun ω χ a F => ?_⟩
  let f := b.complexTransferDepth hc (b.twistedDigitPhase ω χ) a D F
  let Z := b.pathSample hc (b.twistedDigitPhase ω χ) a D F
  let g := phaseLength (ω^(b.p-b.q))
  let R := ∑ w : b.DigitPath D,finiteNormSq (b.atomWeight a) (fun x => f x-Z w x)
  have eq := b.pathSample_variance hc _ (b.twistedDigitPhase_unit ω χ) a D F
  change finiteNormSq (b.atomWeight (a+D)) F-finiteNormSq (b.atomWeight a) f=P⁻¹*R at eq
  have cmp (j : Fin b.q) :
      (g^2/C^2)*finiteNormSq (b.atomOverlap a (j.val+1)) f ≤ 8*R := by
    obtain ⟨v,h0,hk,hv,hvk,hg⟩ := bank j ω
    exact b.actual_residue_overlap_loss hc ω χ a D F j C hC v h0 hk hv hvk hg
  have glob := combine_overlaps f (b.atomWeight a) (fun j : Fin b.q => b.atomOverlap a (j.val+1))
    u (g^2/C^2) R (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (b.atomOverlap_sum_bound a b.q) cmp
  rw [Fintype.card_fin] at glob
  change (1+u/(C^2*K)*g^2)*finiteNormSq (b.atomWeight a) f≤finiteNormSq (b.atomWeight (a+D)) F
  exact normalize_block_loss C u (b.q:ℝ) P g (finiteNormSq (b.atomWeight a) f)
    (finiteNormSq (b.atomWeight (a+D)) F) R hC hp (Nat.cast_pos.mpr b.q_pos) eq glob

#print axioms actual_twisted_block_gap
end RationalBase.Base
