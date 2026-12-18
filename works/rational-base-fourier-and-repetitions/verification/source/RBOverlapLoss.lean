import RBTwistComparison
open scoped BigOperators

namespace RationalBase.Base

theorem actual_residue_overlap_loss (b : Base) (hc : Nat.Coprime b.p b.q)
    (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase) (a D : Nat)
    (F : b.Residues (a+D)→ℂ) (j : Fin b.q) (C : ℝ) (hC : 0<C) (v : Nat)
    (h0 : b.parent D 0=0) (hk : b.parent D (j.val+1)=0)
    (hv : b.parent D v=0) (hvk : b.parent D (v+(j.val+1))=0)
    (hg : phaseLength (ω^(b.p-b.q))≤C*phaseLength (ω^(actualDifference b (j.val+1) v))) :
    let f := b.complexTransferDepth hc (b.twistedDigitPhase ω χ) a D F
    let Z := b.pathSample hc (b.twistedDigitPhase ω χ) a D F
    let g := phaseLength (ω^(b.p-b.q))
    (g^2/C^2)*finiteNormSq (b.atomOverlap a (j.val+1)) f ≤
      8*∑ w : b.DigitPath D,finiteNormSq (b.atomWeight a) (fun x => f x-Z w x) := by
  let f := b.complexTransferDepth hc (b.twistedDigitPhase ω χ) a D F
  let Z := b.pathSample hc (b.twistedDigitPhase ω χ) a D F
  let g := phaseLength (ω^(b.p-b.q))
  change (g^2/C^2)*finiteNormSq (b.atomOverlap a (j.val+1)) f ≤ _
  let k := j.val+1
  let ξ := phaseValue (ω^(actualIncrement b k v)*(χ ((((b.p:ℚ)/(b.q:ℚ))^a)*(k:ℚ))).toMul)
  let η := phaseValue (ω^(actualIncrement b k 0)*(χ ((((b.p:ℚ)/(b.q:ℚ))^a)*(k:ℚ))).toMul)
  have hd : g^2/C^2≤Complex.normSq (ξ-η) := by
    rw [b.twist_gap_exact]
    have hg0 : 0≤g := norm_nonneg _
    apply (div_le_iff₀ (pow_pos hC _)).mpr
    have hsq := mul_self_le_mul_self hg0 hg
    calc
      _ ≤ (C*phaseLength (ω^(actualDifference b k v)))^2 := by simpa only [sq] using hsq
      _ = _ := by ring
  exact finite_translated_gap (b.atomWeight a) (b.atomOverlap a k) (b.residueShift a k) f Z
      (b.actualDigitPath D v) (b.actualDigitPath D (v+k))
      (b.actualDigitPath D 0) (b.actualDigitPath D (0+k))
      (b.terminating_path_distinct D v k (Nat.succ_pos _) hv hvk)
      (b.terminating_path_distinct D 0 k (Nat.succ_pos _) h0 (by simpa using hk))
      ξ η _ (b.atomWeight_nonnegative a) (b.atomOverlap_nonnegative a k)
      (b.atomOverlap_le_first a k) (b.atomOverlap_le_second a k)
      (phaseValue_normSq_one _) (phaseValue_normSq_one _)
      (b.terminal_twist_comparison hc ω χ a D v k hv hvk F)
      (b.terminal_twist_comparison hc ω χ a D 0 k h0 (by simpa using hk) F) hd

#print axioms actual_residue_overlap_loss
end RationalBase.Base
