import RauzyN4.R148LoopReturnHomology
import RauzyN4.R148BoundaryProtectedMinimizer

/-! The compact variational minimizer has no two nonconstant complementary
return arcs. This is a protected loop simplification: one child remains
nonzero in the ORIGINAL punctured open target, and both would otherwise
strictly lower the specified energy without leaving the fixed modulus. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ProtectedCyclicReduction
open R148ProtectedFreeLoops R148ProtectedLoopCompactness R148LoopOscillationEnergy
open R148LoopReturnOperations R148LoopReturnHomology R148BoundaryProtectedMinimizer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
variable {X : Type} [MetricSpace X]

/-- A sampled interval where the new loop is constant and the old one is not
strictly decreases the sum. Truncation at one cannot hide this decrease. -/
theorem strict_of_constant_window {f g : C(I,X)} (hfg : Dominates f g)
    (i j : ℕ) (hij : sample i < sample j) (hne : f (sample i) ≠ f (sample j))
    (x : X) (hg : ∀ t ∈ Icc (sample i) (sample j), g t = x) : energy g < energy f := by
  let n := Nat.pair i j
  have hgosc : oscillation g (sample i) (sample j) = 0 := by
    apply le_antisymm _ (oscillation_nonneg _ _ _)
    apply oscillation_le
    intro s hs t ht
    rw [uIcc_of_le hij.le] at hs ht
    rw [hg s hs,hg t ht,dist_self]
  have hfosc : 0 < oscillation f (sample i) (sample j) :=
    (dist_pos.mpr hne).trans_le
      (dist_le_oscillation f _ _ left_mem_uIcc right_mem_uIcc)
  apply energy_strict_decrease hfg n
  change min 1 (oscillation g (sample (Nat.unpair n).1) (sample (Nat.unpair n).2)) <
    min 1 (oscillation f (sample (Nat.unpair n).1) (sample (Nat.unpair n).2))
  simp only [n,Nat.unpair_pair,hgosc,min_eq_right zero_le_one]
  exact lt_min zero_lt_one hfosc

theorem erase_strict {f : ClosedLoop X} {a b : I}
    (hab : a ≤ b) (he : f.val a = f.val b)
    (hn : ¬ ∀ t ∈ Icc a b, f.val t = f.val a) :
    energy (erase f a b hab he).val < energy f.val := by
  classical
  push_neg at hn
  obtain ⟨t,ht,hne⟩ := hn
  have hat : a < t := lt_of_le_of_ne ht.1 (fun hat => hne (congrArg f.val hat.symm))
  obtain ⟨i,j,hai,hij,hjt,hdiff⟩ := R148NonReturningCuts.exists_internal_samples
    f.val sample (TopologicalSpace.denseRange_denseSeq I) hat (Ne.symm hne)
  apply strict_of_constant_window (erase_dominated f.val a b hab he) i j hij hdiff (f.val a)
  intro u hu
  exact erase_middle f.val hab he ⟨hai.le.trans hu.1,hu.2.trans (hjt.le.trans ht.2)⟩

theorem keep_strict {f : ClosedLoop X} {a b : I}
    (hab : a ≤ b) (he : f.val a = f.val b)
    (hn : ¬ ((∀ t : I, t ≤ a → f.val t = f.val a) ∧
      (∀ t : I, b ≤ t → f.val t = f.val a))) :
    energy (keep f a b hab he).val < energy f.val := by
  classical
  by_cases hleft : ∀ t : I, t ≤ a → f.val t = f.val a
  · have hright : ¬ ∀ t : I, b ≤ t → f.val t = f.val a := fun h => hn ⟨hleft,h⟩
    push_neg at hright
    obtain ⟨t,ht,hne⟩ := hright
    have hbt : b < t := lt_of_le_of_ne ht (fun hbt => hne ((congrArg f.val hbt.symm).trans he.symm))
    have hdiff : f.val b ≠ f.val t := fun h => hne (h.symm.trans he.symm)
    obtain ⟨i,j,hbi,hij,hjt,hdiff⟩ := R148NonReturningCuts.exists_internal_samples
      f.val sample (TopologicalSpace.denseRange_denseSeq I) hbt hdiff
    apply strict_of_constant_window (keep_dominated f.val a b hab) i j hij hdiff (f.val b)
    intro u hu
    exact keep_after f.val (hbi.le.trans hu.1)
  · push_neg at hleft
    obtain ⟨t,ht,hne⟩ := hleft
    have hta : t < a := lt_of_le_of_ne ht (fun h => hne (congrArg f.val h))
    obtain ⟨i,j,hti,hij,hja,hdiff⟩ := R148NonReturningCuts.exists_internal_samples
      f.val sample (TopologicalSpace.denseRange_denseSeq I) hta hne
    apply strict_of_constant_window (keep_dominated f.val a b hab) i j hij hdiff (f.val a)
    intro u hu
    exact keep_before f.val hab (hu.2.trans hja.le)

/-- Every repeated value occupies one connected circular parameter interval.
The interval may straddle the identified endpoints 0 and 1. -/
def CyclicNonReturning (f : ClosedLoop X) : Prop :=
  ∀ a b : I, a ≤ b → f.val a = f.val b →
    (∀ t ∈ Icc a b, f.val t = f.val a) ∨
    ((∀ t : I, t ≤ a → f.val t = f.val a) ∧
      (∀ t : I, b ≤ t → f.val t = f.val a))

theorem minimizer_cyclic {K O : Set BoundarySpace} (hKO : K ⊆ O)
    (M : Modulus) (g : ClosedLoop K) (hg : M.Matches g.val)
    (hn : realizedClass hKO g ≠ 0)
    (hmin : ∀ h : ClosedLoop K, M.Matches h.val → realizedClass hKO h ≠ 0 →
      energy g.val ≤ energy h.val) : CyclicNonReturning g := by
  classical
  intro a b hab he
  by_contra h
  have h := not_or.mp h
  rcases protected_return_alternative hKO g hn a b hab he with hk | hd
  · exact (keep_strict hab he h.2).not_ge
      (hmin (keep g a b hab he) (keep_matches g a b hab he M hg) hk)
  · exact (erase_strict hab he h.1).not_ge
      (hmin (erase g a b hab he) (erase_matches g a b hab he M hg) hd)

/-- No essential-loop hypothesis at the original point-and-neighborhood endpoint. -/
theorem exists_original_cyclic_nonreturning_loop (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (D : ProtectedSeed p O) (g : ClosedLoop D.carrier),
      realizedClass D.carrier_in g ≠ 0 ∧ CyclicNonReturning g := by
  obtain ⟨D,M,g,_,hg,hn,hmin⟩ := exists_original_protected_minimizer p O hO
  exact ⟨D,g,hn,minimizer_cyclic D.carrier_in M g hg hn hmin⟩

end RauzyN4.R148ProtectedCyclicReduction
