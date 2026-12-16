import RauzyN4.ProjectiveOriginalParity

/-! The p=1,n=0 nonorientable branch is removed by an ACTUAL proved instance.
Every other genus and every positive boundary parameter remains explicitly
quantified. No final ball, completion, or general surface-group premise is asserted. -/
noncomputable section
open Set Topology
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.ProjectiveBranchCertified
open ProjectiveActualPi1 ProjectiveRimBasis
open CanonicalSurfaceGroupReduction EndImageFillingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def RemainingClosedEdgeBasis : Prop :=
  (∀ p : ℕ, 0 < p → Function.Bijective (ClosedRimEvaluation.orientable p)) ∧
  (∀ p : ℕ, 2 ≤ p → Function.Bijective (ClosedRimEvaluation.nonorientable p))

theorem closed_basis_iff_remaining :
    ClosedRimEvaluation.ClosedActualEdgeBasis ↔ RemainingClosedEdgeBasis := by
  constructor
  · rintro ⟨ho,hn⟩
    exact ⟨ho,fun p hp => hn p (by omega)⟩
  · rintro ⟨ho,hn⟩
    refine ⟨ho,?_⟩
    intro p hp
    by_cases h : 2 ≤ p
    · exact hn p h
    · have he : p = 1 := by omega
      subst p
      exact original_evaluation_bijective

def RemainingCanonicalGroupPrinciple : Prop :=
  (∀ p n : ℕ, (1 ≤ p ∨ 1 ≤ n) →
    NoPerfectSubgroups (FundamentalGroup (Quot (OrientableRel p n)) (orientableCenter p n))) ∧
  (∀ p n : ℕ, 1 ≤ p → (2 ≤ p ∨ 1 ≤ n) →
    NoPerfectSubgroups (FundamentalGroup (Quot (NonOrientableRel p n)) (nonorientableCenter p n)))

theorem canonical_group_iff_remaining :
    CanonicalQuotientGroupPrinciple ↔ RemainingCanonicalGroupPrinciple := by
  constructor
  · rintro ⟨ho,hn⟩
    exact ⟨ho,fun p n hp _ => hn p n hp⟩
  · rintro ⟨ho,hn⟩
    refine ⟨ho,?_⟩
    intro p n hp
    by_cases h : 2 ≤ p ∨ 1 ≤ n
    · exact hn p n hp h
    · have he : p = 1 ∧ n = 0 := by omega
      rcases he with ⟨rfl,rfl⟩
      exact original_noPerfect_subgroups

def RemainingCanonicalPi1Identification : Prop :=
  (∀ p n : ℕ, (1 ≤ p ∨ 1 ≤ n) →
    Nonempty (FundamentalGroup (Quot (OrientableRel p n)) (orientableCenter p n) ≃*
      ExpectedOrientable p n)) ∧
  (∀ p n : ℕ, 1 ≤ p → (2 ≤ p ∨ 1 ≤ n) →
    Nonempty (FundamentalGroup (Quot (NonOrientableRel p n)) (nonorientableCenter p n) ≃*
      ExpectedNonorientable p n))

theorem canonical_pi1_iff_remaining :
    CanonicalPi1Identification ↔ RemainingCanonicalPi1Identification := by
  constructor
  · rintro ⟨ho,hn⟩
    exact ⟨ho,fun p n hp _ => hn p n hp⟩
  · rintro ⟨ho,hn⟩
    refine ⟨ho,?_⟩
    intro p n hp
    by_cases h : 2 ≤ p ∨ 1 ≤ n
    · exact hn p n hp h
    · have he : p = 1 ∧ n = 0 := by omega
      rcases he with ⟨rfl,rfl⟩
      exact original_canonical_instance

/-- Existing collarless M1 route from session (4), with only the remaining
actual surface-group branches and actual terminal completion as assumptions. -/
theorem original_M1_of_remaining
    (ht : CapTreeCompletion.TerminalCompletion) (hr : RemainingCanonicalGroupPrinciple) :
    OriginalTwoSidedM1 :=
  original_M1_of_terminal_and_canonical ht (canonical_group_iff_remaining.mpr hr)

theorem original_global_filling_of_remaining
    (ht : CapTreeCompletion.TerminalCompletion) (hr : RemainingCanonicalGroupPrinciple) :
    GlobalComplementULCGoal.OriginalComplementOneULC :=
  original_global_ULC_of_terminal_and_canonical ht (canonical_group_iff_remaining.mpr hr)

end RauzyN4.ProjectiveBranchCertified
