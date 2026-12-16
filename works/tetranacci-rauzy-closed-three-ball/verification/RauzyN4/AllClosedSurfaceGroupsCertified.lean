import RauzyN4.ClosedStandardReindex
import RauzyN4.NonorientableRimWedge
import RauzyN4.OrientableRimWedge
import RauzyN4.MarkedWedgeBasis
import RauzyN4.ProjectiveBranchCertified

/-! All positive CLOSED canonical genera, both orientations. The old actual
edge-evaluation maps are proved bijective, then consumed by the existing
faithful relator theorem. No closed-basis or general surface-group hypothesis. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.AllClosedSurfaceGroups
open CanonicalRim CanonicalRimStandard ClosedRimEdges RimTraversal
open CanonicalSurfaceGroupReduction EndImageFillingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem nonorientable_evaluation_bijective (p : ℕ) (hp : 0 < p) :
    Function.Bijective (ClosedRimEvaluation.nonorientable p) := by
  exact MarkedWedgeBasis.original_evaluation_bijective (Fin p) (nBase p)
    (fun i => nArc p i 0 1) (NonorientableRimWedge.actualHomeomorph p hp)
    (NonorientableRimWedge.actualHomeomorph_base p hp)
    (NonorientableRimWedge.actualHomeomorph_circle p hp)

theorem orientable_evaluation_bijective (p : ℕ) (hp : 0 < p) :
    Function.Bijective (ClosedRimEvaluation.orientable p) := by
  have he : ClosedRimEvaluation.orientable p =
      FreeGroup.lift (fun a => walkClass (OrientableRimWedge.actualPaths p a)) := by
    apply FreeGroup.ext_hom
    rintro ⟨i,a⟩
    cases a <;> rfl
  rw [he]
  exact MarkedWedgeBasis.original_evaluation_bijective (Fin p × Bool) (oBase p)
    (OrientableRimWedge.actualPaths p) (OrientableRimWedge.actualHomeomorph p hp)
    (OrientableRimWedge.actualHomeomorph_base p hp)
    (OrientableRimWedge.actualHomeomorph_circle p hp)

/-- The OLD explicit geometric goal is discharged, not merely renamed. -/
theorem original_closed_basis_goal : ClosedRimEvaluation.ClosedActualEdgeBasis :=
  ⟨orientable_evaluation_bijective,nonorientable_evaluation_bijective⟩

theorem orientable_faithful_presentation (p : ℕ) (hp : 0 < p) :
    ∃ E : PresentedGroup ({StandardSurfaceModels.handleWord p}:Set (FreeGroup (Fin p × Bool))) ≃*
      FundamentalGroup (Quot (OrientableRel p 0)) (orientableCenter p 0),
      ∀ w, E (PresentedGroup.mk _ w) = originalAttachment (OrientableRel p 0)
        (orientable_boundaryOnly p 0) (ClosedRimEvaluation.orientable p w) :=
  ClosedRimEvaluation.orientable_faithful_presentation p hp (orientable_evaluation_bijective p hp)

theorem nonorientable_faithful_presentation (p : ℕ) (hp : 0 < p) :
    ∃ E : PresentedGroup ({StandardSurfaceModels.crosscapWord p}:Set (FreeGroup (Fin p))) ≃*
      FundamentalGroup (Quot (NonOrientableRel p 0)) (nonorientableCenter p 0),
      ∀ w, E (PresentedGroup.mk _ w) = originalAttachment (NonOrientableRel p 0)
        (nonorientable_boundaryOnly p 0) (ClosedRimEvaluation.nonorientable p w) :=
  ClosedRimEvaluation.nonorientable_faithful_presentation p hp (nonorientable_evaluation_bijective p hp)

def orientableGroupEquiv (p : ℕ) (hp : 0 < p) :
    FundamentalGroup (Quot (OrientableRel p 0)) (orientableCenter p 0) ≃* ExpectedOrientable p 0 := by
  cases p with
  | zero => omega
  | succ g => exact (Classical.choose (orientable_faithful_presentation (g+1) (by omega))).symm.trans (ClosedStandardReindex.orientable g)

def nonorientableGroupEquiv (p : ℕ) (hp : 0 < p) :
    FundamentalGroup (Quot (NonOrientableRel p 0)) (nonorientableCenter p 0) ≃* ExpectedNonorientable p 0 := by
  cases p with
  | zero => omega
  | succ q =>
    cases q with
    | zero => exact ProjectiveActualPi1.originalGroupEquiv
    | succ g => exact (Classical.choose (nonorientable_faithful_presentation (g+2) (by omega))).symm.trans (ClosedStandardReindex.nonorientable g)

theorem orientable_noPerfect (p : ℕ) (hp : 0 < p) :
    NoPerfectSubgroups (FundamentalGroup (Quot (OrientableRel p 0)) (orientableCenter p 0)) :=
  FreeKernelPerfectExclusion.noPerfect_of_injective (orientableGroupEquiv p hp).toMonoidHom
    (orientableGroupEquiv p hp).injective (expected_orientable_noPerfect p 0)

theorem nonorientable_noPerfect (p : ℕ) (hp : 0 < p) :
    NoPerfectSubgroups (FundamentalGroup (Quot (NonOrientableRel p 0)) (nonorientableCenter p 0)) :=
  FreeKernelPerfectExclusion.noPerfect_of_injective (nonorientableGroupEquiv p hp).toMonoidHom
    (nonorientableGroupEquiv p hp).injective (expected_nonorientable_noPerfect p 0)

theorem orientable_perfect_map_trivial (p : ℕ) (hp : 0 < p)
    (P : Type*) [Group P] (hP : commutator P = ⊤)
    (f : P →* FundamentalGroup (Quot (OrientableRel p 0)) (orientableCenter p 0)) : f=1 :=
  OriginalKernelImageDetection.perfect_hom_eq_one hP (orientable_noPerfect p hp) f

theorem nonorientable_perfect_map_trivial (p : ℕ) (hp : 0 < p)
    (P : Type*) [Group P] (hP : commutator P = ⊤)
    (f : P →* FundamentalGroup (Quot (NonOrientableRel p 0)) (nonorientableCenter p 0)) : f=1 :=
  OriginalKernelImageDetection.perfect_hom_eq_one hP (nonorientable_noPerfect p hp) f

/-- These are still UNPROVED positive-boundary cases. No unproved n=0
classification restriction is used. All p=0,n>0 orientable cases are retained. -/
def PositiveBoundaryGroupPrinciple : Prop :=
  (∀ p n : ℕ, 0 < n →
    NoPerfectSubgroups (FundamentalGroup (Quot (OrientableRel p n)) (orientableCenter p n))) ∧
  (∀ p n : ℕ, 0 < p → 0 < n →
    NoPerfectSubgroups (FundamentalGroup (Quot (NonOrientableRel p n)) (nonorientableCenter p n)))

theorem canonical_group_iff_positive_boundary :
    CanonicalQuotientGroupPrinciple ↔ PositiveBoundaryGroupPrinciple := by
  constructor
  · rintro ⟨ho,hn⟩
    exact ⟨fun p n h => ho p n (Or.inr h),fun p n hp _ => hn p n hp⟩
  · rintro ⟨ho,hn⟩
    constructor
    · intro p n ha
      by_cases h : 0 < n
      · exact ho p n h
      · have he : n=0 := by omega
        subst n
        exact orientable_noPerfect p (by omega)
    · intro p n hp
      by_cases h : 0 < n
      · exact hn p n hp h
      · have he : n=0 := by omega
        subst n
        exact nonorientable_noPerfect p hp

def PositiveBoundaryPi1Identification : Prop :=
  (∀ p n : ℕ, 0 < n →
    Nonempty (FundamentalGroup (Quot (OrientableRel p n)) (orientableCenter p n) ≃* ExpectedOrientable p n)) ∧
  (∀ p n : ℕ, 0 < p → 0 < n →
    Nonempty (FundamentalGroup (Quot (NonOrientableRel p n)) (nonorientableCenter p n) ≃* ExpectedNonorientable p n))

theorem canonical_pi1_iff_positive_boundary :
    CanonicalPi1Identification ↔ PositiveBoundaryPi1Identification := by
  constructor
  · rintro ⟨ho,hn⟩
    exact ⟨fun p n h => ho p n (Or.inr h),fun p n hp _ => hn p n hp⟩
  · rintro ⟨ho,hn⟩
    constructor
    · intro p n ha
      by_cases h : 0 < n
      · exact ho p n h
      · have he : n=0 := by omega
        subst n
        exact ⟨orientableGroupEquiv p (by omega)⟩
    · intro p n hp
      by_cases h : 0 < n
      · exact hn p n hp h
      · have he : n=0 := by omega
        subst n
        exact ⟨nonorientableGroupEquiv p hp⟩

theorem original_M1_of_positive_boundary_and_completion
    (ht : CapTreeCompletion.TerminalCompletion) (hb : PositiveBoundaryGroupPrinciple) :
    OriginalTwoSidedM1 :=
  original_M1_of_terminal_and_canonical ht (canonical_group_iff_positive_boundary.mpr hb)

theorem original_global_filling_of_positive_boundary_and_completion
    (ht : CapTreeCompletion.TerminalCompletion) (hb : PositiveBoundaryGroupPrinciple) :
    GlobalComplementULCGoal.OriginalComplementOneULC :=
  original_global_ULC_of_terminal_and_canonical ht (canonical_group_iff_positive_boundary.mpr hb)

end RauzyN4.AllClosedSurfaceGroups
