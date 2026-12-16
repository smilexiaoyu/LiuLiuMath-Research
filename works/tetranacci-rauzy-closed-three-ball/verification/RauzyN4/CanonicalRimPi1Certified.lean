import RauzyN4.CanonicalRimUniversal
import RauzyN4.CanonicalRimStandard
import RauzyN4.FrozenCanonicalRimKernelGoal
import RauzyN4.ActualSurfaceNormalFormCertified

/-! Original canonical disk quotient pi1, not an assumed surface presentation.
The two-dimensional attachment is now paid; the actual one-dimensional rim
basis and its standard boundary word are the remaining geometric input. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.CanonicalRimPi1
open CanonicalRim CanonicalRimStandard CanonicalRimGoal
open CanonicalSurfaceGroupReduction EndImageFillingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem original_frozen_goal (R : Disk → Disk → Prop) (hR : BoundaryOnly R) :
    FrozenOriginalRimKernel R hR :=
  ⟨originalAttachment R hR,originalAttachment_surjective R hR,
    originalAttachment_kernel R hR,original_quotient_equivalence R hR⟩

theorem orientable_exact_original_kernel (p n : ℕ) :
    FrozenOriginalRimKernel (OrientableRel p n) (orientable_boundaryOnly p n) :=
  original_frozen_goal _ _
theorem nonorientable_exact_original_kernel (p n : ℕ) :
    FrozenOriginalRimKernel (NonOrientableRel p n) (nonorientable_boundaryOnly p n) :=
  original_frozen_goal _ _

abbrev OrientableBoundaryGroup (p n : ℕ) :=
  FundamentalGroup (OrientableRim p n) (rimBase (OrientableRel p n) (orientable_boundaryOnly p n))
abbrev NonorientableBoundaryGroup (p n : ℕ) :=
  FundamentalGroup (NonorientableRim p n) (rimBase (NonOrientableRel p n) (nonorientable_boundaryOnly p n))

abbrev OrientableRimQuotient (p n : ℕ) := OrientableBoundaryGroup p n ⧸
  Subgroup.normalClosure {rimMeridian (OrientableRel p n) (orientable_boundaryOnly p n)}
abbrev NonorientableRimQuotient (p n : ℕ) := NonorientableBoundaryGroup p n ⧸
  Subgroup.normalClosure {rimMeridian (NonOrientableRel p n) (nonorientable_boundaryOnly p n)}

def orientableGroupEquiv (p n : ℕ) : OrientableRimQuotient p n ≃*
    FundamentalGroup (Quot (OrientableRel p n)) (orientableCenter p n) :=
  Classical.choose (original_quotient_equivalence (OrientableRel p n) (orientable_boundaryOnly p n))
def nonorientableGroupEquiv (p n : ℕ) : NonorientableRimQuotient p n ≃*
    FundamentalGroup (Quot (NonOrientableRel p n)) (nonorientableCenter p n) :=
  Classical.choose (original_quotient_equivalence (NonOrientableRel p n) (nonorientable_boundaryOnly p n))

theorem orientableGroupEquiv_evaluation (p n : ℕ) (g : OrientableBoundaryGroup p n) :
    orientableGroupEquiv p n (QuotientGroup.mk g) =
      originalAttachment (OrientableRel p n) (orientable_boundaryOnly p n) g :=
  Classical.choose_spec (original_quotient_equivalence (OrientableRel p n) (orientable_boundaryOnly p n)) g
theorem nonorientableGroupEquiv_evaluation (p n : ℕ) (g : NonorientableBoundaryGroup p n) :
    nonorientableGroupEquiv p n (QuotientGroup.mk g) =
      originalAttachment (NonOrientableRel p n) (nonorientable_boundaryOnly p n) g :=
  Classical.choose_spec (original_quotient_equivalence (NonOrientableRel p n) (nonorientable_boundaryOnly p n)) g

/-- Explicitly UNPROVED remaining rim-group property. It concerns actual
boundary subspaces and the actual complete circle maps, not prelabelled models. -/
def RimQuotientGroupPrinciple : Prop :=
  (∀ p n : ℕ, (1 ≤ p ∨ 1 ≤ n) → NoPerfectSubgroups (OrientableRimQuotient p n)) ∧
  (∀ p n : ℕ, 1 ≤ p → NoPerfectSubgroups (NonorientableRimQuotient p n))

theorem rim_principle_iff_canonical :
    RimQuotientGroupPrinciple ↔ CanonicalQuotientGroupPrinciple := by
  constructor
  · rintro ⟨ho,hn⟩
    constructor
    · intro p n h
      let e := orientableGroupEquiv p n
      exact FreeKernelPerfectExclusion.noPerfect_of_injective e.symm.toMonoidHom e.symm.injective (ho p n h)
    · intro p n h
      let e := nonorientableGroupEquiv p n
      exact FreeKernelPerfectExclusion.noPerfect_of_injective e.symm.toMonoidHom e.symm.injective (hn p n h)
  · rintro ⟨ho,hn⟩
    constructor
    · intro p n h
      let e := orientableGroupEquiv p n
      exact FreeKernelPerfectExclusion.noPerfect_of_injective e.toMonoidHom e.injective (ho p n h)
    · intro p n h
      let e := nonorientableGroupEquiv p n
      exact FreeKernelPerfectExclusion.noPerfect_of_injective e.toMonoidHom e.injective (hn p n h)

theorem rim_principle_iff_finite_polygon :
    RimQuotientGroupPrinciple ↔ ActualFinitePolygonGroupReduction.FinitePolygonGroupPrinciple :=
  rim_principle_iff_canonical.trans finite_iff_canonical.symm

theorem original_M1_of_terminal_and_rim
    (ht : CapTreeCompletion.TerminalCompletion) (hr : RimQuotientGroupPrinciple) : OriginalTwoSidedM1 :=
  original_M1_of_terminal_and_canonical ht (rim_principle_iff_canonical.mp hr)

theorem original_global_ULC_of_terminal_and_rim
    (ht : CapTreeCompletion.TerminalCompletion) (hr : RimQuotientGroupPrinciple) :
    GlobalComplementULCGoal.OriginalComplementOneULC :=
  original_global_ULC_of_terminal_and_canonical ht (rim_principle_iff_canonical.mp hr)

end RauzyN4.CanonicalRimPi1
