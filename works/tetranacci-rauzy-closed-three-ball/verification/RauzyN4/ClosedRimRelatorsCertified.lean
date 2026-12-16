import RauzyN4.ClosedRimEvaluation
import RauzyN4.CanonicalRimPresentationCertified

/-! Accepted-mainline integration: all positive CLOSED canonical genera.
The quotient group below is the ACTUAL rim group modulo the explicitly
computed standard boundary word. No free-basis or pi1 identification is assumed. -/
noncomputable section
open Set Topology
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.ClosedRimRelatorsCertified
open CanonicalRim CanonicalRimStandard ClosedRimEdges
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem orientable_original_quotient (p : ℕ) (hp : 0 < p) :
    ∃ E : (FundamentalGroup (OrientableRim p 0) (oBase p) ⧸
      Subgroup.normalClosure {handleRelator p}) ≃*
      FundamentalGroup (Quot (OrientableRel p 0))
        (Quot.mk (OrientableRel p 0) (⟨0,by simp⟩ : Complex.ClosedUnitDisc)),
      ∀ g, E (QuotientGroup.mk g) =
        originalAttachment (OrientableRel p 0) (orientable_boundaryOnly p 0) g := by
  let Q := QuotientGroup.quotientMulEquivOfEq (orientable_original_kernel p hp).symm
  let E := QuotientGroup.quotientKerEquivOfSurjective
    (originalAttachment (OrientableRel p 0) (orientable_boundaryOnly p 0))
    (originalAttachment_surjective _ _)
  exact ⟨Q.trans E,fun _ => rfl⟩

theorem nonorientable_original_quotient (p : ℕ) (hp : 0 < p) :
    ∃ E : (FundamentalGroup (NonorientableRim p 0) (nBase p) ⧸
      Subgroup.normalClosure {crosscapRelator p}) ≃*
      FundamentalGroup (Quot (NonOrientableRel p 0))
        (Quot.mk (NonOrientableRel p 0) (⟨0,by simp⟩ : Complex.ClosedUnitDisc)),
      ∀ g, E (QuotientGroup.mk g) =
        originalAttachment (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0) g := by
  let Q := QuotientGroup.quotientMulEquivOfEq (nonorientable_original_kernel p hp).symm
  let E := QuotientGroup.quotientKerEquivOfSurjective
    (originalAttachment (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0))
    (originalAttachment_surjective _ _)
  exact ⟨Q.trans E,fun _ => rfl⟩

end RauzyN4.ClosedRimRelatorsCertified
