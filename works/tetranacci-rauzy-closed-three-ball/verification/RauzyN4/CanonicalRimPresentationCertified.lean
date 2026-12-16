import RauzyN4.CanonicalRimPi1Certified
import RauzyN4.CanonicalRimPresentation

/-! Production boundary: the two-dimensional attachment is proved. The
finite free basis of the ACTUAL one-dimensional rim and its relator remain
explicit inputs. These signatures cannot be discharged by a label or genus. -/
noncomputable section
open Set Topology
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.CanonicalRimPresentationCertified
open CanonicalRim CanonicalRimStandard CanonicalRimPi1 CanonicalRimPresentation
open CanonicalSurfaceGroupReduction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem orientable_identification_from_rim_data (p n k : ℕ)
    (basis : FreeGroup (Fin k) ≃* OrientableBoundaryGroup p n)
    (word : FreeGroup (Fin k))
    (hw : RelatorCompatible (OrientableRel p n) (orientable_boundaryOnly p n) basis word)
    (algebra : PresentedGroup ({word}:Set (FreeGroup (Fin k))) ≃* ExpectedOrientable p n) :
    Nonempty (FundamentalGroup (Quot (OrientableRel p n)) (orientableCenter p n) ≃*
      ExpectedOrientable p n) := by
  obtain ⟨E,hE⟩ := (faithful_presentation_iff
    (OrientableRel p n) (orientable_boundaryOnly p n) basis word).mpr hw
  exact ⟨E.symm.trans algebra⟩

theorem nonorientable_identification_from_rim_data (p n k : ℕ)
    (basis : FreeGroup (Fin k) ≃* NonorientableBoundaryGroup p n)
    (word : FreeGroup (Fin k))
    (hw : RelatorCompatible (NonOrientableRel p n) (nonorientable_boundaryOnly p n) basis word)
    (algebra : PresentedGroup ({word}:Set (FreeGroup (Fin k))) ≃* ExpectedNonorientable p n) :
    Nonempty (FundamentalGroup (Quot (NonOrientableRel p n)) (nonorientableCenter p n) ≃*
      ExpectedNonorientable p n) := by
  obtain ⟨E,hE⟩ := (faithful_presentation_iff
    (NonOrientableRel p n) (nonorientable_boundaryOnly p n) basis word).mpr hw
  exact ⟨E.symm.trans algebra⟩

/-- Finite original-rim certificates suffice for the pre-existing all-parameter
identification target. This is a conditional theorem, not a certificate producer. -/
theorem canonical_identification_of_rim_certificates
    (ho : ∀ p n : ℕ, (1 ≤ p ∨ 1 ≤ n) →
      ∃ k : ℕ, ∃ basis : FreeGroup (Fin k) ≃* OrientableBoundaryGroup p n,
        ∃ word : FreeGroup (Fin k),
          RelatorCompatible (OrientableRel p n) (orientable_boundaryOnly p n) basis word ∧
          Nonempty (PresentedGroup ({word}:Set (FreeGroup (Fin k))) ≃* ExpectedOrientable p n))
    (hn : ∀ p n : ℕ, 1 ≤ p →
      ∃ k : ℕ, ∃ basis : FreeGroup (Fin k) ≃* NonorientableBoundaryGroup p n,
        ∃ word : FreeGroup (Fin k),
          RelatorCompatible (NonOrientableRel p n) (nonorientable_boundaryOnly p n) basis word ∧
          Nonempty (PresentedGroup ({word}:Set (FreeGroup (Fin k))) ≃* ExpectedNonorientable p n)) :
    CanonicalPi1Identification := by
  constructor
  · intro p n ha
    obtain ⟨k,basis,word,hw,⟨algebra⟩⟩ := ho p n ha
    exact orientable_identification_from_rim_data p n k basis word hw algebra
  · intro p n ha
    obtain ⟨k,basis,word,hw,⟨algebra⟩⟩ := hn p n ha
    exact nonorientable_identification_from_rim_data p n k basis word hw algebra

end RauzyN4.CanonicalRimPresentationCertified
