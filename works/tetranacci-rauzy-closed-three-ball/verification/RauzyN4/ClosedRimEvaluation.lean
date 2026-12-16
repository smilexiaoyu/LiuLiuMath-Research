import RauzyN4.ClosedRimRelators
import RauzyN4.StandardSurfaceModels

/-! The remaining free-basis problem is now the bijectivity of one EXPLICIT
evaluation map. No free basis or arbitrary meridian word is selected by choice. -/
noncomputable section
open Set Topology
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.ClosedRimEvaluation
open CanonicalRim CanonicalRimStandard RimTraversal ClosedRimEdges
open CanonicalRimPresentation StandardSurfaceModels
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def orientable (p : ℕ) : FreeGroup (Fin p × Bool) →*
    FundamentalGroup (OrientableRim p 0) (oBase p) :=
  FreeGroup.lift (fun e => if e.2 then bClass p e.1 else aClass p e.1)

def nonorientable (p : ℕ) : FreeGroup (Fin p) →*
    FundamentalGroup (NonorientableRim p 0) (nBase p) :=
  FreeGroup.lift (cClass p)

@[simp] theorem orientable_a (p : ℕ) (i : Fin p) : orientable p (FreeGroup.of (i,false)) = aClass p i := by
  simp [orientable]
@[simp] theorem orientable_b (p : ℕ) (i : Fin p) : orientable p (FreeGroup.of (i,true)) = bClass p i := by
  simp [orientable]
@[simp] theorem nonorientable_c (p : ℕ) (i : Fin p) : nonorientable p (FreeGroup.of i) = cClass p i := by
  simp [nonorientable]

theorem orientable_standard_word (p : ℕ) : orientable p (handleWord p) = handleRelator p := by
  simp only [handleWord,handleRelator,map_list_prod,List.map_ofFn,Function.comp_def,map_mul,map_inv,
    orientable_a,orientable_b]
theorem nonorientable_standard_word (p : ℕ) : nonorientable p (crosscapWord p) = crosscapRelator p := by
  simp only [crosscapWord,crosscapRelator,map_list_prod,List.map_ofFn,Function.comp_def,map_pow,nonorientable_c]

/-- This is the actual relator assertion, proved before any free-basis hypothesis. -/
theorem orientable_word_normalClosure (p : ℕ) (hp : 0 < p) :
    Subgroup.normalClosure {orientable p (handleWord p)} =
      Subgroup.normalClosure {rimMeridian (OrientableRel p 0) (orientable_boundaryOnly p 0)} := by
  rw [orientable_standard_word]
  exact (orientable_meridian_word p hp).symm
theorem nonorientable_word_normalClosure (p : ℕ) (hp : 0 < p) :
    Subgroup.normalClosure {nonorientable p (crosscapWord p)} =
      Subgroup.normalClosure {rimMeridian (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0)} := by
  rw [nonorientable_standard_word]
  exact (nonorientable_meridian_word p hp).symm

/-- Explicitly UNPROVED geometric property: no definition installs it as a typeclass. -/
def ClosedActualEdgeBasis : Prop :=
  (∀ p : ℕ, 0 < p → Function.Bijective (orientable p)) ∧
  (∀ p : ℕ, 0 < p → Function.Bijective (nonorientable p))

theorem orientable_faithful_presentation (p : ℕ) (hp : 0 < p)
    (hb : Function.Bijective (orientable p)) :
    ∃ E : PresentedGroup ({handleWord p}:Set (FreeGroup (Fin p × Bool))) ≃*
      FundamentalGroup (Quot (OrientableRel p 0))
        (Quot.mk (OrientableRel p 0) (⟨0,by simp⟩ : Complex.ClosedUnitDisc)),
      ∀ w, E (PresentedGroup.mk _ w) =
        originalAttachment (OrientableRel p 0) (orientable_boundaryOnly p 0) (orientable p w) := by
  let e := MulEquiv.ofBijective (orientable p) hb
  apply (faithful_presentation_iff (OrientableRel p 0) (orientable_boundaryOnly p 0) e (handleWord p)).mpr
  unfold RelatorCompatible
  rw [Subgroup.map_normalClosure _ e.toMonoidHom e.surjective,Set.image_singleton]
  exact orientable_word_normalClosure p hp

theorem nonorientable_faithful_presentation (p : ℕ) (hp : 0 < p)
    (hb : Function.Bijective (nonorientable p)) :
    ∃ E : PresentedGroup ({crosscapWord p}:Set (FreeGroup (Fin p))) ≃*
      FundamentalGroup (Quot (NonOrientableRel p 0))
        (Quot.mk (NonOrientableRel p 0) (⟨0,by simp⟩ : Complex.ClosedUnitDisc)),
      ∀ w, E (PresentedGroup.mk _ w) =
        originalAttachment (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0) (nonorientable p w) := by
  let e := MulEquiv.ofBijective (nonorientable p) hb
  apply (faithful_presentation_iff (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0) e (crosscapWord p)).mpr
  unfold RelatorCompatible
  rw [Subgroup.map_normalClosure _ e.toMonoidHom e.surjective,Set.image_singleton]
  exact nonorientable_word_normalClosure p hp

end RauzyN4.ClosedRimEvaluation
