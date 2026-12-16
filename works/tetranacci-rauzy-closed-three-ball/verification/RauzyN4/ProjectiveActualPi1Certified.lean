import RauzyN4.ProjectiveRimBasis

/-! Unconditional identification of one LITERAL benchmark surface at its
original disk-center basepoint. No rim-basis or canonical-group premise remains. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.ProjectiveActualPi1
open CanonicalRim CanonicalRimStandard ClosedRimEdges RimTraversal
open ProjectiveRimGeometry ProjectiveRimBasis StandardSurfaceModels
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev Original := Quot (NonOrientableRel 1 0)
def originalBase : Original := Quot.mk (NonOrientableRel 1 0) (⟨0,by simp⟩ : Disk)
abbrev OriginalPi1 := FundamentalGroup Original originalBase
abbrev OnePresentation := PresentedGroup ({crosscapWord 1}:Set (FreeGroup (Fin 1)))

def fromPresentation : OnePresentation ≃* OriginalPi1 :=
  Classical.choose (ClosedRimEvaluation.nonorientable_faithful_presentation 1
    (by norm_num) original_evaluation_bijective)

theorem fromPresentation_evaluation (w : FreeGroup (Fin 1)) :
    fromPresentation (PresentedGroup.mk ({crosscapWord 1}:Set (FreeGroup (Fin 1))) w) =
      originalAttachment (NonOrientableRel 1 0) (nonorientable_boundaryOnly 1 0)
        (ClosedRimEvaluation.nonorientable 1 w) :=
  Classical.choose_spec (ClosedRimEvaluation.nonorientable_faithful_presentation 1
    (by norm_num) original_evaluation_bijective) w

theorem crosscapWord_one : crosscapWord 1 = (FreeGroup.of (0:Fin 1))^2 := by
  simp [crosscapWord,List.ofFn_succ]

def alphabetEquiv : Fin 1 ≃ Unit := Equiv.ofUnique _ _

theorem alphabet_relation :
    FreeGroup.freeGroupCongr alphabetEquiv '' ({crosscapWord 1}:Set (FreeGroup (Fin 1))) =
      ({(FreeGroup.of ())^2}:Set (FreeGroup Unit)) := by
  rw [Set.image_singleton,crosscapWord_one,map_pow]
  simp [alphabetEquiv,FreeGroup.freeGroupCongr]

def reindexPresentation : OnePresentation ≃* Projective :=
  (PresentedGroup.equivPresentedGroup ({crosscapWord 1}:Set (FreeGroup (Fin 1))) alphabetEquiv).trans
    (QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure alphabet_relation))

theorem reindex_generator :
    reindexPresentation (PresentedGroup.of (rels:=({crosscapWord 1}:Set (FreeGroup (Fin 1)))) (0:Fin 1)) =
      PresentedGroup.of (rels:=({(FreeGroup.of ())^2}:Set (FreeGroup Unit))) () := rfl

/-- This is the existing expected standard PROJECTIVE group, now reached from
the literal raw quotient without an identification assumption. -/
def originalGroupEquiv : OriginalPi1 ≃* Projective :=
  fromPresentation.symm.trans reindexPresentation

def actualGenerator : OriginalPi1 :=
  originalAttachment (NonOrientableRel 1 0) (nonorientable_boundaryOnly 1 0) (cClass 1 (0:Fin 1))

theorem originalGroupEquiv_generator : originalGroupEquiv actualGenerator =
    PresentedGroup.of (rels:=({(FreeGroup.of ())^2}:Set (FreeGroup Unit))) () := by
  have h := fromPresentation_evaluation (FreeGroup.of (0:Fin 1))
  rw [ClosedRimEvaluation.nonorientable_c] at h
  change originalGroupEquiv actualGenerator = _
  rw [actualGenerator,← h]
  change reindexPresentation (fromPresentation.symm (fromPresentation _)) = _
  rw [MulEquiv.symm_apply_apply]
  exact reindex_generator

theorem original_canonical_instance :
    Nonempty (FundamentalGroup (Quot (NonOrientableRel 1 0))
      (CanonicalSurfaceGroupReduction.nonorientableCenter 1 0) ≃*
      CanonicalSurfaceGroupReduction.ExpectedNonorientable 1 0) :=
  ⟨originalGroupEquiv⟩

theorem original_noPerfect_subgroups : EndImageFillingGoal.NoPerfectSubgroups OriginalPi1 :=
  FreeKernelPerfectExclusion.noPerfect_of_injective originalGroupEquiv.toMonoidHom
    originalGroupEquiv.injective projective_noPerfect

/-- All source perfect groups and all homomorphisms, with no finite-generation restriction. -/
theorem original_perfect_map_trivial (P : Type*) [Group P]
    (hP : commutator P = ⊤) (f : P →* OriginalPi1) : f = 1 :=
  OriginalKernelImageDetection.perfect_hom_eq_one hP original_noPerfect_subgroups f

end RauzyN4.ProjectiveActualPi1
