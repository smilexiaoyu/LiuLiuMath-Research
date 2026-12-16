import RauzyN4.ProjectiveActualPi1Certified

/-! The complete universal property of the literal original projective
surface group, evaluated at its actual geometric generator. -/
noncomputable section
open Set Topology
namespace RauzyN4.ProjectiveOriginalRepresentations
open ProjectiveActualPi1 StandardSurfaceModels
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem inverse_standard_generator :
    originalGroupEquiv.symm (PresentedGroup.of
      (rels:=({(FreeGroup.of ())^2}:Set (FreeGroup Unit))) ()) = actualGenerator := by
  apply originalGroupEquiv.injective
  rw [MulEquiv.apply_symm_apply,originalGroupEquiv_generator]

theorem actualGenerator_square : actualGenerator^2 = 1 := by
  apply originalGroupEquiv.injective
  rw [map_pow,map_one,originalGroupEquiv_generator]
  have h : (FreeGroup.of () : FreeGroup Unit)^2 ∈
      Subgroup.normalClosure ({(FreeGroup.of ())^2}:Set (FreeGroup Unit)) :=
    Subgroup.subset_normalClosure (Set.mem_singleton _)
  have he := (QuotientGroup.eq_one_iff ((FreeGroup.of () : FreeGroup Unit)^2)).mpr h
  exact he

variable {G : Type*} [Group G]

theorem original_hom_ext {f g : OriginalPi1 →* G}
    (h : f actualGenerator = g actualGenerator) : f = g := by
  have he : f.comp originalGroupEquiv.symm.toMonoidHom =
      g.comp originalGroupEquiv.symm.toMonoidHom := by
    apply PresentedGroup.ext
    intro u
    cases u
    change f (originalGroupEquiv.symm (PresentedGroup.of ())) =
      g (originalGroupEquiv.symm (PresentedGroup.of ()))
    rw [inverse_standard_generator]
    exact h
  apply MonoidHom.ext
  intro x
  have hh := congrArg (fun k : Projective →* G => k (originalGroupEquiv x)) he
  simpa only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using hh

def standardRepresentation (g : G) (hg : g^2=1) : Projective →* G :=
  PresentedGroup.toGroup (rels:=({(FreeGroup.of ())^2}:Set (FreeGroup Unit)))
    (f:=fun _ : Unit => g) (by
      intro w hw
      have he : w = (FreeGroup.of ())^2 := Set.mem_singleton_iff.mp hw
      rw [he,map_pow,FreeGroup.lift_apply_of]
      exact hg)

theorem standardRepresentation_generator (g : G) (hg : g^2=1) :
    standardRepresentation g hg (PresentedGroup.of ()) = g := by
  simp [standardRepresentation]

def originalRepresentation (g : G) (hg : g^2=1) : OriginalPi1 →* G :=
  (standardRepresentation g hg).comp originalGroupEquiv.toMonoidHom

theorem originalRepresentation_generator (g : G) (hg : g^2=1) :
    originalRepresentation g hg actualGenerator = g := by
  change standardRepresentation g hg (originalGroupEquiv actualGenerator) = g
  rw [originalGroupEquiv_generator,standardRepresentation_generator]

/-- Every homomorphism of the actual original surface group is determined by
one actual edge, and every target involution occurs uniquely. -/
theorem exists_unique_original_representation_iff (g : G) :
    (∃! f : OriginalPi1 →* G, f actualGenerator = g) ↔ g^2=1 := by
  constructor
  · rintro ⟨f,hf,_⟩
    rw [← hf,← map_pow,actualGenerator_square,map_one]
  · intro hg
    refine ⟨originalRepresentation g hg,originalRepresentation_generator g hg,?_⟩
    intro f hf
    apply original_hom_ext
    rw [hf,originalRepresentation_generator]

def originalRepresentationEquiv (G : Type*) [Group G] :
    (OriginalPi1 →* G) ≃ {g : G // g^2=1} where
  toFun f := ⟨f actualGenerator,by rw [← map_pow,actualGenerator_square,map_one]⟩
  invFun g := originalRepresentation g.val g.property
  left_inv f := original_hom_ext (originalRepresentation_generator _ _)
  right_inv g := Subtype.ext (originalRepresentation_generator _ _)

theorem originalRepresentationEquiv_evaluation (f : OriginalPi1 →* G) :
    (originalRepresentationEquiv G f).val = f actualGenerator := rfl

end RauzyN4.ProjectiveOriginalRepresentations
