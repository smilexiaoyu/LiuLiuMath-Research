import RauzyN4.OriginalRootPunctureGeneratedStageCategory

/-! Actual realized equality is precisely equality in a common target of the
GENERATED comparison category. This gives well-defined descent from original
singular H1 into every cocone, without adding realization-equality morphisms. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.StageSystem
open UniformStage
set_option autoImplicit false
set_option maxHeartbeats 10000000
variable {r : Fin 12} {x : rootContact r}

/-- Equality is witnessed by whole-stage arrows, not by arrows attached only
to the two selected classes. -/
theorem realization_eq_iff_common_target {A B : Stage r x}
    (a : hitSimplicialH1 r x A.depth) (b : hitSimplicialH1 r x B.depth) :
    hitNerveToSingularH1 r x A.depth a = hitNerveToSingularH1 r x B.depth b ↔
      ∃ Q : Stage r x, ∃ f : A ⟶ Q, ∃ g : B ⟶ Q, f.val a = g.val b := by
  constructor
  · intro hab
    obtain ⟨Q,f,g,_⟩ := common_target A B
    have hQ : hitNerveToSingularH1 r x Q.depth (f.val a) =
        hitNerveToSingularH1 r x Q.depth (g.val b) :=
      (LinearMap.congr_fun (morphism_realization f) a).trans
        (hab.trans (LinearMap.congr_fun (morphism_realization g) b).symm)
    obtain ⟨D,k,hk,hdetect⟩ :=
      exists_stage_data_detecting_all_realized_equalities r x Q.depth 0
    exact ⟨⟨targetDepth D⟩,f ≫ ofTransition D k hk,g ≫ ofTransition D k hk,
      (hdetect (f.val a) (g.val b)).mpr hQ⟩
  · rintro ⟨Q,f,g,h⟩
    exact (LinearMap.congr_fun (morphism_realization f) a).symm.trans
      ((congrArg (hitNerveToSingularH1 r x Q.depth) h).trans
        (LinearMap.congr_fun (morphism_realization g) b))

theorem cocone_apply {A B : Stage r x} (c : Cocone (diagram r x))
    (f : A ⟶ B) (a : hitSimplicialH1 r x A.depth) :
    c.ι.app B (f.val a) = c.ι.app A a := by
  exact congrArg (fun h : (diagram r x).obj A ⟶ c.pt => h a) (c.w f)

theorem cocone_values_equal {A B : Stage r x} (c : Cocone (diagram r x))
    (a : hitSimplicialH1 r x A.depth) (b : hitSimplicialH1 r x B.depth)
    (h : hitNerveToSingularH1 r x A.depth a = hitNerveToSingularH1 r x B.depth b) :
    c.ι.app A a = c.ι.app B b := by
  obtain ⟨Q,f,g,hfg⟩ := (realization_eq_iff_common_target a b).mp h
  exact (cocone_apply c f a).symm.trans
    ((congrArg (fun z => c.ι.app Q z) hfg).trans (cocone_apply c g b))

theorem representative_exists (y : integralSingularHomology 1 (Puncture r x)) :
    ∃ A : Stage r x, ∃ a : hitSimplicialH1 r x A.depth,
      hitNerveToSingularH1 r x A.depth a = y := by
  obtain ⟨n,_,a,ha⟩ := every_class_has_arbitrarily_deep_stage_representative r x 0 y
  exact ⟨⟨n⟩,a,ha⟩

def representativeStage (y : integralSingularHomology 1 (Puncture r x)) : Stage r x :=
  Classical.choose (representative_exists y)

def representativeClass (y : integralSingularHomology 1 (Puncture r x)) :
    hitSimplicialH1 r x (representativeStage y).depth :=
  Classical.choose (Classical.choose_spec (representative_exists y))

theorem representative_spec (y : integralSingularHomology 1 (Puncture r x)) :
    hitNerveToSingularH1 r x (representativeStage y).depth (representativeClass y) = y :=
  Classical.choose_spec (Classical.choose_spec (representative_exists y))

def coconeValue (c : Cocone (diagram r x))
    (y : integralSingularHomology 1 (Puncture r x)) : c.pt :=
  c.ι.app (representativeStage y) (representativeClass y)

theorem coconeValue_on_stage (c : Cocone (diagram r x)) (A : Stage r x)
    (a : hitSimplicialH1 r x A.depth) :
    coconeValue c (hitNerveToSingularH1 r x A.depth a) = c.ι.app A a :=
  cocone_values_equal c _ _ (representative_spec _)

/-- The descent is integer-linear; both summands are moved into ONE actual
finite stage before applying its cocone map. -/
def coconeDescentAdd (c : Cocone (diagram r x)) :
    (integralSingularHomology 1 (Puncture r x)) →+ c.pt where
  toFun := coconeValue c
  map_zero' := by
    have h := coconeValue_on_stage c (⟨0⟩ : Stage r x) 0
    rw [map_zero] at h
    exact h.trans (c.ι.app (⟨0⟩ : Stage r x)).hom.map_zero
  map_add' y z := by
    obtain ⟨n,_,a,ha⟩ := finite_classes_have_common_stage r x 0
      (fun b : Bool => if b then y else z)
    have hy : hitNerveToSingularH1 r x n (a true) = y := by simpa using ha true
    have hz : hitNerveToSingularH1 r x n (a false) = z := by simpa using ha false
    rw [←hy,←hz,←map_add]
    rw [coconeValue_on_stage c (⟨n⟩ : Stage r x),
      coconeValue_on_stage c (⟨n⟩ : Stage r x),
      coconeValue_on_stage c (⟨n⟩ : Stage r x)]
    exact map_add _ _ _

def coconeDescent (c : Cocone (diagram r x)) :
    (integralSingularHomology 1 (Puncture r x)) →ₗ[ℤ] c.pt :=
  intLinearMapOfAddMonoidHom (coconeDescentAdd c)

theorem coconeDescent_on_stage (c : Cocone (diagram r x)) (A : Stage r x)
    (a : hitSimplicialH1 r x A.depth) :
    coconeDescent c (hitNerveToSingularH1 r x A.depth a) = c.ι.app A a :=
  coconeValue_on_stage c A a

end RauzyN4.PunctureGeometry.StageSystem
