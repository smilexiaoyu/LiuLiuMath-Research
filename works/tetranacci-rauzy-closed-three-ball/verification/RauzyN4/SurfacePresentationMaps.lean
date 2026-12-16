import RauzyN4.FrozenSurfacePresentationGoal
import RauzyN4.GroupIntertwining

/-! The literal one-relator quotient maps into the explicit free-by-cyclic
model. The relator is checked in that model, not assumed as a field. -/
noncomputable section
namespace RauzyN4.SurfacePresentationMaps
open SurfacePresentationGoal SurfaceFreeShift GroupIntertwining
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {A : Type*} (twisted : Bool) (w : FreeGroup A)

def T : Model twisted w := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
def B : Model twisted w := SemidirectProduct.inl meridian

def modelGenerator : Letters A → Model twisted w
  | Sum.inl false => T twisted w
  | Sum.inl true => B twisted w
  | Sum.inr a => SemidirectProduct.inl (letter 0 a)

theorem lift_extras {G : Type*} [Group G] (f : Letters A → G) (u : FreeGroup A) :
    FreeGroup.lift f (extras u) = FreeGroup.lift (fun a => f (Sum.inr a)) u := by
  have he : (FreeGroup.lift f).comp extras = FreeGroup.lift (fun a => f (Sum.inr a)) := by
    apply FreeGroup.ext_hom
    intro a
    rfl
  exact DFunLike.congr_fun he u

theorem model_extras (u : FreeGroup A) :
    FreeGroup.lift (modelGenerator twisted w) (extras u) =
      (SemidirectProduct.inl (layer 0 u) : Model twisted w) := by
  rw [lift_extras]
  have he : FreeGroup.lift (fun a => modelGenerator twisted w (Sum.inr a)) =
      (SemidirectProduct.inl : F A →* Model twisted w).comp (layer 0) := by
    apply FreeGroup.ext_hom
    intro a
    rfl
  exact DFunLike.congr_fun he u

theorem model_relation : FreeGroup.lift (modelGenerator twisted w) (relator twisted w) = 1 := by
  have hconj : T twisted w * B twisted w * (T twisted w)⁻¹ =
      (SemidirectProduct.inl (forward twisted w meridian) : Model twisted w) := by
    have h := SemidirectProduct.inl_aut (φ := action twisted w)
      (Multiplicative.ofAdd (1 : ℤ)) (meridian : F A)
    have hact : action twisted w (Multiplicative.ofAdd (1 : ℤ)) meridian =
        forward twisted w meridian := by
      change (shift twisted w ^ (1 : ℤ)) meridian = _
      rw [zpow_one]
      rfl
    rw [hact] at h
    simpa only [T,B,map_inv] using h.symm
  cases twisted <;>
    simp only [relator,Bool.false_eq_true,ite_false,ite_true,map_mul,map_inv,SurfacePresentationGoal.t,SurfacePresentationGoal.b,
      FreeGroup.lift_apply_of,modelGenerator,model_extras] <;>
    rw [hconj] <;>
    simp [forward_meridian,B,map_mul,map_inv,mul_assoc]

def intoModel : SurfaceGroup twisted w →* Model twisted w :=
  PresentedGroup.toGroup (f := modelGenerator twisted w)
    (by intro r hr; rcases Set.mem_singleton_iff.mp hr with rfl; exact model_relation twisted w)

@[simp] theorem intoModel_of (a : Letters A) :
    intoModel twisted w (PresentedGroup.of a) = modelGenerator twisted w a :=
  PresentedGroup.toGroup.of _

/-- Actual generators in the original quotient group. -/
def sourceT : SurfaceGroup twisted w := PresentedGroup.of (Sum.inl false)
def sourceB : SurfaceGroup twisted w := PresentedGroup.of (Sum.inl true)
def sourceA (a : A) : SurfaceGroup twisted w := PresentedGroup.of (Sum.inr a)
def sourceWord (u : FreeGroup A) : SurfaceGroup twisted w :=
  FreeGroup.lift (sourceA twisted w) u

theorem source_relation : sourceT twisted w * sourceB twisted w *
    (sourceT twisted w)⁻¹ * (if twisted then sourceB twisted w else (sourceB twisted w)⁻¹) *
      sourceWord twisted w w = 1 := by
  have he : (PresentedGroup.mk ({relator twisted w} : Set (FreeGroup (Letters A)))).comp extras =
      FreeGroup.lift (sourceA twisted w) := by
    apply FreeGroup.ext_hom
    intro a
    rfl
  have h := PresentedGroup.one_of_mem (rels := ({relator twisted w} : Set (FreeGroup (Letters A))))
    (Set.mem_singleton (relator twisted w))
  have hw := DFunLike.congr_fun he w
  let m := PresentedGroup.mk ({relator twisted w} : Set (FreeGroup (Letters A)))
  have hchoice : m (if twisted then SurfacePresentationGoal.b else SurfacePresentationGoal.b⁻¹) =
      if twisted then sourceB twisted w else (sourceB twisted w)⁻¹ := by
    cases twisted <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_inv] <;> rfl
  change m (t * SurfacePresentationGoal.b * t⁻¹ *
    (if twisted then SurfacePresentationGoal.b else SurfacePresentationGoal.b⁻¹) * extras w) = 1 at h
  change m (extras w) = sourceWord twisted w w at hw
  have ht : m t = sourceT twisted w := rfl
  have hb : m SurfacePresentationGoal.b = sourceB twisted w := rfl
  simpa only [map_mul,map_inv,hchoice,hw,ht,hb] using h

theorem source_conjugation : sourceT twisted w * sourceB twisted w *
    (sourceT twisted w)⁻¹ = (sourceWord twisted w w)⁻¹ *
      (if twisted then (sourceB twisted w)⁻¹ else sourceB twisted w) := by
  have h := source_relation twisted w
  have he : sourceT twisted w * sourceB twisted w * (sourceT twisted w)⁻¹ =
      ((if twisted then sourceB twisted w else (sourceB twisted w)⁻¹) * sourceWord twisted w w)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [mul_assoc] using h
  rw [he,mul_inv_rev]
  cases twisted <;> simp

end RauzyN4.SurfacePresentationMaps
