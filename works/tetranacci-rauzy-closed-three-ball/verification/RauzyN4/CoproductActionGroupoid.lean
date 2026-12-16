import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Algebra.Group.Action.Hom

/-! The action groupoid of an actual group free product has the expected
free gluing property over its common object set.  This is proved directly
by currying to a permutation semidirect product and using Coprod.lift. -/
noncomputable section
open CategoryTheory CategoryTheory.ActionCategory
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

universe u

namespace RauzyN4.CoproductActionGroupoid

section ActionMap
variable {K G X Y : Type u} [Group K] [Group G] [MulAction G X] [Group Y]

def actionMap (f : K →* G) :
    letI : MulAction K X := MulAction.compHom X f
    ActionCategory K X ⥤ ActionCategory G X := by
  letI : MulAction K X := MulAction.compHom X f
  exact {
    obj := fun x => (x.back : ActionCategory G X)
    map := fun a => ⟨f a.val, a.property⟩
    map_id := fun x => Subtype.ext (map_one f)
    map_comp := fun a b => Subtype.ext (map_mul f b.val a.val) }

theorem curry_map (F : ActionCategory G X ⥤ CategoryTheory.SingleObj Y)
    {a b : ActionCategory G X} (p : a ⟶ b) :
    (curry F p.val).left b.back = F.map p := by
  cases p using ActionCategory.cases
  rfl

theorem curry_injective : Function.Injective
    (curry : (ActionCategory G X ⥤ CategoryTheory.SingleObj Y) →
      (G →* (X → Y) ⋊[mulAutArrow] G)) := by
  intro F E h
  apply Functor.hext
  · intro x
    exact Unit.ext _ _
  · apply ActionCategory.cases
    intro x g
    apply heq_of_eq
    change (curry F g).left x = (curry E g).left x
    exact congrArg (fun z => (z g).left x) h

def liftWreath (f : K →* G) :
    letI : MulAction K X := MulAction.compHom X f
    ((X → Y) ⋊[mulAutArrow] K) →* ((X → Y) ⋊[mulAutArrow] G) := by
  letI : MulAction K X := MulAction.compHom X f
  refine SemidirectProduct.map (MonoidHom.id _) f ?_
  intro k
  ext a x
  change a (f (k⁻¹) • x) = a ((f k)⁻¹ • x)
  rw [map_inv]

end ActionMap

section Coproduct
variable (L R X : Type u) [Group L] [Group R] [MulAction (Monoid.Coprod L R) X]

abbrev LeftCategory := @ActionCategory L inferInstance X
  (MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R))

abbrev RightCategory := @ActionCategory R inferInstance X
  (MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R))

def leftFunctor : LeftCategory L R X ⥤ ActionCategory (Monoid.Coprod L R) X :=
  actionMap (Monoid.Coprod.inl : L →* Monoid.Coprod L R)

def rightFunctor : RightCategory L R X ⥤ ActionCategory (Monoid.Coprod L R) X :=
  actionMap (Monoid.Coprod.inr : R →* Monoid.Coprod L R)

theorem ext_functor {Y : Type u} [Group Y]
    (F E : ActionCategory (Monoid.Coprod L R) X ⥤ CategoryTheory.SingleObj Y)
    (hl : leftFunctor L R X ⋙ F = leftFunctor L R X ⋙ E)
    (hr : rightFunctor L R X ⋙ F = rightFunctor L R X ⋙ E) : F = E := by
  letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
  letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
  apply curry_injective
  apply Monoid.Coprod.hom_ext
  · apply MonoidHom.ext
    intro l
    apply SemidirectProduct.ext
    · funext x
      have h := eq_of_heq (Functor.hcongr_hom hl (homOfPair x l))
      have hF := curry_map F ((leftFunctor L R X).map (homOfPair x l))
      have hE := curry_map E ((leftFunctor L R X).map (homOfPair x l))
      exact hF.trans (h.trans hE.symm)
    · rfl
  · apply MonoidHom.ext
    intro r
    apply SemidirectProduct.ext
    · funext x
      have h := eq_of_heq (Functor.hcongr_hom hr (homOfPair x r))
      have hF := curry_map F ((rightFunctor L R X).map (homOfPair x r))
      have hE := curry_map E ((rightFunctor L R X).map (homOfPair x r))
      exact hF.trans (h.trans hE.symm)
    · rfl

/-- Every pair of actual factor-action functors has a unique common
extension, with no compatibility condition on distinct-object transports. -/
theorem exists_extension {Y : Type u} [Group Y]
    (Fₗ : LeftCategory L R X ⥤ CategoryTheory.SingleObj Y)
    (Fᵣ : RightCategory L R X ⥤ CategoryTheory.SingleObj Y) :
    ∃! F : ActionCategory (Monoid.Coprod L R) X ⥤ CategoryTheory.SingleObj Y,
      leftFunctor L R X ⋙ F = Fₗ ∧ rightFunctor L R X ⋙ F = Fᵣ := by
  letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
  letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
  let l : L →* (X → Y) ⋊[mulAutArrow] Monoid.Coprod L R :=
    (liftWreath (X := X) (Y := Y) (Monoid.Coprod.inl : L →* Monoid.Coprod L R)).comp (curry Fₗ)
  let r : R →* (X → Y) ⋊[mulAutArrow] Monoid.Coprod L R :=
    (liftWreath (X := X) (Y := Y) (Monoid.Coprod.inr : R →* Monoid.Coprod L R)).comp (curry Fᵣ)
  let φ := Monoid.Coprod.lift l r
  have hφ : SemidirectProduct.rightHom.comp φ = MonoidHom.id (Monoid.Coprod L R) := by
    apply Monoid.Coprod.hom_ext
    · ext a
      rfl
    · ext a
      rfl
  let F := uncurry φ (fun g => DFunLike.congr_fun hφ g)
  have hL : leftFunctor L R X ⋙ F = Fₗ := by
    apply Functor.hext
    · intro x
      exact Unit.ext _ _
    · apply ActionCategory.cases
      intro x a
      apply heq_of_eq
      change (φ (Monoid.Coprod.inl a)).left x = Fₗ.map (homOfPair x a)
      rfl
  have hR : rightFunctor L R X ⋙ F = Fᵣ := by
    apply Functor.hext
    · intro x
      exact Unit.ext _ _
    · apply ActionCategory.cases
      intro x a
      apply heq_of_eq
      change (φ (Monoid.Coprod.inr a)).left x = Fᵣ.map (homOfPair x a)
      rfl
  refine ⟨F, ⟨hL, hR⟩, ?_⟩
  intro E hE
  exact ext_functor L R X E F (hE.1.trans hL.symm) (hE.2.trans hR.symm)

end Coproduct
end RauzyN4.CoproductActionGroupoid
