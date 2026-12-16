import RauzyN4.VertexFreeGroupoid
import RauzyN4.CoproductActionGroupoid
import RauzyN4.OrbitActionGauge

/-! An actual orbit-stabilizer presentation of the action groupoid of a
free product.  The chosen root is the representative of its left orbit.
All free-assembly hypotheses are constructed from the given action. -/
noncomputable section
open CategoryTheory CategoryTheory.ActionCategory
open RauzyN4.CoproductActionGroupoid RauzyN4.OrbitActionGauge
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

universe u

namespace RauzyN4.CoproductOrbitPresentation

variable (L R X : Type u) [Group L] [Group R] [MulAction (Monoid.Coprod L R) X]
variable (x₀ : X)

def leftData : @ActionOrbitData.System L X inferInstance
    (MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)) x₀ :=
  @ActionOrbitData.canonical L X inferInstance
    (MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)) x₀

def rightData : @ActionOrbitData.System R X inferInstance
    (MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)) x₀ :=
  @ActionOrbitData.canonical R X inferInstance
    (MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)) x₀

abbrev Index : Type u := by
  letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
  letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
  exact (leftData L R X x₀).Index ⊕ (rightData L R X x₀).Index

def point : Index L R X x₀ → ActionCategory (Monoid.Coprod L R) X := by
  letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
  letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
  exact fun
    | Sum.inl i => (leftData L R X x₀).rep i
    | Sum.inr i => (rightData L R X x₀).rep i

def vertexGroup : Index L R X x₀ → GrpCat.{u} := by
  letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
  letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
  exact fun
    | Sum.inl i => GrpCat.of (End (OrbitActionGauge.obj (K := L) ((leftData L R X x₀).rep i) : LeftCategory L R X))
    | Sum.inr i => GrpCat.of (End (OrbitActionGauge.obj (K := R) ((rightData L R X x₀).rep i) : RightCategory L R X))

def vertexMap : ∀ i : Index L R X x₀,
    vertexGroup L R X x₀ i →* End (point L R X x₀ i) := by
  letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
  letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
  intro i
  cases i with
  | inl i => exact (leftFunctor L R X).mapEnd (OrbitActionGauge.obj (K := L) ((leftData L R X x₀).rep i) : LeftCategory L R X)
  | inr i => exact (rightFunctor L R X).mapEnd (OrbitActionGauge.obj (K := R) ((rightData L R X x₀).rep i) : RightCategory L R X)

abbrev object (x : X) : VertexFreeGroupoid.Generators (ActionCategory (Monoid.Coprod L R) X) :=
  (x : ActionCategory (Monoid.Coprod L R) X)

def leftRep (x : X) : X := by
  letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
  exact (leftData L R X x₀).rep ((leftData L R X x₀).index x)

def rightRep (x : X) : X := by
  letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
  exact (rightData L R X x₀).rep ((rightData L R X x₀).index x)

inductive StarArrow : VertexFreeGroupoid.Generators (ActionCategory (Monoid.Coprod L R) X) →
    VertexFreeGroupoid.Generators (ActionCategory (Monoid.Coprod L R) X) → Type u
  | left (x : X) (hx : x ≠ leftRep L R X x₀ x) :
      StarArrow (object L R X (leftRep L R X x₀ x))
        (object L R X x)
  | right (x : X) (hx : x ≠ rightRep L R X x₀ x) :
      StarArrow (object L R X (rightRep L R X x₀ x))
        (object L R X x)

def edge {a b} (e : StarArrow L R X x₀ a b) :
    (show ActionCategory (Monoid.Coprod L R) X from a) ⟶ b := by
  letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
  letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
  cases e with
  | left x hx => exact (leftFunctor L R X).map (OrbitActionGauge.star (leftData L R X x₀) x)
  | right x hx => exact (rightFunctor L R X).map (OrbitActionGauge.star (rightData L R X x₀) x)

private theorem label_star_rep {K : Type u} [Group K] [MulAction K X]
    {z : X} (d : ActionOrbitData.System K X z) {Y : Type u} [Group Y]
    (F : ActionCategory K X ⥤ CategoryTheory.SingleObj Y) (i : d.Index) :
    label F (OrbitActionGauge.star d (d.rep i)) = 1 := by
  have ht (j : d.Index) (hj : d.index (d.rep i) = j) (hji : j = i) :
      label F (transportHom d j (d.rep i) hj) = 1 := by
    cases hji
    rw [transportHom_rep, label_id]
  exact ht _ rfl (d.index_rep i)

def presentation : VertexFreeGroupoid (ActionCategory (Monoid.Coprod L R) X) where
  Index := Index L R X x₀
  vertexGroup := vertexGroup L R X x₀
  point := point L R X x₀
  vertexMap := vertexMap L R X x₀
  quiverGenerators := ⟨StarArrow L R X x₀⟩
  edge := edge L R X x₀
  unique_lift := by
    classical
    letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
    letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
    intro Y _ v f
    let dL := leftData L R X x₀
    let dR := rightData L R X x₀
    let vL : ∀ i : dL.Index, End (OrbitActionGauge.obj (K := L) (dL.rep i) : LeftCategory L R X) →* Y :=
      fun i => v (Sum.inl i)
    let vR : ∀ i : dR.Index, End (OrbitActionGauge.obj (K := R) (dR.rep i) : RightCategory L R X) →* Y :=
      fun i => v (Sum.inr i)
    let wL : X → Y := fun x => if h : x = dL.rep (dL.index x) then 1 else f (StarArrow.left x h)
    let wR : X → Y := fun x => if h : x = dR.rep (dR.index x) then 1 else f (StarArrow.right x h)
    have hwL : ∀ i, wL (dL.rep i) = 1 := by
      intro i
      have hi : dL.rep i = dL.rep (dL.index (dL.rep i)) := by rw [dL.index_rep]
      exact dif_pos hi
    have hwR : ∀ i, wR (dR.rep i) = 1 := by
      intro i
      have hi : dR.rep i = dR.rep (dR.index (dR.rep i)) := by rw [dR.index_rep]
      exact dif_pos hi
    let FL := gauge dL vL wL
    let FR := gauge dR vR wR
    obtain ⟨F, hF, hu⟩ := exists_extension L R X FL FR
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · intro i g
      cases i with
      | inl i =>
          have hg := eq_of_heq (Functor.hcongr_hom hF.1 g)
          exact hg.trans (gauge_vertex dL vL wL hwL i g)
      | inr i =>
          have hg := eq_of_heq (Functor.hcongr_hom hF.2 g)
          exact hg.trans (gauge_vertex dR vR wR hwR i g)
    · intro a b e
      cases e with
      | left x hx =>
          have hg := eq_of_heq (Functor.hcongr_hom hF.1 (OrbitActionGauge.star dL x))
          exact hg.trans ((gauge_star dL vL wL hwL x).trans (dif_neg hx))
      | right x hx =>
          have hg := eq_of_heq (Functor.hcongr_hom hF.2 (OrbitActionGauge.star dR x))
          exact hg.trans ((gauge_star dR vR wR hwR x).trans (dif_neg hx))
    · intro E hE
      apply hu E
      constructor
      · apply gauge_unique dL vL wL hwL (leftFunctor L R X ⋙ E)
        · intro i g
          exact hE.1 (Sum.inl i) g
        · intro x
          by_cases hx : x = dL.rep (dL.index x)
          · calc
              label (leftFunctor L R X ⋙ E) (OrbitActionGauge.star dL x) =
                  label (leftFunctor L R X ⋙ E) (OrbitActionGauge.star dL (dL.rep (dL.index x))) :=
                congrArg (fun y => label (leftFunctor L R X ⋙ E) (OrbitActionGauge.star dL y)) hx
              _ = 1 := label_star_rep X dL (leftFunctor L R X ⋙ E) (dL.index x)
              _ = wL x := by simp only [wL, dif_pos hx]
          · exact (hE.2 _ _ (StarArrow.left x hx)).trans (by simp only [wL, dif_neg hx])
      · apply gauge_unique dR vR wR hwR (rightFunctor L R X ⋙ E)
        · intro i g
          exact hE.1 (Sum.inr i) g
        · intro x
          by_cases hx : x = dR.rep (dR.index x)
          · calc
              label (rightFunctor L R X ⋙ E) (OrbitActionGauge.star dR x) =
                  label (rightFunctor L R X ⋙ E) (OrbitActionGauge.star dR (dR.rep (dR.index x))) :=
                congrArg (fun y => label (rightFunctor L R X ⋙ E) (OrbitActionGauge.star dR y)) hx
              _ = 1 := label_star_rep X dR (rightFunctor L R X ⋙ E) (dR.index x)
              _ = wR x := by simp only [wR, dif_pos hx]
          · exact (hE.2 _ _ (StarArrow.right x hx)).trans (by simp only [wR, dif_neg hx])

def rootIndex : Index L R X x₀ := by
  letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
  letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
  exact Sum.inl ((leftData L R X x₀).index x₀)

theorem point_rootIndex : point L R X x₀ (rootIndex L R X x₀) =
    (x₀ : ActionCategory (Monoid.Coprod L R) X) := by
  letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
  letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
  change ActionCategory.objEquiv _ _ ((leftData L R X x₀).rep ((leftData L R X x₀).index x₀)) =
    ActionCategory.objEquiv _ _ x₀
  exact congrArg (ActionCategory.objEquiv _ _) (leftData L R X x₀).rep_root

end RauzyN4.CoproductOrbitPresentation
