import RauzyN4.DisconnectedHNNDetector
import RauzyN4.FaithfulComponentRepresentation
import Mathlib.CategoryTheory.Whiskering

/-! Actual inclusion injectivity for arbitrary two-open-set covers.

The overlap can have any number of path components.  The two maps from
each overlap based fundamental group are assumed injective.  A compatible
faithful detector is constructed internally by simultaneous HNN extensions
and a pointwise gauge, then consumed by the actual groupoid van Kampen map.
-/

noncomputable section
open CategoryTheory Set Function
open scoped ContinuousMap
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.DisconnectedOpenCoverGluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

universe u v

theorem faithful_comp_group_hom
    {C : Type u} [Groupoid C] {G H : Type v} [Group G] [Group H]
    (F : C ⥤ SingleObj G) (hF : F.Faithful) (f : G →* H) (hf : Injective f) :
    (F ⋙ f.toFunctor).Faithful := by
  letI : F.Faithful := hF
  constructor
  intro x y p q hpq
  apply F.map_injective
  apply hf
  exact hpq

def gaugeFunctor
    {C : Type u} [Groupoid C] {G : Type v} [Group G]
    (F : C ⥤ SingleObj G) (d : C → G) : C ⥤ SingleObj G where
  obj _ := SingleObj.star _
  map {x y} p := (d y)⁻¹ * F.map p * d x
  map_id x := by
    change (d x)⁻¹ * F.map (𝟙 x) * d x = (1 : G)
    rw [F.map_id]
    change (d x)⁻¹ * 1 * d x = 1
    simp
  map_comp {x y z} p q := by
    change (d z)⁻¹ * F.map (p ≫ q) * d x =
      ((d z)⁻¹ * F.map q * d y) * ((d y)⁻¹ * F.map p * d x)
    rw [F.map_comp]
    change (d z)⁻¹ * (F.map q * F.map p) * d x =
      ((d z)⁻¹ * F.map q * d y) * ((d y)⁻¹ * F.map p * d x)
    simp [mul_assoc]

theorem gaugeFunctor_faithful
    {C : Type u} [Groupoid C] {G : Type v} [Group G]
    (F : C ⥤ SingleObj G) (d : C → G) (hF : F.Faithful) :
    (gaugeFunctor F d).Faithful := by
  letI : F.Faithful := hF
  constructor
  intro x y p q hpq
  apply F.map_injective
  have h := congrArg (fun z : G => d y * z * (d x)⁻¹) hpq
  simpa [gaugeFunctor, mul_assoc] using h

variable {X : Type u} [TopologicalSpace X] (U V : Set X)

def SideFactor : Bool → Type u
  | false => FaithfulComponentRepresentation.RepresentationGroup U
  | true => FaithfulComponentRepresentation.RepresentationGroup V

instance sideFactorGroup (i : Bool) : Group (SideFactor U V i) := by
  cases i <;> dsimp only [SideFactor] <;> infer_instance

abbrev BaseGroup := Monoid.CoprodI (SideFactor U V)

def leftRepresentation : FundamentalGroupoid U ⥤ SingleObj (BaseGroup U V) :=
  FaithfulComponentRepresentation.representation U ⋙
    (Monoid.CoprodI.of (M := SideFactor U V) (i := false)).toFunctor

def rightRepresentation : FundamentalGroupoid V ⥤ SingleObj (BaseGroup U V) :=
  FaithfulComponentRepresentation.representation V ⋙
    (Monoid.CoprodI.of (M := SideFactor U V) (i := true)).toFunctor

theorem leftRepresentation_faithful : (leftRepresentation U V).Faithful :=
  faithful_comp_group_hom _ (FaithfulComponentRepresentation.representation_faithful U)
    _ (Monoid.CoprodI.of_injective (M := SideFactor U V) false)

theorem rightRepresentation_faithful : (rightRepresentation U V).Faithful :=
  faithful_comp_group_hom _ (FaithfulComponentRepresentation.representation_faithful V)
    _ (Monoid.CoprodI.of_injective (M := SideFactor U V) true)

abbrev Edge := FaithfulComponentRepresentation.Skeleton (↑(U ∩ V))
abbrev EdgeGroup (e : Edge U V) :=
  FaithfulComponentRepresentation.VertexGroup (↑(U ∩ V)) e

abbrev edgeInclusion := CategoryTheory.Subgroupoid.hom
  (CategoryTheory.Subgroupoid.full
    (FaithfulComponentRepresentation.representativeObjects (↑(U ∩ V))))

def edgeLeft (e : Edge U V) : EdgeGroup U V e →* BaseGroup U V where
  toFun p := (edgeInclusion U V ⋙ FundamentalGroupoid.map (interToLeft U V) ⋙
    leftRepresentation U V).map (show e ⟶ e from p)
  map_one' := (edgeInclusion U V ⋙ FundamentalGroupoid.map (interToLeft U V) ⋙
    leftRepresentation U V).map_id e
  map_mul' p q := (edgeInclusion U V ⋙ FundamentalGroupoid.map (interToLeft U V) ⋙
    leftRepresentation U V).map_comp q p

def edgeRight (e : Edge U V) : EdgeGroup U V e →* BaseGroup U V where
  toFun p := (edgeInclusion U V ⋙ FundamentalGroupoid.map (interToRight U V) ⋙
    rightRepresentation U V).map (show e ⟶ e from p)
  map_one' := (edgeInclusion U V ⋙ FundamentalGroupoid.map (interToRight U V) ⋙
    rightRepresentation U V).map_id e
  map_mul' p q := (edgeInclusion U V ⋙ FundamentalGroupoid.map (interToRight U V) ⋙
    rightRepresentation U V).map_comp q p

theorem edgeLeft_injective
    (hleft : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToLeft U V) z))
    (e : Edge U V) : Injective (edgeLeft U V e) := by
  letI : (leftRepresentation U V).Faithful := leftRepresentation_faithful U V
  intro p q hpq
  apply Subtype.ext
  apply hleft e.1.as
  apply (leftRepresentation U V).map_injective
  exact hpq

theorem edgeRight_injective
    (hright : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToRight U V) z))
    (e : Edge U V) : Injective (edgeRight U V e) := by
  letI : (rightRepresentation U V).Faithful := rightRepresentation_faithful U V
  intro p q hpq
  apply Subtype.ext
  apply hright e.1.as
  apply (rightRepresentation U V).map_injective
  exact hpq

variable
  (hleft : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToLeft U V) z))
  (hright : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToRight U V) z))

abbrev DetectionGroup := DisconnectedHNNDetector.Detector
  (edgeLeft U V) (edgeRight U V)
  (edgeLeft_injective U V hleft) (edgeRight_injective U V hright)

def baseEmbedding : BaseGroup U V →* DetectionGroup U V hleft hright :=
  DisconnectedHNNDetector.embedding _ _ _ _

theorem baseEmbedding_injective : Injective (baseEmbedding U V hleft hright) :=
  DisconnectedHNNDetector.embedding_injective _ _ _ _

def leftDetected : FundamentalGroupoid U ⥤ SingleObj (DetectionGroup U V hleft hright) :=
  leftRepresentation U V ⋙ (baseEmbedding U V hleft hright).toFunctor

def rightDetected : FundamentalGroupoid V ⥤ SingleObj (DetectionGroup U V hleft hright) :=
  rightRepresentation U V ⋙ (baseEmbedding U V hleft hright).toFunctor

theorem leftDetected_faithful : (leftDetected U V hleft hright).Faithful :=
  faithful_comp_group_hom _ (leftRepresentation_faithful U V) _
    (baseEmbedding_injective U V hleft hright)

theorem rightDetected_faithful : (rightDetected U V hleft hright).Faithful :=
  faithful_comp_group_hom _ (rightRepresentation_faithful U V) _
    (baseEmbedding_injective U V hleft hright)

def stableLetter (e : Edge U V) : DetectionGroup U V hleft hright :=
  DisconnectedHNNDetector.stableLetter _ _ _ _ e

def skeletonConjugacy :
    edgeInclusion U V ⋙ FundamentalGroupoid.map (interToLeft U V) ⋙
        leftDetected U V hleft hright ≅
      edgeInclusion U V ⋙ FundamentalGroupoid.map (interToRight U V) ⋙
        rightDetected U V hleft hright :=
  NatIso.ofComponents (fun e =>
    { hom := stableLetter U V hleft hright e
      inv := show DetectionGroup U V hleft hright from
        (stableLetter U V hleft hright e)⁻¹
      hom_inv_id := by
        change (stableLetter U V hleft hright e)⁻¹ *
          stableLetter U V hleft hright e = 1
        simp
      inv_hom_id := by
        change stableLetter U V hleft hright e *
          (stableLetter U V hleft hright e)⁻¹ = 1
        simp }) (by
    intro e e' p
    have he := FaithfulComponentRepresentation.skeleton_eq_of_hom (↑(U ∩ V)) e e' p
    subst e'
    exact DisconnectedHNNDetector.stableLetter_relation
      (edgeLeft U V) (edgeRight U V)
      (edgeLeft_injective U V hleft) (edgeRight_injective U V hright) e p)

def overlapConjugacy :
    FundamentalGroupoid.map (interToLeft U V) ⋙ leftDetected U V hleft hright ≅
      FundamentalGroupoid.map (interToRight U V) ⋙ rightDetected U V hleft hright :=
  (Functor.isoWhiskerRight (representativeRetractionCompInclusionIso
      (FaithfulComponentRepresentation.componentChoice (↑(U ∩ V))))
    (FundamentalGroupoid.map (interToLeft U V) ⋙ leftDetected U V hleft hright)).symm ≪≫
  Functor.isoWhiskerLeft (representativeRetraction
      (FaithfulComponentRepresentation.componentChoice (↑(U ∩ V))))
    (skeletonConjugacy U V hleft hright) ≪≫
  Functor.isoWhiskerRight (representativeRetractionCompInclusionIso
      (FaithfulComponentRepresentation.componentChoice (↑(U ∩ V))))
    (FundamentalGroupoid.map (interToRight U V) ⋙ rightDetected U V hleft hright)

def weight (y : FundamentalGroupoid V) : DetectionGroup U V hleft hright := by
  classical
  exact if hy : y.as.val ∈ U then
    (overlapConjugacy U V hleft hright).hom.app
      (FundamentalGroupoid.mk (⟨y.as.val, hy, y.as.property⟩ : ↑(U ∩ V)))
  else 1

theorem weight_at_overlap (z : FundamentalGroupoid (↑(U ∩ V))) :
    weight U V hleft hright ((FundamentalGroupoid.map (interToRight U V)).obj z) =
      (overlapConjugacy U V hleft hright).hom.app z := by
  classical
  simp only [weight, FundamentalGroupoid.map, interToRight, ContinuousMap.coe_mk,
    z.as.property.1, ↓reduceDIte]

def actualLocalDetector : LocalFunctorData U V (SingleObj (DetectionGroup U V hleft hright)) where
  left := leftDetected U V hleft hright
  right := gaugeFunctor (rightDetected U V hleft hright) (weight U V hleft hright)
  compatibility := by
    apply Functor.hext
    · intro z
      exact Subsingleton.elim _ _
    · intro x y p
      apply heq_of_eq
      change (leftDetected U V hleft hright).map
          ((FundamentalGroupoid.map (interToLeft U V)).map p) =
        (weight U V hleft hright ((FundamentalGroupoid.map (interToRight U V)).obj y))⁻¹ *
          (show DetectionGroup U V hleft hright from
            (rightDetected U V hleft hright).map
              ((FundamentalGroupoid.map (interToRight U V)).map p)) *
          weight U V hleft hright ((FundamentalGroupoid.map (interToRight U V)).obj x)
      rw [weight_at_overlap, weight_at_overlap]
      have hn := (overlapConjugacy U V hleft hright).hom.naturality p
      change
        (show DetectionGroup U V hleft hright from
          (overlapConjugacy U V hleft hright).hom.app y) *
            (leftDetected U V hleft hright).map
              ((FundamentalGroupoid.map (interToLeft U V)).map p) =
          (show DetectionGroup U V hleft hright from
            (rightDetected U V hleft hright).map
              ((FundamentalGroupoid.map (interToRight U V)).map p)) *
          (show DetectionGroup U V hleft hright from
            (overlapConjugacy U V hleft hright).hom.app x) at hn
      have hm := congrArg (fun k : DetectionGroup U V hleft hright =>
        (show DetectionGroup U V hleft hright from
          (overlapConjugacy U V hleft hright).hom.app y)⁻¹ * k) hn
      simpa [mul_assoc] using hm

include hleft hright

theorem injective_left
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (b : U) : Injective (FundamentalGroup.map (subsetToAmbient U) b) := by
  apply (FaithfulFundamentalGroupoid.faithful_map_iff (subsetToAmbient U)).mp _ b
  exact FaithfulFundamentalGroupoid.left_faithful_of_local_detector U V hU hV hcover
    (actualLocalDetector U V hleft hright) (leftDetected_faithful U V hleft hright)

theorem injective_right
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (b : V) : Injective (FundamentalGroup.map (subsetToAmbient V) b) := by
  apply (FaithfulFundamentalGroupoid.faithful_map_iff (subsetToAmbient V)).mp _ b
  exact FaithfulFundamentalGroupoid.right_faithful_of_local_detector U V hU hV hcover
    (actualLocalDetector U V hleft hright)
    (gaugeFunctor_faithful _ _ (rightDetected_faithful U V hleft hright))

end RauzyN4.DisconnectedOpenCoverGluing
