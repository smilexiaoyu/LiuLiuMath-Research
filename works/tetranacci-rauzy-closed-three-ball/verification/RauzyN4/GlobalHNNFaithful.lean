import RauzyN4.GlobalHNNReplay

/-! The explicit HNN cover detector is faithful on the whole ambient groupoid.

Replaying the detector in an arbitrary ambient representation yields exactly
a pointwise gauge of that representation.  The equality is proved by the
actual two-open-set groupoid van Kampen uniqueness theorem.  Applying it to
the already constructed faithful component representation detects ALL paths
and ALL mixed relations, not just elements lying in one cover side.
-/

noncomputable section
open CategoryTheory Set Function
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.GlobalHNNFaithful

open DisconnectedOpenCoverGluing GlobalHNNDetectionGoal GlobalHNNReplay

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v w

variable {X : Type u} [TopologicalSpace X] {U V : Set X}

def postcompose {G : Type v} [Group G] {K : Type w} [Group K]
    (D : LocalFunctorData U V (SingleObj G)) (r : G →* K) :
    LocalFunctorData U V (SingleObj K) where
  left := D.left ⋙ r.toFunctor
  right := D.right ⋙ r.toFunctor
  compatibility := congrArg (fun J => J ⋙ r.toFunctor) D.compatibility

theorem postcompose_extension {G : Type v} [Group G] {K : Type w} [Group K]
    (D : LocalFunctorData U V (SingleObj G)) (r : G →* K)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ) :
    D.extension hU hV hcover ⋙ r.toFunctor =
      (postcompose D r).extension hU hV hcover := by
  apply (postcompose D r).extension_unique hU hV hcover
  · change (FundamentalGroupoid.map (subsetToAmbient U) ⋙
      D.extension hU hV hcover) ⋙ r.toFunctor = D.left ⋙ r.toFunctor
    exact congrArg (fun J => J ⋙ r.toFunctor) (D.extension_comp_left hU hV hcover)
  · change (FundamentalGroupoid.map (subsetToAmbient V) ⋙
      D.extension hU hV hcover) ⋙ r.toFunctor = D.right ⋙ r.toFunctor
    exact congrArg (fun J => J ⋙ r.toFunctor) (D.extension_comp_right hU hV hcover)

variable (U V)
    (hleft : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToLeft U V) z))
    (hright : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToRight U V) z))
    {K : Type v} [Group K] (F : FundamentalGroupoid X ⥤ SingleObj K)
    (hcover : U ∪ V = univ)

theorem ambientGauge_left :
    FundamentalGroupoid.map (subsetToAmbient U) ⋙
        gaugeFunctor F (ambientWeight U V F hcover) =
      (postcompose (actualLocalDetector U V hleft hright)
        (replay U V F hleft hright)).left := by
  apply Functor.hext
  · intro x
    exact Subsingleton.elim _ _
  · intro x y p
    apply heq_of_eq
    change (ambientWeight U V F hcover
        ((FundamentalGroupoid.map (subsetToAmbient U)).obj y))⁻¹ *
        F.map ((FundamentalGroupoid.map (subsetToAmbient U)).map p) *
        ambientWeight U V F hcover
          ((FundamentalGroupoid.map (subsetToAmbient U)).obj x) =
      replay U V F hleft hright ((leftDetected U V hleft hright).map p)
    simp only [ambientWeight_left, replay_left, leftFunctor, Functor.comp_map]

theorem ambientGauge_right :
    FundamentalGroupoid.map (subsetToAmbient V) ⋙
        gaugeFunctor F (ambientWeight U V F hcover) =
      (postcompose (actualLocalDetector U V hleft hright)
        (replay U V F hleft hright)).right := by
  apply Functor.hext
  · intro x
    exact Subsingleton.elim _ _
  · intro x y p
    apply heq_of_eq
    change (ambientWeight U V F hcover
        ((FundamentalGroupoid.map (subsetToAmbient V)).obj y))⁻¹ *
        F.map ((FundamentalGroupoid.map (subsetToAmbient V)).map p) *
        ambientWeight U V F hcover
          ((FundamentalGroupoid.map (subsetToAmbient V)).obj x) =
      replay U V F hleft hright
        ((weight U V hleft hright y)⁻¹ *
          (show DetectionGroup U V hleft hright from
            (rightDetected U V hleft hright).map p) * weight U V hleft hright x)
    rw [ambientWeight_right U V F hleft hright,
      ambientWeight_right U V F hleft hright,
      map_mul, map_mul, map_inv, replay_right]
    change (rightWeight V F y * replay U V F hleft hright
        (weight U V hleft hright y))⁻¹ * (rightFunctor V F).map p *
        (rightWeight V F x * replay U V F hleft hright
          (weight U V hleft hright x)) = _
    simp only [mul_inv_rev, mul_assoc]

/-- The constructed replay of the GLOBAL detector is exactly the original
ambient representation with its explicit component-connector gauge. -/
theorem replay_detectorFunctor (hU : IsOpen U) (hV : IsOpen V) :
    detectorFunctor U V hleft hright hU hV hcover ⋙
        (replay U V F hleft hright).toFunctor =
      gaugeFunctor F (ambientWeight U V F hcover) := by
  calc
    detectorFunctor U V hleft hright hU hV hcover ⋙
        (replay U V F hleft hright).toFunctor =
        (postcompose (actualLocalDetector U V hleft hright)
          (replay U V F hleft hright)).extension hU hV hcover :=
      postcompose_extension _ _ hU hV hcover
    _ = gaugeFunctor F (ambientWeight U V F hcover) :=
      ((postcompose (actualLocalDetector U V hleft hright)
        (replay U V F hleft hright)).extension_unique hU hV hcover _
          (ambientGauge_left U V hleft hright F hcover)
          (ambientGauge_right U V hleft hright F hcover)).symm

/-- Global path faithfulness for the specified HNN group built from the
actual cover.  No connectedness or finite-overlap assumption is used. -/
theorem detectorFunctor_faithful (hU : IsOpen U) (hV : IsOpen V) :
    (detectorFunctor U V hleft hright hU hV hcover).Faithful := by
  let F₀ := FaithfulComponentRepresentation.representation X
  let r := replay U V F₀ hleft hright
  have heq : detectorFunctor U V hleft hright hU hV hcover ⋙ r.toFunctor =
      gaugeFunctor F₀ (ambientWeight U V F₀ hcover) :=
    replay_detectorFunctor U V hleft hright F₀ hcover hU hV
  letI : (gaugeFunctor F₀ (ambientWeight U V F₀ hcover)).Faithful :=
    gaugeFunctor_faithful F₀ _ (FaithfulComponentRepresentation.representation_faithful X)
  have hf : (detectorFunctor U V hleft hright hU hV hcover ⋙ r.toFunctor).Faithful := by
    rw [heq]
    infer_instance
  letI := hf
  constructor
  intro x y p q hpq
  apply (detectorFunctor U V hleft hright hU hV hcover ⋙ r.toFunctor).map_injective
  exact congrArg r hpq

/-- Every original ambient basepoint has an actual injective homomorphism
into the explicit simultaneous boundary HNN detector. -/
theorem detectorHom_injective (hU : IsOpen U) (hV : IsOpen V) (b : X) :
    Injective (detectorHom U V hleft hright hU hV hcover b) := by
  letI : (detectorFunctor U V hleft hright hU hV hcover).Faithful :=
    detectorFunctor_faithful U V hleft hright hcover hU hV
  exact (detectorFunctor U V hleft hright hU hV hcover).map_injective

/-- ALL relations of any actual source map are detected in that same HNN
group; the source map need not be injective or surjective. -/
theorem exact_relation_kernel (hU : IsOpen U) (hV : IsOpen V) (b : X)
    {A : Type w} [Group A] (e : A →* FundamentalGroup X b) :
    ((detectorHom U V hleft hright hU hV hcover b).comp e).ker = e.ker := by
  ext x
  change detectorHom U V hleft hright hU hV hcover b (e x) = 1 ↔ e x = 1
  constructor
  · intro hx
    exact detectorHom_injective U V hleft hright hcover hU hV b
      (hx.trans (map_one _).symm)
  · intro hx
    rw [hx, map_one]

theorem original_frozen_goal : FrozenGlobalHNNDetectionGoal.{u} := by
  intro Y _ P Q hP hQ hPQ hL hR
  exact detectorFunctor_faithful P Q hL hR hPQ hP hQ

end RauzyN4.GlobalHNNFaithful
