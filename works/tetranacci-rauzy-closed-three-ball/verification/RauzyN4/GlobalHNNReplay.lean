import RauzyN4.GlobalHNNDetectionGoal
import RauzyN4.HNNDetectorUniversalLift
import RauzyN4.GlobalComponentReplay

/-! Replay of the actual cover detector in any ambient group representation.

The stable-letter values are produced from the two actual component connector
gauges.  Their conjugacy equations follow from the literal commuting overlap
square.  No extension or faithful map out of the detector is supplied.
-/

noncomputable section
open CategoryTheory Set Function
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.GlobalHNNReplay

open DisconnectedOpenCoverGluing FaithfulComponentRepresentation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v

variable {X : Type u} [TopologicalSpace X] (U V : Set X)
    {K : Type v} [Group K] (F : FundamentalGroupoid X ⥤ SingleObj K)

def leftFunctor : FundamentalGroupoid U ⥤ SingleObj K :=
  FundamentalGroupoid.map (subsetToAmbient U) ⋙ F

def rightFunctor : FundamentalGroupoid V ⥤ SingleObj K :=
  FundamentalGroupoid.map (subsetToAmbient V) ⋙ F

def leftWeight (x : FundamentalGroupoid U) : K :=
  GlobalComponentReplay.weight (leftFunctor U F) x

def rightWeight (x : FundamentalGroupoid V) : K :=
  GlobalComponentReplay.weight (rightFunctor V F) x

def sideReplay : ∀ i, SideFactor U V i →* K
  | false => GlobalComponentReplay.replay (leftFunctor U F)
  | true => GlobalComponentReplay.replay (rightFunctor V F)

def baseReplay : BaseGroup U V →* K := Monoid.CoprodI.lift (sideReplay U V F)

theorem baseReplay_left {x y : FundamentalGroupoid U} (p : x ⟶ y) :
    baseReplay U V F ((leftRepresentation U V).map p) =
      (leftWeight U F y)⁻¹ * (leftFunctor U F).map p * leftWeight U F x := by
  exact GlobalComponentReplay.replay_map (leftFunctor U F) p

theorem baseReplay_right {x y : FundamentalGroupoid V} (p : x ⟶ y) :
    baseReplay U V F ((rightRepresentation U V).map p) =
      (rightWeight V F y)⁻¹ * (rightFunctor V F).map p * rightWeight V F x := by
  exact GlobalComponentReplay.replay_map (rightFunctor V F) p

theorem overlap_ambient_map {x y : FundamentalGroupoid (↑(U ∩ V))} (p : x ⟶ y) :
    (leftFunctor U F).map ((FundamentalGroupoid.map (interToLeft U V)).map p) =
      (rightFunctor V F).map ((FundamentalGroupoid.map (interToRight U V)).map p) := by
  have h := congrArg (fun J => J ⋙ F) (fundamentalGroupoid_coverSquare_commutes U V)
  exact eq_of_heq (Functor.hcongr_hom h p)

def stableValue (e : Edge U V) : K :=
  (rightWeight V F ((FundamentalGroupoid.map (interToRight U V)).obj e.1))⁻¹ *
    leftWeight U F ((FundamentalGroupoid.map (interToLeft U V)).obj e.1)

theorem stableValue_relation (e : Edge U V) (p : EdgeGroup U V e) :
    stableValue U V F e * baseReplay U V F (edgeLeft U V e p) =
      baseReplay U V F (edgeRight U V e p) * stableValue U V F e := by
  change stableValue U V F e *
      baseReplay U V F ((leftRepresentation U V).map
        ((FundamentalGroupoid.map (interToLeft U V)).map p.1)) =
    baseReplay U V F ((rightRepresentation U V).map
      ((FundamentalGroupoid.map (interToRight U V)).map p.1)) * stableValue U V F e
  rw [baseReplay_left, baseReplay_right, overlap_ambient_map]
  simp only [stableValue, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]

variable
    (hleft : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToLeft U V) z))
    (hright : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToRight U V) z))

def replay : DetectionGroup U V hleft hright →* K :=
  HNNDetectorUniversalLift.lift (edgeLeft U V) (edgeRight U V)
    (edgeLeft_injective U V hleft) (edgeRight_injective U V hright)
    (baseReplay U V F) (stableValue U V F) (stableValue_relation U V F)

@[simp] theorem replay_base (g : BaseGroup U V) :
    replay U V F hleft hright (baseEmbedding U V hleft hright g) =
      baseReplay U V F g := by
  exact HNNDetectorUniversalLift.lift_embedding _ _ _ _ _ _ _ _

@[simp] theorem replay_stable (e : Edge U V) :
    replay U V F hleft hright (stableLetter U V hleft hright e) =
      stableValue U V F e := by
  exact HNNDetectorUniversalLift.lift_stableLetter _ _ _ _ _ _ _ _

theorem replay_left {x y : FundamentalGroupoid U} (p : x ⟶ y) :
    replay U V F hleft hright ((leftDetected U V hleft hright).map p) =
      (leftWeight U F y)⁻¹ * (leftFunctor U F).map p * leftWeight U F x := by
  change replay U V F hleft hright
    (baseEmbedding U V hleft hright ((leftRepresentation U V).map p)) = _
  rw [replay_base, baseReplay_left]

theorem replay_right {x y : FundamentalGroupoid V} (p : x ⟶ y) :
    replay U V F hleft hright ((rightDetected U V hleft hright).map p) =
      (rightWeight V F y)⁻¹ * (rightFunctor V F).map p * rightWeight V F x := by
  change replay U V F hleft hright
    (baseEmbedding U V hleft hright ((rightRepresentation U V).map p)) = _
  rw [replay_base, baseReplay_right]

/-- Expose the exact three factors of the already accepted overlap isomorphism. -/
theorem overlapConjugacy_app (z : FundamentalGroupoid (↑(U ∩ V))) :
    (overlapConjugacy U V hleft hright).hom.app z =
      (show DetectionGroup U V hleft hright from (rightDetected U V hleft hright).map
          ((FundamentalGroupoid.map (interToRight U V)).map
            ((componentChoice (↑(U ∩ V))).normalizedHom z))) *
        stableLetter U V hleft hright
          ((representativeRetraction (componentChoice (↑(U ∩ V)))).obj z) *
        (show DetectionGroup U V hleft hright from (leftDetected U V hleft hright).map
          ((FundamentalGroupoid.map (interToLeft U V)).map
            ((componentChoice (↑(U ∩ V))).normalizedHom z)))⁻¹ := by
  simp only [overlapConjugacy, Functor.isoWhiskerRight, Functor.isoWhiskerLeft,
    representativeRetractionCompInclusionIso, skeletonConjugacy]
  simp [Functor.map_inv, SingleObj.comp_as_mul, SingleObj.inv_as_inv, mul_assoc]
  simp only [← FundamentalGroupoid.map_map, Functor.map_inv, SingleObj.inv_as_inv]

/-- All overlap points, including those away from the selected representative,
replay to the same literal ratio of the two side connector weights. -/
theorem replay_overlap (z : FundamentalGroupoid (↑(U ∩ V))) :
    replay U V F hleft hright ((overlapConjugacy U V hleft hright).hom.app z) =
      (rightWeight V F ((FundamentalGroupoid.map (interToRight U V)).obj z))⁻¹ *
        leftWeight U F ((FundamentalGroupoid.map (interToLeft U V)).obj z) := by
  rw [overlapConjugacy_app, map_mul, map_mul, map_inv,
    replay_right, replay_stable, replay_left, overlap_ambient_map]
  simp [stableValue, representativeRetraction, mul_assoc]

variable (hcover : U ∪ V = univ)

def ambientWeight (x : FundamentalGroupoid X) : K := by
  classical
  exact if hx : x.as ∈ U then
    leftWeight U F (FundamentalGroupoid.mk (⟨x.as, hx⟩ : U))
  else rightWeight V F (FundamentalGroupoid.mk
    (⟨x.as, (show x.as ∈ U ∪ V by rw [hcover]; trivial).resolve_left hx⟩ : V))

theorem ambientWeight_left (x : FundamentalGroupoid U) :
    ambientWeight U V F hcover ((FundamentalGroupoid.map (subsetToAmbient U)).obj x) =
      leftWeight U F x := by
  classical
  simpa only [ambientWeight, FundamentalGroupoid.map, subsetToAmbient,
    ContinuousMap.coe_mk, x.as.property, ↓reduceDIte]

theorem ambientWeight_right (x : FundamentalGroupoid V) :
    ambientWeight U V F hcover ((FundamentalGroupoid.map (subsetToAmbient V)).obj x) =
      rightWeight V F x * replay U V F hleft hright (weight U V hleft hright x) := by
  classical
  by_cases hx : x.as.val ∈ U
  · let z : FundamentalGroupoid (↑(U ∩ V)) :=
      FundamentalGroupoid.mk ⟨x.as.val, hx, x.as.property⟩
    have hw : weight U V hleft hright x =
        (overlapConjugacy U V hleft hright).hom.app z := by
      exact weight_at_overlap U V hleft hright z
    rw [hw, replay_overlap]
    simp only [ambientWeight, FundamentalGroupoid.map, subsetToAmbient,
      ContinuousMap.coe_mk, hx, ↓reduceDIte]
    change leftWeight U F (FundamentalGroupoid.mk ⟨x.as.val, hx⟩) =
      rightWeight V F x * ((rightWeight V F x)⁻¹ *
        leftWeight U F (FundamentalGroupoid.mk ⟨x.as.val, hx⟩))
    simp
  · have hw : weight U V hleft hright x = 1 := by simp [weight, hx]
    rw [hw, map_one, mul_one]
    simpa only [ambientWeight, FundamentalGroupoid.map, subsetToAmbient,
      ContinuousMap.coe_mk, hx, ↓reduceDIte]

end RauzyN4.GlobalHNNReplay
