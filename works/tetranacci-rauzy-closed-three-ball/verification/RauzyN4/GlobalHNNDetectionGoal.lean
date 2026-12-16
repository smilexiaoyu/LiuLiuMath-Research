import RauzyN4.DisconnectedOpenCoverGluing

/-! Independently frozen global relation-detection target.

The group is the already constructed simultaneous HNN detector: its base is
the free product of the actual vertex groups on the two cover sides, and its
stable letters are indexed by the actual overlap path components.  The target
requires faithfulness on the ENTIRE ambient fundamental groupoid, not only on
either side.  No faithful ambient detector or reverse map is an input.
-/

noncomputable section
open CategoryTheory Set Function
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.GlobalHNNDetectionGoal

set_option autoImplicit false
set_option Elab.async false

universe u

variable {X : Type u} [TopologicalSpace X] (U V : Set X)
    (hleft : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToLeft U V) z))
    (hright : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToRight U V) z))
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)

def detectorFunctor : FundamentalGroupoid X ⥤
    SingleObj (DisconnectedOpenCoverGluing.DetectionGroup U V hleft hright) :=
  (DisconnectedOpenCoverGluing.actualLocalDetector U V hleft hright).extension
    hU hV hcover

def detectorHom (b : X) : FundamentalGroup X b →*
    DisconnectedOpenCoverGluing.DetectionGroup U V hleft hright :=
  (detectorFunctor U V hleft hright hU hV hcover).mapEnd (FundamentalGroupoid.mk b)

def FrozenGlobalHNNDetectionGoal : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] (P Q : Set Y)
    (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = univ)
    (hL : ∀ z : ↑(P ∩ Q), Injective (FundamentalGroup.map (interToLeft P Q) z))
    (hR : ∀ z : ↑(P ∩ Q), Injective (FundamentalGroup.map (interToRight P Q) z)),
    (detectorFunctor P Q hL hR hP hQ hPQ).Faithful

end RauzyN4.GlobalHNNDetectionGoal
