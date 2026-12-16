import RauzyN4.DisconnectedHNNDetector

/-! The actual simultaneous HNN detector has the expected universal map.

This construction uses each HNN extension and the indexed amalgamated product
already present in the detector.  It introduces no additional presentation
axiom, injectivity assumption, or replacement target group.
-/

noncomputable section
open Function

namespace RauzyN4.HNNDetectorUniversalLift

open DisconnectedHNNDetector

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

universe u v

variable {E : Type u} {G : Type u} [Group G]
    {H : E → Type u} [∀ e, Group (H e)]
    (f g : ∀ e, H e →* G)
    (hf : ∀ e, Injective (f e)) (hg : ∀ e, Injective (g e))
    {K : Type v} [Group K] (r : G →* K) (s : E → K)
    (hs : ∀ e h, s e * r (f e h) = r (g e h) * s e)

def oneFactorLift (e : E) : Factor f g hf hg (some e) →* K :=
  HNNExtension.lift r (s e) (by
    rintro ⟨a, ⟨h, rfl⟩⟩
    simpa only [imageEquiv_apply] using hs e h)

def factorLift : ∀ i, Factor f g hf hg i →* K
  | none => r
  | some e => oneFactorLift f g hf hg r s hs e

theorem factorLift_base (i : Option E) :
    (factorLift f g hf hg r s hs i).comp (baseMap f g hf hg i) = r := by
  cases i with
  | none => rfl
  | some e =>
      ext x
      dsimp only [factorLift, oneFactorLift, baseMap, MonoidHom.comp_apply]
      exact HNNExtension.lift_of (G := G) (A := (f e).range) (B := (g e).range)
        (φ := imageEquiv f g hf hg e) (H := K) r (s e) _ x

def lift : Detector f g hf hg →* K :=
  Monoid.PushoutI.lift (factorLift f g hf hg r s hs) r
    (factorLift_base f g hf hg r s hs)

@[simp] theorem lift_embedding (x : G) :
    lift f g hf hg r s hs (embedding f g hf hg x) = r x := by
  exact Monoid.PushoutI.lift_base _ _ _ _

@[simp] theorem lift_stableLetter (e : E) :
    lift f g hf hg r s hs (stableLetter f g hf hg e) = s e := by
  simp only [lift, stableLetter, Monoid.PushoutI.lift_of]
  dsimp only [factorLift, oneFactorLift]
  exact HNNExtension.lift_t (G := G) (A := (f e).range) (B := (g e).range)
    (φ := imageEquiv f g hf hg e) (H := K) r (s e) _

end RauzyN4.HNNDetectorUniversalLift
