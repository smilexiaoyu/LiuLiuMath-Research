import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.PushoutI

/-! Simultaneous conjugacy of an arbitrary family of injective subgroup maps.

For every edge separately form an HNN extension of the same base group.
Their amalgamated product over that base embeds the base and supplies all
stable letters at once.  No finiteness, forest, or connectedness assumption
is needed.  This is the algebraic detector for disconnected overlaps.
-/

noncomputable section
open Function

namespace RauzyN4.DisconnectedHNNDetector

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

universe u

variable {E : Type u} {G : Type u} [Group G]
    {H : E → Type u} [∀ e, Group (H e)]
    (f g : ∀ e, H e →* G)
    (hf : ∀ e, Injective (f e)) (hg : ∀ e, Injective (g e))

def imageEquiv (e : E) : (f e).range ≃* (g e).range :=
  (MonoidHom.ofInjective (hf e)).symm.trans (MonoidHom.ofInjective (hg e))

theorem imageEquiv_apply (e : E) (h : H e) :
    (imageEquiv f g hf hg e ⟨f e h, ⟨h, rfl⟩⟩ : G) = g e h := by
  change g e ((MonoidHom.ofInjective (hf e)).symm ⟨f e h, ⟨h, rfl⟩⟩) = g e h
  exact congrArg (g e) ((MonoidHom.ofInjective (hf e)).symm_apply_apply h)

def Factor : Option E → Type u
  | none => G
  | some e => HNNExtension G (f e).range (g e).range (imageEquiv f g hf hg e)

instance factorGroup (i : Option E) : Group (Factor f g hf hg i) := by
  cases i with
  | none => exact inferInstanceAs (Group G)
  | some e => exact inferInstanceAs
      (Group (HNNExtension G (f e).range (g e).range (imageEquiv f g hf hg e)))

def baseMap : ∀ i, G →* Factor f g hf hg i
  | none => MonoidHom.id G
  | some _ => HNNExtension.of

theorem baseMap_injective (i : Option E) : Injective (baseMap f g hf hg i) := by
  cases i with
  | none => exact Function.injective_id
  | some e =>
      exact HNNExtension.of_injective (G := G) (A := (f e).range) (B := (g e).range)
        (φ := imageEquiv f g hf hg e)

abbrev Detector := Monoid.PushoutI (baseMap f g hf hg)

def embedding : G →* Detector f g hf hg := Monoid.PushoutI.base (baseMap f g hf hg)

theorem embedding_injective : Injective (embedding f g hf hg) :=
  Monoid.PushoutI.base_injective (baseMap_injective f g hf hg)

def stableLetter (e : E) : Detector f g hf hg :=
  Monoid.PushoutI.of (φ := baseMap f g hf hg) (some e) HNNExtension.t

theorem stableLetter_relation (e : E) (h : H e) :
    stableLetter f g hf hg e * embedding f g hf hg (f e h) =
      embedding f g hf hg (g e h) * stableLetter f g hf hg e := by
  let q : Factor f g hf hg (some e) →* Detector f g hf hg :=
    Monoid.PushoutI.of (φ := baseMap f g hf hg) (some e)
  have hleft : embedding f g hf hg (f e h) = q (HNNExtension.of (f e h)) :=
    (Monoid.PushoutI.of_apply_eq_base (baseMap f g hf hg) (some e) (f e h)).symm
  have hright : embedding f g hf hg (g e h) = q (HNNExtension.of (g e h)) :=
    (Monoid.PushoutI.of_apply_eq_base (baseMap f g hf hg) (some e) (g e h)).symm
  rw [hleft, hright]
  change q HNNExtension.t * q (HNNExtension.of (f e h)) =
    q (HNNExtension.of (g e h)) * q HNNExtension.t
  rw [← map_mul, ← map_mul]
  apply congrArg q
  have hr := HNNExtension.t_mul_of
    (φ := imageEquiv f g hf hg e) (⟨f e h, ⟨h, rfl⟩⟩ : (f e).range)
  simpa only [imageEquiv_apply] using hr

theorem stableLetter_conjugacy (e : E) (h : H e) :
    (stableLetter f g hf hg e)⁻¹ * embedding f g hf hg (g e h) *
        stableLetter f g hf hg e = embedding f g hf hg (f e h) := by
  rw [mul_assoc, ← stableLetter_relation]
  simp

end RauzyN4.DisconnectedHNNDetector
