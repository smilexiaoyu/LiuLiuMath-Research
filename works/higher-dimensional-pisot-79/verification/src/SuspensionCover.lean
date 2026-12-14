/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The actual 12-interval suspension is a free regular S3 cover of the
uncoloured suspension.  All seam points are included in the proof.
-/
import ColoredLanguage

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open LiuLiuMath.CRC
open LiuLiuMath.CRC.Suspension
open Set Topology

section HalfOpen

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
  {σ : A → List A} (r : Roof (Subshift σ))

def halfOpenRepresentative : MappingTorus r → Subshift σ × unitInterval :=
  Quot.lift
    (fun p : Strip r => if fraction p = 1 then ((symbolic σ).shift p.val.1, 0)
      else (p.val.1, fraction p))
    (by
      rintro _ _ ⟨x⟩
      simp only [fraction_point]
      simp [point])

theorem halfOpenRepresentative_arc (x : Subshift σ) (t : unitInterval)
    (ht : t.val < 1) :
    halfOpenRepresentative r (arc (symbolic σ).shift r x t) = (x, t) := by
  have hne : t ≠ 1 := by intro he; rw [he] at ht; exact lt_irrefl 1 ht
  change (if fraction (point r x t) = 1 then ((symbolic σ).shift x, 0)
    else (x, fraction (point r x t))) = (x,t)
  rw [fraction_point, ite_eq_right hne]

theorem arc_eq_iff (x y : Subshift σ) (t u : unitInterval)
    (ht : t.val < 1) (hu : u.val < 1) :
    arc (symbolic σ).shift r x t = arc (symbolic σ).shift r y u ↔ x = y ∧ t = u := by
  constructor
  · intro he
    have h := congrArg (halfOpenRepresentative r) he
    rw [halfOpenRepresentative_arc r x t ht, halfOpenRepresentative_arc r y u hu] at h
    exact Prod.mk.inj h
  · rintro ⟨rfl, rfl⟩
    rfl

end HalfOpen

def forget : C(X, Y) :=
  suspensionMap Prod.fst (fun a => lifted_forget a.1 a.2)
    cover.physicalRoof base.physicalRoof

def deck (h : G) : C(X, X) :=
  suspensionMap (deckLetter h) (cover_rule_deck h) cover.physicalRoof cover.physicalRoof

@[simp] theorem forget_arc (x : CoverSequence) (t : unitInterval) :
    forget (arc (symbolic cover.σ).shift cover.physicalRoof x t) =
      arc (symbolic base.σ).shift base.physicalRoof (forgetSequence x) t :=
  suspensionMap_arc ..

@[simp] theorem deck_arc (h : G) (x : CoverSequence) (t : unitInterval) :
    deck h (arc (symbolic cover.σ).shift cover.physicalRoof x t) =
      arc (symbolic cover.σ).shift cover.physicalRoof (deckSequence h x) t :=
  suspensionMap_arc ..

theorem deck_one (x : X) : deck 1 x = x := by
  obtain ⟨z,t,rfl⟩ := arc_surjective (symbolic cover.σ).shift cover.physicalRoof x
  rw [deck_arc, deckSequence_one]

theorem deck_mul (g h : G) (x : X) : deck (g * h) x = deck g (deck h x) := by
  obtain ⟨z,t,rfl⟩ := arc_surjective (symbolic cover.σ).shift cover.physicalRoof x
  rw [deck_arc, deck_arc, deck_arc, deckSequence_mul]

instance : MulAction G X where
  smul := fun g x => deck g x
  one_smul := deck_one
  mul_smul := deck_mul

theorem smul_eq_deck (g : G) (x : X) : g • x = deck g x := rfl

instance : ContinuousSMul G X where
  continuous_smul := by
    apply continuous_prod_of_discrete_left.mpr
    intro g
    exact (deck g).continuous

def deckHomeomorph (g : G) : X ≃ₜ X where
  toFun := deck g
  invFun := deck g⁻¹
  left_inv x := by rw [← deck_mul, inv_mul_cancel, deck_one]
  right_inv x := by rw [← deck_mul, mul_inv_cancel, deck_one]
  continuous_toFun := (deck g).continuous
  continuous_invFun := (deck g⁻¹).continuous

theorem forget_deck (g : G) (x : X) : forget (deck g x) = forget x := by
  obtain ⟨z,t,rfl⟩ := arc_surjective (symbolic cover.σ).shift cover.physicalRoof x
  rw [deck_arc, forget_arc, forget_arc, forgetSequence_deck]

theorem forget_surjective : Function.Surjective forget := by
  intro y
  obtain ⟨z,t,rfl⟩ := arc_surjective (symbolic base.σ).shift base.physicalRoof y
  obtain ⟨x,rfl⟩ := forgetSequence_surjective z
  exact ⟨arc (symbolic cover.σ).shift cover.physicalRoof x t, forget_arc x t⟩

theorem forget_isQuotientMap : IsQuotientMap forget :=
  forget.continuous.isClosedMap.isQuotientMap forget.continuous forget_surjective

theorem forget_fibres (x y : X) : forget x = forget y ↔ ∃ g : G, g • x = y := by
  constructor
  · intro he
    obtain ⟨u,t,rfl,ht⟩ := half_open (symbolic cover.σ).shift cover.physicalRoof x
    obtain ⟨v,s,rfl,hs⟩ := half_open (symbolic cover.σ).shift cover.physicalRoof y
    rw [forget_arc, forget_arc] at he
    obtain ⟨hev, rfl⟩ := (arc_eq_iff base.physicalRoof _ _ _ _ ht hs).mp he
    obtain ⟨g,hg⟩ := (sequence_fibres u v).mp hev
    refine ⟨g, ?_⟩
    change deck g _ = _
    rw [deck_arc, hg]
  · rintro ⟨g,rfl⟩
    exact (forget_deck g x).symm

theorem deck_free (g : G) (x : X) (h : g • x = x) : g = 1 := by
  obtain ⟨z,t,rfl,ht⟩ := half_open (symbolic cover.σ).shift cover.physicalRoof x
  change deck g _ = _ at h
  rw [deck_arc] at h
  have hz := ((arc_eq_iff cover.physicalRoof _ _ _ _ ht ht).mp h).1
  have hc := congrArg (fun y : CoverSequence => (y.val 0).2) hz
  change g * (z.val 0).2 = (z.val 0).2 at hc
  exact mul_right_cancel (by simpa using hc : g * (z.val 0).2 = 1 * (z.val 0).2)

#print axioms arc_eq_iff
#print axioms forget_fibres
#print axioms forget_surjective
#print axioms deck_free

end Pisot79.Native
