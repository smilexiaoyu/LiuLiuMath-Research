/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The concrete coloured substitution inherits recognizability from the physical
base. Commutation with the colour cover and deck maps is derived from actual
tile readings, not from an assumed conjugacy.
-/
import NativeBaseRecognition
import PhysicalMaps

noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.Pisot79.CoverRecognition

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open Set Function

section MorphismUniqueness

variable {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B]
  {S : RealSubstitution A} {R : RealSubstitution B}
  {v : Flow ℝ S.hull} {u : Flow ℝ R.hull}

omit [Finite A] [Finite B] in
/-- The prescribed image words on every physical tile determine the image of
the entire tiling, including points on all supertile boundaries. -/
theorem morphism_unique (H : R.Atlas u) (K : S.Atlas v)
    (w : B → List A) {c : ℝ} (hc : 0 < c)
    (hlen : ∀ b, total S.ℓ (w b) = c * R.ℓ b)
    (f g : R.hull → S.hull)
    (hf : ∀ {x t b}, R.At u x t b → S.Reads (S.At v) (f x) (c*t) (w b))
    (hg : ∀ {x t b}, R.At u x t b → S.Reads (S.At v) (g x) (c*t) (w b)) :
    f = g := by
  funext x
  apply K.ext
  intro t a ha
  obtain ⟨s, b, hb, hsl, hsr⟩ := H.covers x (t / c)
  have hl : c*s ≤ t := (le_div_iff₀' hc).mp hsl
  have hr : t < c*s + total S.ℓ (w b) := by
    rw [hlen]
    have h := (div_lt_iff₀' hc).mp hsr
    nlinarith
  obtain ⟨l, r, d, hw, hp, hq⟩ :=
    S.vrec_locate (w b) (t - c*s) (by linarith) (by linarith)
  have hfa := hf hb l r d hw
  have hga := hg hb l r d hw
  obtain ⟨he, he'⟩ := K.unique ha hfa (t := t)
    ⟨le_rfl, lt_add_of_pos_right _ (S.pos _)⟩ ⟨by linarith, by linarith⟩
  rw [he, he']
  exact hga

omit [Finite A] [Finite B] in
/-- A letter map preserving actual lengths carries complete tile readings. -/
theorem reads_map (F : R.hull → S.hull) (f : B → A)
    (hlen : ∀ a, S.ℓ (f a) = R.ℓ a)
    (hat : ∀ {x t a}, R.At u x t a → S.At v (F x) t (f a))
    {x : R.hull} {t : ℝ} {w : List B} (h : R.Reads (R.At u) x t w) :
    S.Reads (S.At v) (F x) t (w.map f) := by
  induction w generalizing t with
  | nil => intro l r a he; simp at he
  | cons b w ih =>
    have hfront := hat (read_front h)
    have htail := ih (read_tail h)
    intro l r a he
    cases l with
    | nil =>
      have he' : f b = a := (List.cons.inj he).1
      simpa only [total, add_zero, he'] using hfront
    | cons d l =>
      obtain ⟨hd, hw⟩ := List.cons.inj he
      subst d
      have hh := htail l r a hw
      simpa only [total, hlen, add_assoc] using hh

end MorphismUniqueness

open _root_.Pisot79.Rule _root_.Pisot79.Rule.Letter _root_.Pisot79.Native

local instance : Nonempty Letter := ⟨A⟩
local instance : Nonempty CoverLetter := ⟨(A, 1)⟩

theorem atlas : cover.Atlas flowX :=
  Recognizability.physicalAtlas flowX_physical expansion_gt_one cover_primitive

def dilation : cover.Dilation flowX :=
  (Recognizability.exists_physical_dilation flowX_physical).some

theorem forget_dilation (x : X) :
    forget (dilation.f x) = BaseRecognition.dilation.f (forget x) := by
  have h := morphism_unique atlas BaseRecognition.atlas
    (fun a : CoverLetter => _root_.Pisot79.Rule.word a.1)
    (lt_trans zero_lt_one expansion_gt_one)
    (fun a => base_lengths a.1)
    (fun z => forget (dilation.f z))
    (fun z => BaseRecognition.dilation.f (forget z))
    (by
      intro z t a ha
      have h := reads_map (S := base) (R := cover) forget Prod.fst
        (fun _ => rfl) (fun h => OccX.forget h) (dilation.read ha)
      simpa only [cover, coverRule, lifted_forget] using h)
    (by
      intro z t a ha
      exact BaseRecognition.dilation.read (OccX.forget ha))
  exact congrFun h x

theorem dilation_deck (g : G) (x : X) :
    dilation.f (deck g x) = deck g (dilation.f x) := by
  have h := morphism_unique atlas atlas
    (fun a : CoverLetter => cover.σ (deckLetter g a))
    (lt_trans zero_lt_one expansion_gt_one)
    (fun a => cover.lengths (deckLetter g a))
    (fun z => dilation.f (deck g z))
    (fun z => deck g (dilation.f z))
    (by
      intro z t a ha
      exact dilation.read (OccX.deck ha g))
    (by
      intro z t a ha
      have h := reads_map (S := cover) (R := cover) (deck g) (deckLetter g)
        (fun _ => rfl) (fun h => OccX.deck h g) (dilation.read ha)
      simpa only [cover, cover_rule_deck] using h)
  exact congrFun h x

theorem dilation_injective : Injective dilation.f := by
  intro x y hxy
  have h := congrArg (fun z => forget z) hxy
  rw [forget_dilation, forget_dilation] at h
  have hbase := BaseRecognition.dilation_bijective.1 h
  obtain ⟨g, rfl⟩ := (forget_fibres x y).mp hbase
  change dilation.f x = dilation.f (deck g x) at hxy
  rw [dilation_deck] at hxy
  have hg := deck_free g (dilation.f x) hxy.symm
  subst g
  exact (deck_one x).symm

theorem dilation_bijective : Bijective dilation.f :=
  ⟨dilation_injective, Recognizability.dilation_surjective dilation atlas⟩

def inflation (n : ℕ) : X ≃ₜ X := by
  let e := Equiv.ofBijective (dilation.f^[n]) (dilation_bijective.iterate n)
  have h : Continuous e := dilation.cont.iterate n
  exact Continuous.homeoOfEquivCompactToT2 h

@[simp] theorem inflation_apply (n : ℕ) (x : X) :
    inflation n x = dilation.f^[n] x := rfl

theorem inflation_scale (n : ℕ) (t : ℝ) (x : X) :
    inflation n (flowX t x) = flowX (expansion ^ n * t) (inflation n x) :=
  dilation.iter_scale n t x

theorem inflation_read (n : ℕ) {x : X} {t : ℝ} {a : CoverLetter}
    (h : cover.At flowX x t a) :
    cover.Reads (cover.At flowX) (inflation n x)
      (expansion ^ n * t) (blockWord cover.σ n a) :=
  dilation.iter_read n h

#print axioms morphism_unique
#print axioms forget_dilation
#print axioms dilation_deck
#print axioms dilation_bijective
#print axioms inflation_read

end LiuLiuMath.Pisot79.CoverRecognition
