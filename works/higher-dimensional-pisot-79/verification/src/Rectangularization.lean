/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Marked rectangles with their actual Euclidean anchors.  Equality of these
sets is exactly equality modulo the diagonal S3 action, with no assumption
that an arbitrary two-dimensional hull is a product.
-/
import PhysicalMaps

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open LiuLiuMath.CRC
open LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open Set Topology

abbrev Plane := ℝ × ℝ
abbrev RectangleTile := RectangleLabel × Plane
abbrev RectanglePatch := Set RectangleTile

def rectanglePatch (p : X × X) : RectanglePatch :=
  {t | ∃ g h : G,
    OccX p.1 t.2.1 (t.1.1,g) ∧
    OccX p.2 t.2.2 (t.1.2.1,h) ∧ relative g h = t.1.2.2}

def rectangleSupport (i : RectangleLabel) : Set Plane :=
  Icc 0 (length i.1) ×ˢ Icc 0 (length i.2.1)

def rectangleInterior (i : RectangleLabel) : Set Plane :=
  Ioo 0 (length i.1) ×ˢ Ioo 0 (length i.2.1)

def CoversPlane (T : RectanglePatch) : Prop :=
  ∀ z : Plane, ∃ t ∈ T, z - t.2 ∈ rectangleSupport t.1

def DisjointInteriors (T : RectanglePatch) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ z : Plane,
    z - a.2 ∈ rectangleInterior a.1 →
    z - b.2 ∈ rectangleInterior b.1 → a = b

theorem interval_cover (x : X) (t : ℝ) :
    ∃ u a, OccX x u a ∧ u ≤ t ∧ t < u + length a.1 := by
  obtain ⟨u,a,ha,hu,hu'⟩ := VTile.center flowX_physical (flowX t x)
  change 0 < u + length a.1 at hu'
  refine ⟨u+t,a,(OccX.flow_iff x t u a).mp ha,?_,?_⟩ <;> linarith

theorem rectanglePatch_covers (p : X × X) : CoversPlane (rectanglePatch p) := by
  intro z
  obtain ⟨u,⟨i,g⟩,hi,hu,hu'⟩ := interval_cover p.1 z.1
  obtain ⟨v,⟨j,h⟩,hj,hv,hv'⟩ := interval_cover p.2 z.2
  change z.1 < u + length i at hu'
  change z.2 < v + length j at hv'
  refine ⟨((i,j,relative g h),(u,v)),⟨g,h,hi,hj,rfl⟩,?_,?_⟩
  · change 0 ≤ z.1-u ∧ z.1-u ≤ length i
    constructor <;> linarith
  · change 0 ≤ z.2-v ∧ z.2-v ≤ length j
    constructor <;> linarith

theorem rectanglePatch_disjoint (p : X × X) : DisjointInteriors (rectanglePatch p) := by
  rintro ⟨⟨i,j,r⟩,u⟩ ⟨g,h,hx,hy,he⟩ ⟨⟨i',j',r'⟩,v⟩
    ⟨g',h',hx',hy',he'⟩ z hz hz'
  have h₁ := OccX.unique hx hx'
    (t := z.1) ⟨by have := hz.1.1; dsimp at this; linarith,
      by have := hz.1.2; dsimp at this; linarith⟩
    ⟨by have := hz'.1.1; dsimp at this; linarith,
      by have := hz'.1.2; dsimp at this; linarith⟩
  have h₂ := OccX.unique hy hy'
    (t := z.2) ⟨by have := hz.2.1; dsimp at this; linarith,
      by have := hz.2.2; dsimp at this; linarith⟩
    ⟨by have := hz'.2.1; dsimp at this; linarith,
      by have := hz'.2.2; dsimp at this; linarith⟩
  obtain ⟨hi,hg⟩ := Prod.mk.inj h₁.2
  obtain ⟨hj,hh⟩ := Prod.mk.inj h₂.2
  have hr : r = r' := he.symm.trans (by simpa [hg,hh] using he')
  exact Prod.ext (Prod.ext hi (Prod.ext hj hr)) (Prod.ext h₁.1 h₂.1)

theorem rectanglePatch_deck (g : G) (p : X × X) :
    rectanglePatch (deck g p.1,deck g p.2) = rectanglePatch p := by
  ext t
  constructor
  · rintro ⟨h,k,hh,hk,he⟩
    refine ⟨g⁻¹*h,g⁻¹*k,(OccX.deck_iff _ _ _ _).mp hh,
      (OccX.deck_iff _ _ _ _).mp hk,?_⟩
    rw [relative_diagonal]
    exact he
  · rintro ⟨h,k,hh,hk,he⟩
    refine ⟨g*h,g*k,hh.deck g,hk.deck g,?_⟩
    rw [relative_diagonal]
    exact he

private theorem eq_deck_of_occurrences (x y : X) (g : G)
    (h : ∀ u a, OccX x u a → OccX y u (deckLetter g a)) : deck g x = y := by
  apply VTile.ext flowX_physical
  intro u a ha
  have hb := h u (deckLetter g⁻¹ a) ((OccX.deck_iff x g u a).mp ha)
  change OccX y u a
  simpa [deckLetter, mul_assoc] using hb

theorem rectanglePatch_fibres (p q : X × X) :
    rectanglePatch p = rectanglePatch q ↔
      ∃ g : G, (deck g p.1,deck g p.2) = q := by
  constructor
  · intro he
    obtain ⟨u,⟨i,g⟩,hi,_⟩ := VTile.center flowX_physical p.1
    obtain ⟨v,⟨j,h⟩,hj,_⟩ := VTile.center flowX_physical p.2
    have ht : ((i,j,relative g h),(u,v)) ∈ rectanglePatch p := ⟨g,h,hi,hj,rfl⟩
    rw [he] at ht
    obtain ⟨g',h',hi',hj',hr⟩ := ht
    obtain ⟨k,hkg,hkh⟩ :=
      (relative_classifies_diagonal_orbits g h g' h').mp hr.symm
    refine ⟨k, Prod.ext ?_ ?_⟩
    · apply eq_deck_of_occurrences
      rintro w ⟨l,c⟩ hc
      have ht' : ((l,j,relative c h),(w,v)) ∈ rectanglePatch p := ⟨c,h,hc,hj,rfl⟩
      rw [he] at ht'
      obtain ⟨c',h'',hc',hh'',hec⟩ := ht'
      have eh : h'' = h' := congrArg Prod.snd (OccX.same_anchor hh'' hj')
      rw [eh,← hkh] at hec
      obtain ⟨s,hs,hs'⟩ :=
        (relative_classifies_diagonal_orbits c h c' (k*h)).mp hec.symm
      have esk : s = k := mul_right_cancel hs'
      rw [esk] at hs
      simpa only [deckLetter,hs] using hc'
    · apply eq_deck_of_occurrences
      rintro w ⟨l,c⟩ hc
      have ht' : ((i,l,relative g c),(u,w)) ∈ rectanglePatch p := ⟨g,c,hi,hc,rfl⟩
      rw [he] at ht'
      obtain ⟨g'',c',hg'',hc',hec⟩ := ht'
      have eg : g'' = g' := congrArg Prod.snd (OccX.same_anchor hg'' hi')
      rw [eg,← hkg] at hec
      obtain ⟨s,hs,hs'⟩ :=
        (relative_classifies_diagonal_orbits g c (k*g) c').mp hec.symm
      have esk : s = k := mul_right_cancel hs
      rw [esk] at hs'
      simpa only [deckLetter,hs'] using hc'
  · rintro ⟨g,he⟩
    rw [← he, rectanglePatch_deck]

theorem continuous_origin : Continuous cover.origin :=
  (continuous_arc (symbolic cover.σ).shift cover.physicalRoof).comp
    (continuous_id.prodMk continuous_const)

theorem isClosed_OccX (u : ℝ) (a : CoverLetter) : IsClosed {x : X | OccX x u a} := by
  have hc : IsClosed {z : CoverSequence | z.val 0 = a} :=
    isClosed_singleton.preimage (coord 0)
  have hi := (hc.isCompact.image continuous_origin).isClosed
  have he : {x : X | OccX x u a} =
      (fun x => flowX u x) ⁻¹' (cover.origin '' {z : CoverSequence | z.val 0 = a}) := by
    ext x
    exact ⟨fun ⟨z,hz,ha⟩ => ⟨z,ha,hz.symm⟩,
      fun ⟨z,ha,hz⟩ => ⟨z,hz.symm,ha⟩⟩
  rw [he]
  exact hi.preimage (flowX.continuous_toFun u)

theorem isClosed_rectangleOccurrence (t : RectangleTile) :
    IsClosed {p : X × X | t ∈ rectanglePatch p} := by
  have he : {p : X × X | t ∈ rectanglePatch p} =
      ⋃ g : G, ⋃ h : G,
        {p : X × X | OccX p.1 t.2.1 (t.1.1,g) ∧
          OccX p.2 t.2.2 (t.1.2.1,h) ∧ relative g h = t.1.2.2} := by
    ext p
    simp only [mem_iUnion, mem_setOf_eq, rectanglePatch]
  rw [he]
  apply isClosed_iUnion_of_finite
  intro g
  apply isClosed_iUnion_of_finite
  intro h
  by_cases hh : relative g h = t.1.2.2
  · have hc := ((isClosed_OccX t.2.1 (t.1.1,g)).preimage (continuous_fst : Continuous (Prod.fst : X × X → X))).inter
      ((isClosed_OccX t.2.2 (t.1.2.1,h)).preimage continuous_snd)
    convert hc using 1
    ext p
    simp only [mem_setOf_eq,hh,and_true,mem_inter_iff,mem_preimage]
  · simp [hh]

#print axioms rectanglePatch_covers
#print axioms rectanglePatch_disjoint
#print axioms rectanglePatch_fibres
#print axioms isClosed_rectangleOccurrence

end Pisot79.Native
