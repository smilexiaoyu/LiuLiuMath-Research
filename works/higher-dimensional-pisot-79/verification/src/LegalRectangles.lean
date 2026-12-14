/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The original marked rectangular language, with one common substitution
level in both physical directions.  The native space consists of all
covering, nonoverlapping labelled rectangle sets with this finite-patch
language; no product representation is part of its definition.
-/
import Rectangularization
import FinitePatches

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open Pisot79.Rule.Letter
open LiuLiuMath.CRC
open LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open Set Filter Topology

def superInterval (n : ℕ) (a : CoverLetter) : Set (CoverLetter × ℝ) :=
  {t | ∃ l r : List CoverLetter,
    blockWord coverRule n a = l ++ t.1 :: r ∧ t.2 = total cover.ℓ l}

def superRectangle (n : ℕ) (a : RectangleLabel) : RectanglePatch :=
  {t | ∃ g h : G,
    ((t.1.1,g),t.2.1) ∈ superInterval n (a.1,1) ∧
    ((t.1.2.1,h),t.2.2) ∈ superInterval n (a.2.1,a.2.2) ∧
    relative g h = t.1.2.2}

def rectangleOccurs (F : RectanglePatch) : Prop :=
  ∃ n : ℕ, ∃ a : RectangleLabel, ∃ t : Plane,
    ∀ d ∈ F, (d.1,d.2-t) ∈ superRectangle n a

structure LegalRectangle (T : RectanglePatch) : Prop where
  cover : CoversPlane T
  separate : DisjointInteriors T
  language : ∀ F : RectanglePatch, F.Finite → F ⊆ T → rectangleOccurs F

/-- The full native legal hull: actual marked rectangle sets in the plane. -/
abbrev Omega := {T : RectanglePatch // LegalRectangle T}

theorem superInterval_realized (n : ℕ) (a : CoverLetter) :
    ∃ x : X, ∀ t ∈ superInterval n a, OccX x t.2 t.1 := by
  have hr := symbolic_realizes
    (interior_of_primitive cover_primitive ((cover.lengthAction a).growing expansion_gt_one))
    (cover.lengthAction a).nonempty_block
  obtain ⟨z,hz⟩ := hr (blockWord coverRule n a) ⟨n,a,[],[],by
    change blockWord coverRule n a = [] ++ blockWord coverRule n a ++ []
    simp⟩
  refine ⟨cover.origin z,?_⟩
  rintro t ⟨l,r,he,ht⟩
  have hread := VTile.reads_of_symbolic flowX_physical (flowX.map_zero_apply _) hz
  have h := hread l r t.1 he
  simpa only [OccX,zero_add,ht] using h

theorem superRectangle_realized (n : ℕ) (a : RectangleLabel) :
    ∃ p : X × X, superRectangle n a ⊆ rectanglePatch p := by
  obtain ⟨x,hx⟩ := superInterval_realized n (a.1,1)
  obtain ⟨y,hy⟩ := superInterval_realized n (a.2.1,a.2.2)
  refine ⟨(x,y),?_⟩
  rintro t ⟨g,h,hg,hh,he⟩
  exact ⟨g,h,hx _ hg,hy _ hh,he⟩

theorem rectanglePatch_move (p : X × X) (s : Plane) (t : RectangleTile) :
    t ∈ rectanglePatch (flowX s.1 p.1,flowX s.2 p.2) ↔
      (t.1,t.2+s) ∈ rectanglePatch p := by
  simp only [rectanglePatch,mem_setOf_eq,OccX.flow_iff,Prod.fst_add,Prod.snd_add]

theorem rectangleOccurs_realized {F : RectanglePatch} (h : rectangleOccurs F) :
    ∃ p : X × X, F ⊆ rectanglePatch p := by
  obtain ⟨n,a,t,ht⟩ := h
  obtain ⟨p,hp⟩ := superRectangle_realized n a
  refine ⟨(flowX (-t.1) p.1,flowX (-t.2) p.2),?_⟩
  intro d hd
  apply (rectanglePatch_move p (-t) d).mpr
  simpa only [sub_eq_add_neg] using hp (ht d hd)

theorem rectanglePatch_language (p : X × X) (F : RectanglePatch)
    (hF : F.Finite) (hsub : F ⊆ rectanglePatch p) : rectangleOccurs F := by
  classical
  letI : Fintype F := hF.fintype
  choose g h hg hh he using (fun t : F => hsub t.property)
  let FX : Set (CoverLetter × ℝ) := Set.range fun t : F => ((t.val.1.1,g t),t.val.2.1)
  let FY : Set (CoverLetter × ℝ) := Set.range fun t : F => ((t.val.1.2.1,h t),t.val.2.2)
  have hX : ∀ t ∈ FX, OccX p.1 t.2 t.1 := by
    rintro _ ⟨t,rfl⟩
    exact hg t
  have hY : ∀ t ∈ FY, OccX p.2 t.2 t.1 := by
    rintro _ ⟨t,rfl⟩
    exact hh t
  obtain ⟨w,u,hw,hu⟩ := finite_interval_word p.1 FX (Set.finite_range _) hX
  obtain ⟨v,z,hv,hz⟩ := finite_interval_word p.2 FY (Set.finite_range _) hY
  obtain ⟨N,L,R,P,Q,hL,hP⟩ := legal_words_common_level w v hw hv
  refine ⟨N,(A,A,1),(u-total cover.ℓ L,z-total cover.ℓ P),?_⟩
  intro t ht
  let a : F := ⟨t,ht⟩
  obtain ⟨l,r,hl,hel⟩ := hu ((t.1.1,g a),t.2.1) (mem_range_self a)
  obtain ⟨q,s,hq,heq⟩ := hz ((t.1.2.1,h a),t.2.2) (mem_range_self a)
  change t.2.1 = u + total cover.ℓ l at hel
  change t.2.2 = z + total cover.ℓ q at heq
  refine ⟨g a,h a,?_,?_,he a⟩
  · refine ⟨L++l,r++R,?_,?_⟩
    · rw [hL,hl]
      simp only [List.append_assoc,List.cons_append]
    · change t.2.1 - (u-total cover.ℓ L) = total cover.ℓ (L++l)
      rw [VTile.length_append,hel]
      ring
  · refine ⟨P++q,s++Q,?_,?_⟩
    · rw [hP,hq]
      simp only [List.append_assoc,List.cons_append]
    · change t.2.2 - (z-total cover.ℓ P) = total cover.ℓ (P++q)
      rw [VTile.length_append,heq]
      ring

theorem rectanglePatch_legal (p : X × X) : LegalRectangle (rectanglePatch p) where
  cover := rectanglePatch_covers p
  separate := rectanglePatch_disjoint p
  language := rectanglePatch_language p

def nativeMap (p : X × X) : Omega := ⟨rectanglePatch p,rectanglePatch_legal p⟩

theorem rectangle_regular (i : RectangleLabel) :
    closure (rectangleInterior i) = rectangleSupport i := by
  rw [rectangleInterior,closure_prod_eq,closure_Ioo (length_pos i.1).ne,
    closure_Ioo (length_pos i.2.1).ne]
  rfl

theorem rectangle_open (i : RectangleLabel) : IsOpen (rectangleInterior i) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem rectangle_inside (i : RectangleLabel) : (rectangleInterior i).Nonempty := by
  refine ⟨(length i.1/2,length i.2.1/2),?_,?_⟩ <;> constructor <;>
    linarith [length_pos i.1,length_pos i.2.1]

theorem forced_rectangle {T : RectanglePatch} (h : DisjointInteriors T)
    {a b : RectangleTile} (ha : a ∈ T) (hb : b ∈ T) {x : Plane}
    (hx : x-a.2 ∈ rectangleInterior a.1) (hy : x-b.2 ∈ rectangleSupport b.1) : a = b := by
  let U := (fun y : Plane => y+b.2-a.2) ⁻¹' rectangleInterior a.1
  have ho : IsOpen U := (rectangle_open a.1).preimage
    ((continuous_id.add continuous_const).sub continuous_const)
  rw [← rectangle_regular b.1] at hy
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp hy U ho (by simpa [U] using hx)
  exact h a ha b hb (w+b.2) (by simpa [U] using hw) (by simpa using hw')

theorem covering_subset_eq {T U : RectanglePatch} (hT : CoversPlane T)
    (hU : DisjointInteriors U) (hsub : T ⊆ U) : T = U := by
  apply Subset.antisymm hsub
  intro a ha
  obtain ⟨x,hx⟩ := rectangle_inside a.1
  obtain ⟨b,hb,hb'⟩ := hT (a.2+x)
  have e : a = b := forced_rectangle hU ha (hsub hb)
    (x := a.2+x) (by simpa using hx) hb'
  exact e.symm ▸ hb

/-- Compactness realizes all constraints simultaneously, including eternal seams. -/
theorem nativeMap_surjective : Function.Surjective nativeMap := by
  classical
  intro T
  let C (t : T.val) : Set (X × X) := {p | t.val ∈ rectanglePatch p}
  have hc : ∀ t, IsClosed (C t) := fun t => isClosed_rectangleOccurrence t.val
  have hfin : ∀ s : Finset T.val, (⋂ t ∈ s, C t).Nonempty := by
    intro s
    let F : RectanglePatch := Subtype.val '' (s : Set T.val)
    have hF : F.Finite := s.finite_toSet.image _
    have hsub : F ⊆ T.val := by rintro _ ⟨t,ht,rfl⟩; exact t.property
    obtain ⟨p,hp⟩ := rectangleOccurs_realized (T.property.language F hF hsub)
    refine ⟨p,mem_iInter₂.mpr ?_⟩
    intro t ht
    exact hp ⟨t,ht,rfl⟩
  obtain ⟨p,hp⟩ := CompactSpace.iInter_nonempty hc hfin
  refine ⟨p,Subtype.ext ?_⟩
  apply Eq.symm
  apply covering_subset_eq T.property.cover (rectanglePatch_disjoint p)
  intro t ht
  exact mem_iInter.mp hp ⟨t,ht⟩

theorem nativeMap_fibres (p q : X × X) :
    nativeMap p = nativeMap q ↔ ∃ g : G, (deck g p.1,deck g p.2) = q := by
  rw [Subtype.ext_iff]
  exact rectanglePatch_fibres p q

#print axioms rectanglePatch_legal
#print axioms nativeMap_surjective
#print axioms nativeMap_fibres

end Pisot79.Native
