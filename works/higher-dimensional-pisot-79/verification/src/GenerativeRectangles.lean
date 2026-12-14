/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Identify the common-level formula with actual repeated geometric
substitution by the fixed one-step 24-rectangle rule.
-/
import WordPositions

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open LiuLiuMath.CRC
open Set

/-- Inflate every literal anchor by λI, then insert its one-step rectangle patch. -/
def onceRectangle (P : RectanglePatch) : RectanglePatch :=
  {t | ∃ p ∈ P, ∃ c ∈ superRectangle 1 p.1,
    t = (c.1,expansion • p.2 + c.2)}

theorem superRectangle_step (n : ℕ) (a : RectangleLabel) :
    superRectangle (n+1) a = onceRectangle (superRectangle n a) := by
  ext t
  constructor
  · rintro ⟨g',h',hg',hh',hr'⟩
    obtain ⟨⟨i,g⟩,v,u,hg,hgu,he₁⟩ := (superInterval_step n (a.1,1) (t.1.1,g') t.2.1).mp hg'
    obtain ⟨⟨j,h⟩,w,s,hh,hhs,he₂⟩ :=
      (superInterval_step n (a.2.1,a.2.2) (t.1.2.1,h') t.2.2).mp hh'
    have hleft : ((t.1.1,g⁻¹*g'),u) ∈ superInterval 1 (i,1) := by
      apply (superInterval_deck 1 g (i,1) (t.1.1,g⁻¹*g') u).mp
      simpa [deckLetter,mul_assoc] using hgu
    have hright : ((t.1.2.1,g⁻¹*h'),s) ∈ superInterval 1 (j,relative g h) := by
      apply (superInterval_deck 1 g (j,relative g h) (t.1.2.1,g⁻¹*h') s).mp
      simpa [deckLetter,relative,mul_assoc] using hhs
    refine ⟨((i,j,relative g h),(v,w)),⟨g,h,hg,hh,rfl⟩,
      (t.1,(u,s)),⟨g⁻¹*g',g⁻¹*h',hleft,hright,?_⟩,?_⟩
    · rw [relative_diagonal]
      exact hr'
    · apply Prod.ext
      · rfl
      · change t.2 = (expansion * v + u, expansion * w + s)
        exact Prod.ext he₁ he₂
  · rintro ⟨⟨⟨i,j,r⟩,⟨v,w⟩⟩,⟨g,h,hg,hh,hr⟩,
      ⟨⟨i',j',r'⟩,⟨u,s⟩⟩,⟨P,Q,hP,hQ,hPQ⟩,rfl⟩
    have hgr : g*r = h := by
      change relative g h = r at hr
      rw [← hr]
      simp [relative]
    have hleft : ((i',g*P),u) ∈ superInterval 1 (i,g) := by
      have hz := (superInterval_deck 1 g (i,1) (i',P) u).mpr hP
      simpa [deckLetter] using hz
    have hright : ((j',g*Q),s) ∈ superInterval 1 (j,h) := by
      have hz := (superInterval_deck 1 g (j,r) (j',Q) s).mpr hQ
      simpa [deckLetter,hgr] using hz
    refine ⟨g*P,g*Q,?_,?_,?_⟩
    · apply (superInterval_step n (a.1,1) (i',g*P) _).mpr
      exact ⟨(i,g),v,u,hg,hleft,rfl⟩
    · apply (superInterval_step n (a.2.1,a.2.2) (j',g*Q) _).mpr
      exact ⟨(j,h),w,s,hh,hright,rfl⟩
    · rw [relative_diagonal]
      exact hPQ

theorem superInterval_zero (a : CoverLetter) : superInterval 0 a = {(a,0)} := by
  ext ⟨b,u⟩
  change WordPosition cover.ℓ [a] b u ↔ (b,u) ∈ ({(a,0)} : Set (CoverLetter × ℝ))
  rw [wordPosition_cons]
  simp [wordPosition_nil,Prod.ext_iff]

theorem superRectangle_zero (a : RectangleLabel) : superRectangle 0 a = {(a,0)} := by
  rcases a with ⟨i,j,r⟩
  ext ⟨⟨i',j',r'⟩,⟨u,v⟩⟩
  simp [superRectangle,superInterval_zero,relative,Prod.ext_iff] <;> aesop

/-- Literal recursive geometric iteration of the fixed one-step rule. -/
def rectangleIterate : ℕ → RectangleLabel → RectanglePatch
  | 0, a => {(a,0)}
  | n+1, a => onceRectangle (rectangleIterate n a)

theorem superRectangle_eq_iterate (n : ℕ) (a : RectangleLabel) :
    superRectangle n a = rectangleIterate n a := by
  induction n with
  | zero => exact superRectangle_zero a
  | succ n ih => rw [superRectangle_step,ih]; rfl

theorem rectangleOccurs_is_original_language (F : RectanglePatch) :
    rectangleOccurs F ↔ ∃ n : ℕ, ∃ a : RectangleLabel, ∃ s : Plane,
      ∀ d ∈ F, (d.1,d.2-s) ∈ rectangleIterate n a := by
  simp only [rectangleOccurs,superRectangle_eq_iterate]

#print axioms superRectangle_step
#print axioms rectangleOccurs_is_original_language

end Pisot79.Native
