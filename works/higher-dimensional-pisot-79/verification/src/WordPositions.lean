/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Literal real positions in concatenated words.  These identities connect
the direct n-level word formula to repeated application of the one-step
geometric substitution.
-/
import LegalRectangles

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open LiuLiuMath.CRC

def WordPosition {A : Type*} (ℓ : A → ℝ) (w : List A) (a : A) (u : ℝ) : Prop :=
  ∃ l r : List A, w = l ++ a :: r ∧ u = total ℓ l

theorem wordPosition_nil {A : Type*} (ℓ : A → ℝ) (a : A) (u : ℝ) :
    ¬ WordPosition ℓ [] a u := by
  rintro ⟨l,r,he,hu⟩
  have h := congrArg List.length he
  simp at h

theorem wordPosition_cons {A : Type*} (ℓ : A → ℝ) (a b : A) (w : List A) (u : ℝ) :
    WordPosition ℓ (a::w) b u ↔ (b=a ∧ u=0) ∨ WordPosition ℓ w b (u-ℓ a) := by
  constructor
  · rintro ⟨l,r,he,hu⟩
    cases l with
    | nil =>
      obtain ⟨hab,_⟩ := List.cons.inj he
      exact Or.inl ⟨hab.symm,hu⟩
    | cons c l =>
      obtain ⟨hac,hw⟩ := List.cons.inj he
      subst c
      refine Or.inr ⟨l,r,hw,?_⟩
      rw [total] at hu
      linarith
  · rintro (⟨rfl,rfl⟩ | ⟨l,r,he,hu⟩)
    · exact ⟨[],w,rfl,rfl⟩
    · refine ⟨a::l,r,?_,?_⟩
      · rw [he]
        rfl
      · rw [total]
        linarith

theorem wordPosition_append {A : Type*} (ℓ : A → ℝ) (w v : List A) (a : A) (u : ℝ) :
    WordPosition ℓ (w++v) a u ↔
      WordPosition ℓ w a u ∨ WordPosition ℓ v a (u-total ℓ w) := by
  induction w generalizing u with
  | nil => simp [wordPosition_nil,total]
  | cons b w ih =>
    simp only [List.cons_append,wordPosition_cons,ih,total,sub_add_eq_sub_sub,or_assoc]

theorem wordPosition_flatMap {A : Type*} (ℓ : A → ℝ) (σ : A → List A) (scale : ℝ)
    (hℓ : ∀ a, total ℓ (σ a) = scale * ℓ a) (w : List A) (c : A) (z : ℝ) :
    WordPosition ℓ (w.flatMap σ) c z ↔
      ∃ a v u, WordPosition ℓ w a v ∧ WordPosition ℓ (σ a) c u ∧ z = scale*v+u := by
  induction w generalizing z with
  | nil => simp [wordPosition_nil]
  | cons b w ih =>
    rw [List.flatMap_cons,wordPosition_append,ih]
    constructor
    · rintro (hc | ⟨a,v,u,ha,hc,he⟩)
      · exact ⟨b,0,z,(wordPosition_cons ℓ b b w 0).mpr (Or.inl ⟨rfl,rfl⟩),hc,by ring⟩
      · refine ⟨a,v+ℓ b,u,?_,hc,?_⟩
        · apply (wordPosition_cons ℓ b a w _).mpr
          exact Or.inr (by simpa only [add_sub_cancel_right] using ha)
        · rw [hℓ] at he
          nlinarith
    · rintro ⟨a,v,u,ha,hc,he⟩
      rcases (wordPosition_cons ℓ b a w v).mp ha with ⟨rfl,rfl⟩ | ha
      · left
        have hz : z = u := by simpa using he
        rwa [hz]
      · right
        refine ⟨a,v-ℓ b,u,ha,hc,?_⟩
        rw [hℓ]
        nlinarith

theorem wordPosition_map {A B : Type*} (ℓ : A → ℝ) (m : B → ℝ) (f : A → B)
    (hf : ∀ a, m (f a) = ℓ a) (w : List A) (b : B) (u : ℝ) :
    WordPosition m (w.map f) b u ↔ ∃ a, f a = b ∧ WordPosition ℓ w a u := by
  induction w generalizing u with
  | nil => simp [wordPosition_nil]
  | cons c w ih =>
    rw [List.map_cons,wordPosition_cons,ih,hf]
    constructor
    · rintro (⟨hb,hu⟩ | ⟨a,ha,hw⟩)
      · exact ⟨c,hb.symm,(wordPosition_cons ℓ c c w u).mpr (Or.inl ⟨rfl,hu⟩)⟩
      · exact ⟨a,ha,(wordPosition_cons ℓ c a w u).mpr (Or.inr hw)⟩
    · rintro ⟨a,ha,hw⟩
      rcases (wordPosition_cons ℓ c a w u).mp hw with ⟨rfl,hu⟩ | hw
      · exact Or.inl ⟨ha.symm,hu⟩
      · exact Or.inr ⟨a,ha,hw⟩

theorem cover_block_one : blockWord coverRule 1 = coverRule := by
  funext a
  simp [blockWord]

theorem superInterval_step (n : ℕ) (a b : CoverLetter) (z : ℝ) :
    (b,z) ∈ superInterval (n+1) a ↔
      ∃ c v u, (c,v) ∈ superInterval n a ∧ (b,u) ∈ superInterval 1 c ∧ z=expansion*v+u := by
  change WordPosition cover.ℓ (blockWord coverRule (n+1) a) b z ↔
    ∃ c v u, WordPosition cover.ℓ (blockWord coverRule n a) c v ∧
      WordPosition cover.ℓ (blockWord coverRule 1 c) b u ∧ z=expansion*v+u
  rw [block_add]
  simp only [cover_block_one]
  exact wordPosition_flatMap cover.ℓ coverRule expansion cover.lengths _ _ _

theorem deckLetter_injective (g : G) : Function.Injective (deckLetter g) := by
  intro a b h
  have h₁ := congrArg (fun c : CoverLetter => c.1) h
  have h₂ := congrArg (fun c : CoverLetter => c.2) h
  change a.1 = b.1 at h₁
  change g * a.2 = g * b.2 at h₂
  exact Prod.ext h₁ (mul_left_cancel h₂)

theorem superInterval_deck (n : ℕ) (g : G) (a b : CoverLetter) (u : ℝ) :
    (deckLetter g b,u) ∈ superInterval n (deckLetter g a) ↔ (b,u) ∈ superInterval n a := by
  change WordPosition cover.ℓ (blockWord coverRule n (deckLetter g a)) (deckLetter g b) u ↔
    WordPosition cover.ℓ (blockWord coverRule n a) b u
  rw [← block_map (deckLetter g) (cover_rule_deck g) n a]
  rw [wordPosition_map cover.ℓ cover.ℓ (deckLetter g) (fun _ => rfl)]
  exact ⟨fun ⟨c,hc,hw⟩ => (deckLetter_injective g hc) ▸ hw,
    fun hw => ⟨b,rfl,hw⟩⟩

#print axioms superInterval_step
#print axioms superInterval_deck

end Pisot79.Native
