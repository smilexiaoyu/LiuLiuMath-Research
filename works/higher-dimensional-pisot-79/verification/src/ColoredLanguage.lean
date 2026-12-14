/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The full coloured language is a genuine group extension.  In particular,
the endpoint colours are recovered from adjacent legal tiles, including
sequences which meet supertile boundaries at every order.
-/
import SubshiftMaps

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

def paint : List Letter → G → List CoverLetter
  | [], _ => []
  | i :: w, g => (i, g) :: paint w (g * colour i)

@[simp] theorem paint_length (w : List Letter) (g : G) :
    (paint w g).length = w.length := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih => simp only [paint, List.length_cons, ih]

@[simp] theorem paint_forget (w : List Letter) (g : G) :
    (paint w g).map Prod.fst = w := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih => simp only [paint, List.map_cons, ih]

theorem eval_cons (a : Letter) (w : List Letter) :
    evalWord (a :: w) = colour a * evalWord w := by
  simp [evalWord]

theorem paint_getElem (w : List Letter) (g : G) (n : ℕ) (hn : n < w.length) :
    (paint w g)[n]'(by simpa using hn) = (w[n], g * evalWord (w.take n)) := by
  induction w generalizing g n with
  | nil => simp at hn
  | cons a w ih =>
    cases n with
    | zero => simp [paint, evalWord]
    | succ n =>
      have hn' : n < w.length := by simpa using hn
      simpa [paint, eval_cons, mul_assoc] using ih (g * colour a) n hn'

theorem paint_word (i : Letter) (g : G) :
    paint (Rule.word i) g = liftedWord i g := by
  apply List.ext_getElem
  · simp [liftedWord]
  · intro n hn hm
    rw [paint_getElem _ _ n (by simpa using hn)]
    simp [liftedWord, wordPrefix]

theorem paint_append (u v : List Letter) (g : G) :
    paint (u ++ v) g = paint u g ++ paint v (g * evalWord u) := by
  induction u generalizing g with
  | nil => simp [paint, evalWord]
  | cons a u ih =>
    simp only [List.cons_append, paint, ih, eval_cons]
    rw [mul_assoc]

theorem eval_flatMap (f : Letter → List Letter)
    (hf : ∀ a, evalWord (f a) = colour a) (w : List Letter) :
    evalWord (w.flatMap f) = evalWord w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.flatMap_cons, eval_append, hf, ih, eval_cons]

theorem eval_block (n : ℕ) (i : Letter) :
    evalWord (blockWord Rule.word n i) = colour i := by
  induction n generalizing i with
  | zero => simp [blockWord, evalWord]
  | succ n ih =>
    rw [blockWord, eval_flatMap _ ih]
    exact eval_word i

theorem paint_flatMap (f : Letter → List Letter)
    (hf : ∀ a, evalWord (f a) = colour a) (w : List Letter) (g : G) :
    (paint w g).flatMap (fun a => paint (f a.1) a.2) =
      paint (w.flatMap f) g := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    simp only [paint, List.flatMap_cons, ih, paint_append, hf]

theorem cover_block (n : ℕ) (i : Letter) (g : G) :
    blockWord coverRule n (i, g) = paint (blockWord Rule.word n i) g := by
  induction n generalizing i g with
  | zero => rfl
  | succ n ih =>
    change (liftedWord i g).flatMap (blockWord coverRule n) = _
    rw [← paint_word]
    have he : blockWord coverRule n = fun a => paint (blockWord Rule.word n a.1) a.2 := by
      funext a
      exact ih a.1 a.2
    rw [he, paint_flatMap _ (eval_block n)]
    rfl

def AdjacentColour (x y : CoverLetter) : Prop := y.2 = x.2 * colour x.1

theorem paint_chain (w : List Letter) (g : G) :
    (paint w g).IsChain AdjacentColour := by
  induction w generalizing g with
  | nil => simp [paint]
  | cons a w ih =>
    cases w with
    | nil => simp [paint]
    | cons b w =>
      rw [paint, paint, List.isChain_cons_cons]
      exact ⟨rfl, ih _⟩

theorem legal_chain {w : List CoverLetter} (hw : Legal coverRule w) :
    w.IsChain AdjacentColour := by
  obtain ⟨n,a,l,r,he⟩ := hw
  have hc : (blockWord coverRule n a).IsChain AdjacentColour := by
    rw [cover_block]
    exact paint_chain _ _
  rw [he] at hc
  exact hc.left_of_append.right_of_append

theorem sequence_colour_step (x : CoverSequence) (n : ℤ) :
    (x.val (n + 1)).2 = (x.val n).2 * colour (x.val n).1 := by
  have hs : Spells x.val n [x.val n, x.val (n + 1)] := by
    intro i hi
    have h : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
    rcases h with rfl | rfl <;> simp
  exact (List.isChain_pair (R := AdjacentColour)).mp (legal_chain (x.property _ _ hs))

def forgetSequence : CoverSequence → BaseSequence :=
  sequenceMap Prod.fst (fun a => lifted_forget a.1 a.2)

def deckSequence (h : G) : CoverSequence → CoverSequence :=
  sequenceMap (deckLetter h) (cover_rule_deck h)

@[simp] theorem forgetSequence_val (x : CoverSequence) (n : ℤ) :
    (forgetSequence x).val n = (x.val n).1 := rfl

@[simp] theorem deckSequence_val (h : G) (x : CoverSequence) (n : ℤ) :
    (deckSequence h x).val n = ((x.val n).1, h * (x.val n).2) := rfl

theorem continuous_forgetSequence : Continuous forgetSequence :=
  continuous_sequenceMap _ _

theorem continuous_deckSequence (h : G) : Continuous (deckSequence h) :=
  continuous_sequenceMap _ _

@[simp] theorem deckSequence_one (x : CoverSequence) : deckSequence 1 x = x := by
  apply Subtype.ext
  funext n
  simp

theorem deckSequence_mul (h k : G) (x : CoverSequence) :
    deckSequence (h * k) x = deckSequence h (deckSequence k x) := by
  apply Subtype.ext
  funext n
  simp [mul_assoc]

theorem forgetSequence_deck (h : G) (x : CoverSequence) :
    forgetSequence (deckSequence h x) = forgetSequence x := rfl

theorem forgetSequence_translate (x : CoverSequence) (n : ℤ) :
    forgetSequence (translate x n) = translate (forgetSequence x) n := rfl

theorem same_base_colour_unique (x y : CoverSequence)
    (hx : forgetSequence x = forgetSequence y) (h : G)
    (h0 : (y.val 0).2 = h * (x.val 0).2) : y = deckSequence h x := by
  have letters (n : ℤ) : (x.val n).1 = (y.val n).1 :=
    congrArg (fun z : BaseSequence => z.val n) hx
  have colors (n : ℤ) : (y.val n).2 = h * (x.val n).2 := by
    induction n using Int.induction_on with
    | zero => exact h0
    | succ n ih =>
      rw [sequence_colour_step, sequence_colour_step, ih, letters, mul_assoc]
    | pred n ih =>
      have ex := sequence_colour_step x (-(n : ℤ) - 1)
      have ey := sequence_colour_step y (-(n : ℤ) - 1)
      rw [sub_add_cancel] at ex ey
      apply mul_right_cancel (b := colour (y.val (-(n : ℤ) - 1)).1)
      rw [← ey, mul_assoc, ← letters, ← ex, ih]
  apply Subtype.ext
  funext n
  exact Prod.ext (letters n).symm (colors n)

theorem sequence_fibres (x y : CoverSequence) :
    forgetSequence x = forgetSequence y ↔ ∃ h : G, deckSequence h x = y := by
  constructor
  · intro he
    refine ⟨(y.val 0).2 * ((x.val 0).2)⁻¹, ?_⟩
    exact (same_base_colour_unique x y he _ (by group)).symm
  · rintro ⟨h, rfl⟩
    exact (forgetSequence_deck h x).symm

theorem forgetSequence_surjective : Function.Surjective forgetSequence := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨z,t,ht⟩ := arc_surjective (symbolic cover.σ).shift cover.physicalRoof x
  intro y
  obtain ⟨n, hn⟩ := VTile.translates_tendsto (S := base) base_primitive (forgetSequence z) y
  have hc := (isCompact_range continuous_forgetSequence).isClosed
  apply hc.mem_of_tendsto hn
  exact Filter.Eventually.of_forall fun k =>
    ⟨translate z (n k), forgetSequence_translate z (n k)⟩

#print axioms cover_block
#print axioms sequence_colour_step
#print axioms sequence_fibres
#print axioms forgetSequence_surjective

end Pisot79.Native
