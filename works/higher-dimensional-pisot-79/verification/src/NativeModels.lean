/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The original legal one-dimensional spaces of the 12-letter S3 example.
The underlying sequences use all words occurring in actual substituted
letters, and the suspension roof is the original Euclidean tile length.
No homeomorphism to a tiling hull is assumed in these definitions.
-/
import S3Rule
import LiuLiuMath.CRC.VFlow
import LiuLiuMath.CRC.VTile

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

instance : TopologicalSpace Letter := ⊥
instance : DiscreteTopology Letter := ⟨rfl⟩
instance : TopologicalSpace G := ⊥
instance : DiscreteTopology G := ⟨rfl⟩

abbrev CoverLetter := Letter × G

def coverRule (x : CoverLetter) : List CoverLetter := liftedWord x.1 x.2

def length : Letter → ℝ
  | A => phi
  | B => 1

theorem phi_pos : 0 < phi := by
  dsimp [phi]
  linarith [Real.sqrt_nonneg (5 : ℝ)]

theorem length_pos (i : Letter) : 0 < length i := by
  cases i
  · exact phi_pos
  · exact zero_lt_one

theorem base_lengths (i : Letter) :
    total length (Rule.word i) = expansion * length i := by
  have hs := phi_square
  have he : expansion = 8 * phi + 5 := by
    dsimp [expansion, phi]
    ring
  cases i <;> simp only [word_A_exact, word_B_exact, total, length] <;>
    rw [he] <;> nlinarith

theorem lifted_forget (i : Letter) (g : G) :
    (liftedWord i g).map Prod.fst = Rule.word i := by
  apply List.ext_getElem
  · simp [liftedWord]
  · intro n hn hm
    simp [liftedWord]

theorem total_map {A B : Type*} (f : A → B) (l : B → ℝ) (w : List A) :
    total (l ∘ f) w = total l (w.map f) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, total, Function.comp_apply, ih]

def base : RealSubstitution Letter where
  ℓ := length
  pos := length_pos
  σ := Rule.word
  ρ := expansion
  positive := lt_trans zero_lt_one expansion_gt_one
  lengths := base_lengths

def cover : RealSubstitution CoverLetter where
  ℓ := fun a => length a.1
  pos := fun a => length_pos a.1
  σ := coverRule
  ρ := expansion
  positive := lt_trans zero_lt_one expansion_gt_one
  lengths := by
    intro a
    change total (length ∘ Prod.fst) (liftedWord a.1 a.2) =
      expansion * length a.1
    rw [total_map, lifted_forget]
    exact base_lengths a.1

abbrev BaseSequence := Subshift base.σ
abbrev CoverSequence := Subshift cover.σ

/-- Full legal uncoloured interval hull with its genuine lengths. -/
abbrev Y := base.hull

/-- Full legal 12-letter interval hull with its genuine lengths. -/
abbrev X := cover.hull

def flowY : Flow ℝ Y := VFlow.flow base
def flowX : Flow ℝ X := VFlow.flow cover

theorem flowY_physical : base.Physical flowY := VFlow.physical_flow base
theorem flowX_physical : cover.Physical flowX := VFlow.physical_flow cover

instance : CompactSpace Y := inferInstanceAs (CompactSpace base.hull)
instance : T2Space Y := inferInstanceAs (T2Space base.hull)
instance : CompactSpace X := inferInstanceAs (CompactSpace cover.hull)
instance : T2Space X := inferInstanceAs (T2Space cover.hull)

/-- Adapted from the read-only CRC `AtlasDilation.hull_countable` proof. -/
theorem interval_hull_secondCountable {A : Type} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (S : RealSubstitution A) :
    SecondCountableTopology S.hull := by
  let : SecondCountableTopology (Subshift S.σ) :=
    Topology.IsInducing.secondCountableTopology
      (f := fun x : Subshift S.σ => x.val) ⟨rfl⟩
  let := TopologicalSpace.metrizableSpaceMetric (Subshift S.σ)
  apply factor_countable (continuous_arc (symbolic S.σ).shift S.physicalRoof)
  intro p
  obtain ⟨x,t,h⟩ := arc_surjective (symbolic S.σ).shift S.physicalRoof p
  exact ⟨(x,t),h⟩

instance : SecondCountableTopology X := interval_hull_secondCountable cover
instance : SecondCountableTopology Y := interval_hull_secondCountable base

def deckLetter (h : G) (x : CoverLetter) : CoverLetter := (x.1, h * x.2)

theorem lifted_deck (i : Letter) (g h : G) :
    (liftedWord i g).map (deckLetter h) = liftedWord i (h * g) := by
  apply List.ext_getElem
  · simp [liftedWord]
  · intro n hn hm
    simp [liftedWord, deckLetter, mul_assoc]

theorem cover_rule_deck (h : G) (x : CoverLetter) :
    (coverRule x).map (deckLetter h) = coverRule (deckLetter h x) :=
  lifted_deck x.1 x.2 h

theorem cover_A_contains_all (g : G) (x : CoverLetter) :
    x ∈ liftedWord A g := by
  have hm := lifted_A_contains_all x.1 (g⁻¹ * x.2)
  have h : deckLetter g (x.1, g⁻¹ * x.2) ∈ (liftedWord A 1).map (deckLetter g) :=
    List.mem_map.mpr ⟨(x.1, g⁻¹ * x.2), hm, rfl⟩
  rw [lifted_deck, mul_one] at h
  simpa [deckLetter, mul_assoc] using h

theorem cover_rule_contains_A (x : CoverLetter) :
    (A, x.2 * b) ∈ coverRule x := by
  rcases x with ⟨i,g⟩
  cases i <;>
    simp [coverRule, liftedWord, Rule.word, iterate, tau, wordPrefix, evalWord,
      colour, List.mapIdx_cons]

theorem base_primitive : Primitive base.σ := by
  refine ⟨1, ?_⟩
  intro i j
  cases i <;> cases j <;> decide

theorem cover_primitive : Primitive cover.σ := by
  refine ⟨2, ?_⟩
  intro i j
  change j ∈ (coverRule i).flatMap (blockWord coverRule 1)
  have h₁ : blockWord coverRule 1 = coverRule := by
    funext a
    simp [blockWord]
  rw [h₁]
  exact List.mem_flatMap.mpr
    ⟨(A, i.2 * b), cover_rule_contains_A i, cover_A_contains_all (i.2 * b) j⟩

theorem flowX_minimal (x : X) : DenseRange (fun t => flowX t x) :=
  VTile.minimal flowX_physical cover_primitive x

theorem flowY_minimal (x : Y) : DenseRange (fun t => flowY t x) :=
  VTile.minimal flowY_physical base_primitive x

instance : Nonempty X :=
  ⟨(VTile.realizes (S := cover) flowX cover_primitive expansion_gt_one (A, 1)).choose⟩

instance : Nonempty Y :=
  ⟨(VTile.realizes (S := base) flowY base_primitive expansion_gt_one A).choose⟩

instance : PreconnectedSpace X :=
  (flowX_minimal (Classical.arbitrary X)).preconnectedSpace
    ((VFlow.continuous_move cover).comp (continuous_id.prodMk continuous_const))

instance : PreconnectedSpace Y :=
  (flowY_minimal (Classical.arbitrary Y)).preconnectedSpace
    ((VFlow.continuous_move base).comp (continuous_id.prodMk continuous_const))

instance : ConnectedSpace X := ⟨inferInstance⟩
instance : ConnectedSpace Y := ⟨inferInstance⟩

def OccX (x : X) (u : ℝ) (a : CoverLetter) : Prop := cover.At flowX x u a
def OccY (x : Y) (u : ℝ) (a : Letter) : Prop := base.At flowY x u a

/-- The actual marked intervals (left endpoints and types) determine the point. -/
theorem X_ext (x y : X) (h : ∀ u a, OccX x u a ↔ OccX y u a) : x = y :=
  VTile.ext flowX_physical x y (fun u a hu => (h u a).mp hu)

theorem Y_ext (x y : Y) (h : ∀ u a, OccY x u a ↔ OccY y u a) : x = y :=
  VTile.ext flowY_physical x y (fun u a hu => (h u a).mp hu)

#print axioms cover_primitive
#print axioms flowX_physical
#print axioms flowX_minimal
#print axioms X_ext

end Pisot79.Native
