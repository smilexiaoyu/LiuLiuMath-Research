/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The maps of the coloured cover preserve the actual real height, and hence
commute with physical translation.  They are not unit-roof replacements.
-/
import SuspensionCover

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open LiuLiuMath.CRC
open LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open Set

section PhysicalMap

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
  [DiscreteTopology A] [DiscreteTopology B] [Finite A] [Finite B]
  (S : RealSubstitution A) (R : RealSubstitution B)
  (f : A → B) (hσ : ∀ a, (S.σ a).map f = R.σ (f a))
  (hℓ : ∀ a, R.ℓ (f a) = S.ℓ a)

def physicalMap : C(S.hull, R.hull) :=
  suspensionMap f hσ S.physicalRoof R.physicalRoof

def physicalStripMap (p : Strip S.physicalRoof) : Strip R.physicalRoof :=
  ⟨(sequenceMap f hσ p.val.1, p.val.2), p.property.1, by
    change p.val.2 ≤ R.ℓ (f (p.val.1.val 0))
    rw [hℓ]
    exact p.property.2⟩

include hℓ

theorem physicalMap_strip (p : Strip S.physicalRoof) :
    physicalMap S R f hσ (Quot.mk _ p) = Quot.mk _ (physicalStripMap S R f hσ hℓ p) := by
  change Quot.mk _ (point R.physicalRoof (sequenceMap f hσ p.val.1) (fraction p)) = _
  apply congrArg (Quot.mk (Seam (symbolic R.σ).shift R.physicalRoof))
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (p.val.2 / S.ℓ (p.val.1.val 0)) * R.ℓ (f (p.val.1.val 0)) = p.val.2
    rw [hℓ]
    exact div_mul_cancel₀ _ (S.pos _).ne'

theorem physicalMap_cut (x : Subshift S.σ) (n : ℤ) :
    VFlow.cut R (sequenceMap f hσ x) n = VFlow.cut S x n := by
  induction n using Int.induction_on with
  | zero => rw [VFlow.cut_zero, VFlow.cut_zero]
  | succ n ih => rw [VFlow.cut_succ, VFlow.cut_succ, ih, sequenceMap_val, hℓ]
  | pred n ih => rw [VFlow.cut_pred, VFlow.cut_pred, ih, sequenceMap_val, hℓ]

theorem physicalMap_line (x : Subshift S.σ) (u : ℝ) :
    physicalMap S R f hσ (VFlow.line S x u) =
      VFlow.line R (sequenceMap f hσ x) u := by
  obtain ⟨n,hn,hn'⟩ := VFlow.exists_cell S x u
  have hs : (x,u) ∈ VFlow.cell S n := ⟨hn,hn'.le⟩
  have hr : (sequenceMap f hσ x,u) ∈ VFlow.cell R n := by
    change VFlow.cut R _ n ≤ u ∧ u ≤ VFlow.cut R _ (n+1)
    rw [physicalMap_cut S R f hσ hℓ, physicalMap_cut S R f hσ hℓ]
    exact hs
  rw [VFlow.line_cell S x u n hs, physicalMap_strip S R f hσ hℓ,
    VFlow.line_cell R (sequenceMap f hσ x) u n hr]
  apply congrArg (Quot.mk (Seam (symbolic R.σ).shift R.physicalRoof))
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change u - VFlow.cut S x n = u - VFlow.cut R (sequenceMap f hσ x) n
    rw [physicalMap_cut S R f hσ hℓ]

theorem physicalMap_flow (t : ℝ) (x : S.hull) :
    physicalMap S R f hσ (VFlow.flow S t x) =
      VFlow.flow R t (physicalMap S R f hσ x) := by
  induction x using Quot.inductionOn with
  | _ p =>
    change physicalMap S R f hσ (VFlow.line S p.val.1 (p.val.2 + t)) = _
    rw [physicalMap_line S R f hσ hℓ, physicalMap_strip S R f hσ hℓ]
    rfl

end PhysicalMap

instance : AddAction ℝ X where
  vadd := fun t x => flowX t x
  zero_vadd := flowX.map_zero_apply
  add_vadd := flowX.map_add

instance : AddAction ℝ Y where
  vadd := fun t x => flowY t x
  zero_vadd := flowY.map_zero_apply
  add_vadd := flowY.map_add

instance : ContinuousVAdd ℝ X := ⟨VFlow.continuous_move cover⟩
instance : ContinuousVAdd ℝ Y := ⟨VFlow.continuous_move base⟩
instance : MeasurableSpace X := borel X
instance : MeasurableSpace Y := borel Y
instance : BorelSpace X := ⟨rfl⟩
instance : BorelSpace Y := ⟨rfl⟩

theorem vadd_X (t : ℝ) (x : X) : t +ᵥ x = flowX t x := rfl
theorem vadd_Y (t : ℝ) (x : Y) : t +ᵥ x = flowY t x := rfl

theorem forget_flow (t : ℝ) (x : X) : forget (flowX t x) = flowY t (forget x) :=
  physicalMap_flow cover base Prod.fst (fun a => lifted_forget a.1 a.2) (fun _ => rfl) t x

theorem deck_flow (g : G) (t : ℝ) (x : X) :
    deck g (flowX t x) = flowX t (deck g x) :=
  physicalMap_flow cover cover (deckLetter g) (cover_rule_deck g) (fun _ => rfl) t x

theorem deck_origin (g : G) (x : CoverSequence) :
    deck g (cover.origin x) = cover.origin (deckSequence g x) :=
  deck_arc g x 0

theorem forget_origin (x : CoverSequence) :
    forget (cover.origin x) = base.origin (forgetSequence x) :=
  forget_arc x 0

theorem OccX.deck {x : X} {u : ℝ} {a : CoverLetter} (hx : OccX x u a) (g : G) :
    OccX (deck g x) u (deckLetter g a) := by
  obtain ⟨z,hz,ha⟩ := hx
  refine ⟨deckSequence g z, ?_, ?_⟩
  · rw [← deck_flow, hz, deck_origin]
  · change deckLetter g (z.val 0) = deckLetter g a
    rw [ha]

theorem OccX.forget {x : X} {u : ℝ} {a : CoverLetter} (hx : OccX x u a) :
    OccY (forget x) u a.1 := by
  obtain ⟨z,hz,ha⟩ := hx
  refine ⟨forgetSequence z, ?_, ?_⟩
  · rw [← forget_flow, hz, forget_origin]
  · change (z.val 0).1 = a.1
    rw [ha]

theorem OccX.flow {x : X} {u : ℝ} {a : CoverLetter} (hx : OccX x u a) (t : ℝ) :
    OccX (flowX t x) (u - t) a := VTile.moved hx t

theorem OccX.flow_iff (x : X) (t u : ℝ) (a : CoverLetter) :
    OccX (flowX t x) u a ↔ OccX x (u + t) a := by
  constructor
  · intro h
    have hh := h.flow (-t)
    rw [← flowX.map_add, neg_add_cancel, flowX.map_zero_apply, sub_neg_eq_add] at hh
    exact hh
  · intro h
    have hh := h.flow t
    simpa only [add_sub_cancel_right] using hh

theorem OccX.deck_iff (x : X) (g : G) (u : ℝ) (a : CoverLetter) :
    OccX (Pisot79.Native.deck g x) u a ↔ OccX x u (deckLetter g⁻¹ a) := by
  constructor
  · intro h
    have hh := h.deck g⁻¹
    rw [← deck_mul, inv_mul_cancel, deck_one] at hh
    exact hh
  · intro h
    have hh := h.deck g
    simpa [deckLetter, mul_assoc] using hh

theorem OccX.unique {x : X} {u v t : ℝ} {a b : CoverLetter}
    (ha : OccX x u a) (hb : OccX x v b)
    (ht : t ∈ Ico u (u + length a.1)) (ht' : t ∈ Ico v (v + length b.1)) :
    u = v ∧ a = b :=
  VTile.unique flowX_physical ha hb ht ht'

theorem OccX.same_anchor {x : X} {u : ℝ} {a b : CoverLetter}
    (ha : OccX x u a) (hb : OccX x u b) : a = b :=
  (OccX.unique ha hb ⟨le_rfl, lt_add_of_pos_right _ (length_pos _)⟩
    ⟨le_rfl, lt_add_of_pos_right _ (length_pos _)⟩).2

#print axioms physicalMap_flow
#print axioms forget_flow
#print axioms deck_flow
#print axioms OccX.deck

end Pisot79.Native
