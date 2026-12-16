import RauzyN4.R148ActualSecondMacroLiteralCells
import RauzyN4.R148ActualMacroPredecessorNormalization
import RauzyN4.R148FullReturnContactNormalization
import RauzyN4.R148MacroReturnContactModels
import RauzyN4.R148ActualFirstMacroFourContacts
import RauzyN4.BalancedContacts
import RauzyN4.R148ActualSecondMacroWholePredecessorContacts
import Mathlib.Tactic

/-!
Exact second-new1 contacts against the twelve selected old cells in the
literal second macro.  The integer offset is computed by
`normalizedOffset`; finite archive contact labels are not used as geometric
premises.  Equal-scale contacts are reduced to original root, balanced-point,
or empty whole carriers.  Four unequal-scale empty contacts are excluded over every finite tail
completion; the two live unequal-scale contacts retain whole return-colour carriers.

This file concerns only the new cell at selected index 9.  It does not assert
anything about the other new cell, all sixty-one predecessors, or an open-side
fundamental-group statement.
-/

noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualSecondMacroSecondCrossContacts

open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine
open R148ActualRecursivePortRootIdentifications
open R148ActualMacroPredecessorNormalization
open R148FullReturnContactNormalization
open R148MacroReturnContactModels
open R148ActualFirstMacroFourContacts
open R148ActualSecondMacroLiteralCells
open R148ActualSecondMacroWholePredecessorContacts

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! The following lemma is the generic equal-scale carrier identity used for
the two non-root equal-scale cases.  It is stated as a stable-plane preimage,
so no chosen representative point is smuggled into the normalization. -/

private theorem original_contact_empty_of_not_eighteen (q : Z4)
    (hq : IsA3 q) (hq0 : q ≠ 0) (hnot : q ∉ eighteenShifts) :
    originalTile ∩ translatedTile q = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hN
  exact hnot ((complete_neighbor_classification q).mp ⟨hq, hq0, hN⟩)

private theorem normalForm_zero_image_contact (q : Z4) (hq : IsA3 q) :
    planeTranslate 0 ∩
      (normalFormHomeomorph 0 q '' planeTranslate 0) =
      (Subtype.val ⁻¹' (originalTile ∩ translatedTile q) : Set stablePlane) := by
  have hp : proj q = latticeVec q := proj_on_a3 hq
  ext x
  constructor
  · rintro ⟨hx, y, hy, he⟩
    change (x : R4) ∈ originalTile ∩ translatedTile q
    refine ⟨?_, ?_⟩
    · simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using hx
    · change (x : R4) - latticeVec q ∈ originalTile
      have hev := congrArg Subtype.val he
      rw [normalFormHomeomorph_val] at hev
      change proj q + (y : R4) = (x : R4) at hev
      rw [← hev, hp, add_sub_cancel_left]
      simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using hy
  · intro hx
    change (x : R4) ∈ originalTile ∩ translatedTile q at hx
    refine ⟨?_, ?_⟩
    · simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using hx.1
    have hxt := hx.2
    change (x : R4) - latticeVec q ∈ originalTile at hxt
    let y : stablePlane :=
      ⟨(x : R4) - proj q, stable_difference x.property (total_P _)⟩
    refine ⟨y, ?_, ?_⟩
    · change (x : R4) - proj q ∈ translatedTile 0
      rw [translatedTile_zero, hp]
      exact hxt
    · apply Subtype.ext
      rw [normalFormHomeomorph_val]
      change proj q + ((x : R4) - proj q) = (x : R4)
      abel

private theorem normalForm_zero_image_empty (q : Z4) (hq : IsA3 q)
    (hq0 : q ≠ 0) (hnot : q ∉ eighteenShifts) :
    planeTranslate 0 ∩
      (normalFormHomeomorph 0 q '' planeTranslate 0) = ∅ := by
  rw [normalForm_zero_image_contact q hq,
    original_contact_empty_of_not_eighteen q hq hq0 hnot]
  simp

theorem normalForm_zero_image_balanced (q : Z4)
    (hq : q ∈ sixBalanced) :
    planeTranslate 0 ∩
      (normalFormHomeomorph 0 q '' planeTranslate 0) =
      (Subtype.val ⁻¹' ({balancedPoint q} : Set R4) : Set stablePlane) := by
  have hqA : IsA3 q :=
    (eighteen_a3_ne_zero (balanced_subset_eighteen hq)).1
  rw [normalForm_zero_image_contact q hqA, balanced_contact_eq_singleton hq]

/-! A named exact model for the four unequal-scale pairs.  The definition is
the right-hand side of `whole_pair_normal_form`, hence it retains all original
infinite tails. -/

def secondBalancedPointCarrier (q : Z4) : Set stablePlane :=
  (Subtype.val ⁻¹' ({balancedPoint q} : Set R4) : Set stablePlane)

theorem second_new1_old0_whole_empty :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 0) = ∅ := by
  rw [inter_comm,
    whole_pair_normal_form (secondCutCell 0) secondMacroNew1 (by decide)]
  have hgap :
      (word secondMacroNew1).length - (word (secondCutCell 0)).length = 0 := by
    decide
  have hoff :
      normalizedOffset (word (secondCutCell 0)) (word secondMacroNew1) =
        ![2,-2,0,0] := by
    decide
  rw [normalizedCell, hgap, hoff]
  rw [normalForm_zero_image_empty ![2,-2,0,0] (by decide) (by decide) (by decide), image_empty]

theorem second_new1_old1_whole_empty :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 1) = ∅ := by
  rw [inter_comm,
    whole_pair_normal_form (secondCutCell 1) secondMacroNew1 (by decide)]
  have hgap :
      (word secondMacroNew1).length - (word (secondCutCell 1)).length = 0 := by
    decide
  have hoff :
      normalizedOffset (word (secondCutCell 1)) (word secondMacroNew1) =
        ![2,-2,-1,1] := by
    decide
  rw [normalizedCell, hgap, hoff]
  rw [normalForm_zero_image_empty ![2,-2,-1,1] (by decide) (by decide) (by decide), image_empty]

theorem second_new1_old3_whole_balanced :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 3) =
      wordHomeomorph (word (secondCutCell 3)) ''
        secondBalancedPointCarrier (Coloured.Kernel.carryVector 27) := by
  rw [inter_comm,
    whole_pair_normal_form (secondCutCell 3) secondMacroNew1 (by decide)]
  have hgap :
      (word secondMacroNew1).length - (word (secondCutCell 3)).length = 0 := by
    decide
  have hoff :
      normalizedOffset (word (secondCutCell 3)) (word secondMacroNew1) =
        Coloured.Kernel.carryVector 27 := by
    decide
  rw [normalizedCell, hgap, hoff]
  exact congrArg (fun S : Set stablePlane =>
    wordHomeomorph (word (secondCutCell 3)) '' S)
    (normalForm_zero_image_balanced (Coloured.Kernel.carryVector 27) (by decide))

theorem second_new1_old4_whole_empty :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 4) = ∅ := by
  apply unequal_length_whole_planeCells_empty secondMacroNew1 (secondCutCell 4) 1
  · decide
  · decide

theorem second_new1_old5_whole_empty :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 5) = ∅ := by
  apply unequal_length_whole_planeCells_empty secondMacroNew1 (secondCutCell 5) 2
  · decide
  · decide

theorem second_new1_old6_whole_empty :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 6) = ∅ := by
  rw [inter_comm,
    whole_pair_normal_form (secondCutCell 6) secondMacroNew1 (by decide)]
  have hgap :
      (word secondMacroNew1).length - (word (secondCutCell 6)).length = 0 := by
    decide
  have hoff :
      normalizedOffset (word (secondCutCell 6)) (word secondMacroNew1) =
        ![1,-2,1,0] := by
    decide
  rw [normalizedCell, hgap, hoff]
  rw [normalForm_zero_image_empty ![1,-2,1,0] (by decide) (by decide) (by decide), image_empty]

theorem second_new1_old7_whole_empty :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 7) = ∅ := by
  apply unequal_length_whole_planeCells_empty secondMacroNew1 (secondCutCell 7) 1
  · decide
  · decide

theorem second_new1_old8_whole_empty :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 8) = ∅ := by
  apply unequal_length_whole_planeCells_empty secondMacroNew1 (secondCutCell 8) 2
  · decide
  · decide

theorem second_new1_old10_whole_root5 :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 10) =
      wordHomeomorph (word (secondCutCell 10)) '' planeRoot 5 :=
  equal_scale_pair_root (secondCutCell 10) secondMacroNew1 5
    (by decide) (by decide)

theorem second_new1_old11_whole_return21 :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 11) =
      wordHomeomorph (word secondMacroNew1) '' returnOverlap 21 0 :=
  whole_return_contact secondMacroNew1 (secondCutCell 11) 21 0
    (by decide) (by decide)

theorem second_new1_old12_whole_return36 :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 12) =
      wordHomeomorph (word secondMacroNew1) '' returnOverlap 36 0 :=
  whole_return_contact secondMacroNew1 (secondCutCell 12) 36 0
    (by decide) (by decide)

theorem second_new1_old13_whole_root4 :
    planeCell secondMacroNew1 ∩ planeCell (secondCutCell 13) =
      wordHomeomorph (word (secondCutCell 13)) '' planeRoot 4 :=
  equal_scale_pair_root (secondCutCell 13) secondMacroNew1 4
    (by decide) (by decide)

/-! The complete twelve-entry atlas, in the frozen old-index order
`[0,1,3,4,5,6,7,8,10,11,12,13]`.  Every entry is a set equality; the
normalized entries are exact carriers from actual integer identities. -/

def secondNew1OldModel : Fin 12 → Set stablePlane :=
  ![
    (∅ : Set stablePlane),
    (∅ : Set stablePlane),
    wordHomeomorph (word (secondCutCell 3)) ''
      secondBalancedPointCarrier (Coloured.Kernel.carryVector 27),
    (∅ : Set stablePlane),
    (∅ : Set stablePlane),
    (∅ : Set stablePlane),
    (∅ : Set stablePlane),
    (∅ : Set stablePlane),
    wordHomeomorph (word (secondCutCell 10)) '' planeRoot 5,
    wordHomeomorph (word secondMacroNew1) '' returnOverlap 21 0,
    wordHomeomorph (word secondMacroNew1) '' returnOverlap 36 0,
    wordHomeomorph (word (secondCutCell 13)) '' planeRoot 4
  ]

theorem second_new1_all_old_contacts (k : Fin 12) :
    planeCell secondMacroNew1 ∩
        planeCell (secondCutCell (secondOldIndex k)) =
      secondNew1OldModel k := by
  fin_cases k
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old0_whole_empty
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old1_whole_empty
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old3_whole_balanced
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old4_whole_empty
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old5_whole_empty
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old6_whole_empty
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old7_whole_empty
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old8_whole_empty
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old10_whole_root5
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old11_whole_return21
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old12_whole_return36
  · simpa [secondOldIndex, secondNew1OldModel] using
      second_new1_old13_whole_root4

end RauzyN4.R148ActualSecondMacroSecondCrossContacts
