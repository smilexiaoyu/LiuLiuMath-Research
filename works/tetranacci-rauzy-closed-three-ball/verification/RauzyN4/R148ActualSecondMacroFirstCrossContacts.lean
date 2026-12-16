import RauzyN4.R148ActualSecondMacroLiteralCells
import RauzyN4.R148ActualFirstMacroFourContacts
import RauzyN4.R148FullReturnContactNormalization
import RauzyN4.R148ActualMacroPredecessorNormalization
import RauzyN4.R148MacroReturnContactModels
import RauzyN4.R148ActualSecondMacroWholePredecessorContacts
import RauzyN4.R148ActualSecondMacroSecondCrossContacts
import Mathlib.Tactic

/-!
Whole actual contacts from second-cut new0 (cellRows index 2) to the twelve
old cells.  The carrier on every nonempty row is either a complete original
root image, the complete normalized pair carrier, or the complete return
colour carrier.  The omitted old index 12 is proved empty from the full
prefix comparison and the actual finite carry, so no graph/table value is
used as a geometric premise.
-/
noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualSecondMacroFirstCrossContacts
open OriginalStopping AffineCylinderInteriors
open R148ActualSecondMacroLiteralCells
open R148ActualFirstMacroFourContacts
open R148FullReturnContactNormalization
open R148ActualMacroPredecessorNormalization
open R148MacroReturnContactModels
open R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroSecondCrossContacts
open R148ActualRecursivePortRootIdentifications

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The twelve old rows in the frozen order `[0,1,3,4,5,6,7,8,10,11,12,13]`. -/
def secondOldCell (i : Fin 12) : OriginalStopping.Blocks :=
  secondCutCell (secondOldIndex i)

@[simp] theorem secondOldCell_values :
    secondOldCell 0 = secondCutCell 0 ∧
    secondOldCell 1 = secondCutCell 1 ∧
    secondOldCell 2 = secondCutCell 3 ∧
    secondOldCell 3 = secondCutCell 4 ∧
    secondOldCell 4 = secondCutCell 5 ∧
    secondOldCell 5 = secondCutCell 6 ∧
    secondOldCell 6 = secondCutCell 7 ∧
    secondOldCell 7 = secondCutCell 8 ∧
    secondOldCell 8 = secondCutCell 10 ∧
    secondOldCell 9 = secondCutCell 11 ∧
    secondOldCell 10 = secondCutCell 12 ∧
    secondOldCell 11 = secondCutCell 13 := by
  decide

/-- Actual normalized offsets, in the native carry coordinates. -/
theorem second_new0_old0_offset :
    normalizedOffset (word (secondOldCell 0)) (word secondMacroNew0) = rootAt 9 := by
  decide

theorem second_new0_old1_offset :
    normalizedOffset (word (secondOldCell 1)) (word secondMacroNew0) =
      Coloured.Kernel.carryVector 27 := by
  decide

theorem second_new0_old2_offset :
    normalizedOffset (word (secondOldCell 2)) (word secondMacroNew0) = rootAt 5 := by
  decide

theorem second_new0_old3_offset :
    normalizedOffset (word secondMacroNew0) (word (secondOldCell 3)) =
      Coloured.Kernel.carryVector 21 := by
  decide

theorem second_new0_old4_offset :
    normalizedOffset (word secondMacroNew0) (word (secondOldCell 4)) =
      Coloured.Kernel.carryVector 21 + wordShift (word [1]) := by
  decide

theorem second_new0_old5_offset :
    normalizedOffset (word (secondOldCell 5)) (word secondMacroNew0) = rootAt 4 := by
  decide

theorem second_new0_old6_offset :
    normalizedOffset (word secondMacroNew0) (word (secondOldCell 6)) =
      Coloured.Kernel.carryVector 24 := by
  decide

theorem second_new0_old7_offset :
    normalizedOffset (word secondMacroNew0) (word (secondOldCell 7)) =
      Coloured.Kernel.carryVector 24 + wordShift (word [1]) := by
  decide

theorem second_new0_old8_offset :
    normalizedOffset (word (secondOldCell 8)) (word secondMacroNew0) =
      Coloured.Kernel.carryVector 6 := by
  decide

theorem second_new0_old9_offset :
    normalizedOffset (word secondMacroNew0) (word (secondOldCell 9)) =
      Coloured.Kernel.carryVector 31 := by
  decide

theorem second_new0_old10_offset :
    normalizedOffset (word secondMacroNew0) (word (secondOldCell 10)) =
      ![2,0,-1,-1] := by
  decide

theorem second_new0_old11_offset :
    normalizedOffset (word (secondOldCell 11)) (word secondMacroNew0) = rootAt 1 := by
  decide

/-- Equal-scale root carriers.  The base is kept in the old-word frame. -/
theorem second_new0_old0_whole_root :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 0) =
      wordHomeomorph (word (secondOldCell 0)) '' planeRoot 9 := by
  exact equal_scale_pair_root (secondOldCell 0) secondMacroNew0 9 (by decide) (by decide)

theorem second_new0_old2_whole_root :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 2) =
      wordHomeomorph (word (secondOldCell 2)) '' planeRoot 5 := by
  exact equal_scale_pair_root (secondOldCell 2) secondMacroNew0 5 (by decide) (by decide)

theorem second_new0_old5_whole_root :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 5) =
      wordHomeomorph (word (secondOldCell 5)) '' planeRoot 4 := by
  exact equal_scale_pair_root (secondOldCell 5) secondMacroNew0 4 (by decide) (by decide)

theorem second_new0_old11_whole_root :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 11) =
      wordHomeomorph (word (secondOldCell 11)) '' planeRoot 1 := by
  exact equal_scale_pair_root (secondOldCell 11) secondMacroNew0 1 (by decide) (by decide)

/-- Equal-scale non-root carriers, retained as whole normalized intersections. -/
theorem second_new0_old1_whole_balanced :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 1) =
      wordHomeomorph (word (secondOldCell 1)) ''
        secondBalancedPointCarrier (Coloured.Kernel.carryVector 27) := by
  rw [inter_comm, whole_pair_normal_form (secondOldCell 1) secondMacroNew0 (by decide)]
  have hgap : (word secondMacroNew0).length - (word (secondOldCell 1)).length = 0 := by decide
  rw [normalizedCell, hgap, second_new0_old1_offset,
    normalForm_zero_image_balanced (Coloured.Kernel.carryVector 27) (by decide)]
  rfl

theorem second_new0_old8_whole_balanced :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 8) =
      wordHomeomorph (word (secondOldCell 8)) ''
        secondBalancedPointCarrier (Coloured.Kernel.carryVector 6) := by
  rw [inter_comm, whole_pair_normal_form (secondOldCell 8) secondMacroNew0 (by decide)]
  have hgap : (word secondMacroNew0).length - (word (secondOldCell 8)).length = 0 := by decide
  rw [normalizedCell, hgap, second_new0_old8_offset,
    normalForm_zero_image_balanced (Coloured.Kernel.carryVector 6) (by decide)]
  rfl

/-- Gap-one and gap-two whole return-colour carriers. -/
theorem second_new0_old3_whole_return :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 3) =
      wordHomeomorph (word secondMacroNew0) '' returnOverlap 21 0 := by
  exact whole_return_contact secondMacroNew0 (secondOldCell 3) 21 0 (by decide) (by decide)

theorem second_new0_old4_whole_return :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 4) =
      wordHomeomorph (word secondMacroNew0) '' returnOverlap 21 1 := by
  exact whole_return_contact secondMacroNew0 (secondOldCell 4) 21 1 (by decide) (by decide)

theorem second_new0_old6_whole_return :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 6) =
      wordHomeomorph (word secondMacroNew0) '' returnOverlap 24 0 := by
  exact whole_return_contact secondMacroNew0 (secondOldCell 6) 24 0 (by decide) (by decide)

theorem second_new0_old7_whole_return :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 7) =
      wordHomeomorph (word secondMacroNew0) '' returnOverlap 24 1 := by
  exact whole_return_contact secondMacroNew0 (secondOldCell 7) 24 1 (by decide) (by decide)

theorem second_new0_old9_whole_return :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 9) =
      wordHomeomorph (word secondMacroNew0) '' returnOverlap 31 0 := by
  exact whole_return_contact secondMacroNew0 (secondOldCell 9) 31 0 (by decide) (by decide)

theorem second_old12_extension_carry_excluded :
    ∀ extra : Fin 1 → Bool,
      wordCarry 0
        (extensionComparison secondMacroNew0 (secondOldCell 10)
          (List.ofFn extra)) ∉ binaryCarries := by
  intro extra
  have hb : extra 0 = false ∨ extra 0 = true := by
    cases h : extra 0 <;> simp [h]
  rcases hb with hb | hb
  · have he : extra = (fun _ : Fin 1 => false) := by
      funext i
      fin_cases i
      exact hb
    subst extra
    decide
  · have he : extra = (fun _ : Fin 1 => true) := by
      funext i
      fin_cases i
      exact hb
    subst extra
    decide

theorem second_new0_old10_empty :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell 10) = ∅ := by
  exact unequal_length_whole_planeCells_empty
    secondMacroNew0 (secondOldCell 10) 1 (by decide)
    second_old12_extension_carry_excluded

end RauzyN4.R148ActualSecondMacroFirstCrossContacts
