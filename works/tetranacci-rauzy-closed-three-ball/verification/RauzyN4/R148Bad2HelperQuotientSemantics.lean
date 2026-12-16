import RauzyN4.R148AllHistoryContextSemantics
import RauzyN4.R148ContextTableStep
import RauzyN4.R148Bad2HelperQuotientData

/-!
  GM Bad2 helper synchronisation: the actual finite product is consumed by
  the real equality `Trace`, rather than by a representative prefix.

  The data module has the target-relative product table.  This file supplies
  the missing semantic bridge.  A row records

    (left L1 quotient class, equality endpoint, right L1 quotient class).

  The only quotient used here is the pure L1 quotient.  In particular, no
  sign or `OrderTag` is used to obtain the right L1 state.  The induction is
  over the actual `Trace`; the finite table is used only for its one-step
  closedness checks.

  This source is intentionally kept separate from the generated Data file.
  It has not been compiled in this workspace (the owning root controls the
  later n4/native checks).

  Integration note: Data v2 now aliases the edge directly to
  `R148EqualityTailRealization.Edge`; an earlier candidate used the stale
  `R148EqualityTailData.Edge` spelling.  This file deliberately uses the
  fully qualified real edge below as an additional source-level guard.
-/

noncomputable section
open Set
namespace RauzyN4.R148Bad2HelperQuotientSemantics

open RauzyN4.R148AllHistoryContextSemantics
open RauzyN4.R148Bad2HelperQuotientData
open RauzyN4.R148ContextTableData
open RauzyN4.R148ContextTableStep
open RauzyN4.R148EqualityTailData
open RauzyN4.R148EqualityTailRealization
open RauzyN4.R148GIOrderedHistoryData
open RauzyN4.R148CarryCoordinates

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

abbrev Bad2L1 := Bad2OrderedContextId

def bad2L1Fold (a : List Bool) : Bad2L1 :=
  a.foldl bad2ActualOrderedContextNext orderedInitialContextId

def bad2LeftClassFold (a : List Bool) : Bad2LeftClass :=
  bad2LeftClassOfL1 (bad2L1Fold a)

def bad2RightClassFold (a : List Bool) : Bad2RightClass :=
  bad2RightClassOfL1 (bad2L1Fold a)

/-! This is the actual edge, not an equality-table replacement. -/
def bad2TrueEdge (i j : Bad2EqualityId) (a : Bool × Bool) : Prop :=
  RauzyN4.R148EqualityTailRealization.Edge i j a

private theorem bad2_data_edge_is_true (i j : Bad2EqualityId) (a : Bool × Bool) :
    bad2ActualEqualityEdge i j a ↔ bad2TrueEdge i j a := by
  rfl

instance bad2TrueEdge_decidable (i j : Bad2EqualityId) (a : Bool × Bool) :
    Decidable (bad2TrueEdge i j a) := by
  unfold bad2TrueEdge
  infer_instance

/-! The Data aliases are tied back to the existing `eqNext` API.  This is a
  useful guard against accidentally proving the product for a private edge
  relation. -/
private theorem bad2_true_edge_iff_eqNext (i j : Bad2EqualityId) (left right : Bool) :
    bad2TrueEdge i j (left, right) ↔
      bad2ActualEqualityNext i left right = some j := by
  exact (RauzyN4.R148ContextTableStep.eqNext_iff_edge i j left right).symm

/-! The two quotient maps are congruences for the already accepted GI
  `orderedContextNext`, checked over the complete finite L1 domain. -/
private theorem bad2_class_step_checked_block_0000 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨0 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨0 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨0 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨0 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_0128 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨128 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨128 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨128 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨128 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_0256 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨256 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨256 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨256 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨256 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_0384 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨384 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨384 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨384 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨384 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_0512 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨512 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨512 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨512 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨512 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_0640 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨640 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨640 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨640 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨640 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_0768 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨768 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨768 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨768 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨768 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_0896 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨896 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨896 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨896 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨896 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_1024 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨1024 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1024 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨1024 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1024 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_1152 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨1152 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1152 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨1152 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1152 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_1280 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨1280 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1280 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨1280 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1280 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_1408 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨1408 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1408 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨1408 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1408 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_1536 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨1536 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1536 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨1536 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1536 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_1664 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨1664 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1664 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨1664 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1664 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_1792 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨1792 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1792 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨1792 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1792 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_1920 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨1920 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1920 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨1920 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨1920 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_2048 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨2048 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2048 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨2048 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2048 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_2176 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨2176 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2176 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨2176 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2176 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_2304 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨2304 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2304 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨2304 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2304 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_2432 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨2432 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2432 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨2432 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2432 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_2560 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨2560 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2560 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨2560 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2560 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_2688 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨2688 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2688 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨2688 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2688 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_2816 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨2816 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2816 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨2816 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2816 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_2944 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨2944 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2944 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨2944 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨2944 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_3072 :
    ∀ k : Fin 128, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨3072 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨3072 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨3072 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨3072 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_block_3200 :
    ∀ k : Fin 70, ∀ b : Bool,
      (bad2LeftClassNext
          (bad2LeftClassOfL1 (⟨3200 + k.val, by omega⟩ : Bad2L1)) b =
        bad2LeftClassOfL1
          (bad2ActualOrderedContextNext
            (⟨3200 + k.val, by omega⟩ : Bad2L1) b)) ∧
      (bad2RightClassNext
          (bad2RightClassOfL1 (⟨3200 + k.val, by omega⟩ : Bad2L1)) b =
        bad2RightClassOfL1
          (bad2ActualOrderedContextNext
            (⟨3200 + k.val, by omega⟩ : Bad2L1) b)) := by
  decide +kernel

private theorem bad2_class_step_checked_all
    (i : Bad2L1) (b : Bool) :
      bad2LeftClassNext (bad2LeftClassOfL1 i) b =
          bad2LeftClassOfL1 (bad2ActualOrderedContextNext i b) ∧
        bad2RightClassNext (bad2RightClassOfL1 i) b =
          bad2RightClassOfL1 (bad2ActualOrderedContextNext i b) := by
  by_cases h0 : i.val < 128
  · let k : Fin 128 := ⟨i.val - 0, by omega⟩
    have heq : (⟨0 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_0000 k b
  by_cases h128 : i.val < 256
  · let k : Fin 128 := ⟨i.val - 128, by omega⟩
    have heq : (⟨128 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_0128 k b
  by_cases h256 : i.val < 384
  · let k : Fin 128 := ⟨i.val - 256, by omega⟩
    have heq : (⟨256 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_0256 k b
  by_cases h384 : i.val < 512
  · let k : Fin 128 := ⟨i.val - 384, by omega⟩
    have heq : (⟨384 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_0384 k b
  by_cases h512 : i.val < 640
  · let k : Fin 128 := ⟨i.val - 512, by omega⟩
    have heq : (⟨512 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_0512 k b
  by_cases h640 : i.val < 768
  · let k : Fin 128 := ⟨i.val - 640, by omega⟩
    have heq : (⟨640 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_0640 k b
  by_cases h768 : i.val < 896
  · let k : Fin 128 := ⟨i.val - 768, by omega⟩
    have heq : (⟨768 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_0768 k b
  by_cases h896 : i.val < 1024
  · let k : Fin 128 := ⟨i.val - 896, by omega⟩
    have heq : (⟨896 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_0896 k b
  by_cases h1024 : i.val < 1152
  · let k : Fin 128 := ⟨i.val - 1024, by omega⟩
    have heq : (⟨1024 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_1024 k b
  by_cases h1152 : i.val < 1280
  · let k : Fin 128 := ⟨i.val - 1152, by omega⟩
    have heq : (⟨1152 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_1152 k b
  by_cases h1280 : i.val < 1408
  · let k : Fin 128 := ⟨i.val - 1280, by omega⟩
    have heq : (⟨1280 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_1280 k b
  by_cases h1408 : i.val < 1536
  · let k : Fin 128 := ⟨i.val - 1408, by omega⟩
    have heq : (⟨1408 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_1408 k b
  by_cases h1536 : i.val < 1664
  · let k : Fin 128 := ⟨i.val - 1536, by omega⟩
    have heq : (⟨1536 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_1536 k b
  by_cases h1664 : i.val < 1792
  · let k : Fin 128 := ⟨i.val - 1664, by omega⟩
    have heq : (⟨1664 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_1664 k b
  by_cases h1792 : i.val < 1920
  · let k : Fin 128 := ⟨i.val - 1792, by omega⟩
    have heq : (⟨1792 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_1792 k b
  by_cases h1920 : i.val < 2048
  · let k : Fin 128 := ⟨i.val - 1920, by omega⟩
    have heq : (⟨1920 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_1920 k b
  by_cases h2048 : i.val < 2176
  · let k : Fin 128 := ⟨i.val - 2048, by omega⟩
    have heq : (⟨2048 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_2048 k b
  by_cases h2176 : i.val < 2304
  · let k : Fin 128 := ⟨i.val - 2176, by omega⟩
    have heq : (⟨2176 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_2176 k b
  by_cases h2304 : i.val < 2432
  · let k : Fin 128 := ⟨i.val - 2304, by omega⟩
    have heq : (⟨2304 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_2304 k b
  by_cases h2432 : i.val < 2560
  · let k : Fin 128 := ⟨i.val - 2432, by omega⟩
    have heq : (⟨2432 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_2432 k b
  by_cases h2560 : i.val < 2688
  · let k : Fin 128 := ⟨i.val - 2560, by omega⟩
    have heq : (⟨2560 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_2560 k b
  by_cases h2688 : i.val < 2816
  · let k : Fin 128 := ⟨i.val - 2688, by omega⟩
    have heq : (⟨2688 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_2688 k b
  by_cases h2816 : i.val < 2944
  · let k : Fin 128 := ⟨i.val - 2816, by omega⟩
    have heq : (⟨2816 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_2816 k b
  by_cases h2944 : i.val < 3072
  · let k : Fin 128 := ⟨i.val - 2944, by omega⟩
    have heq : (⟨2944 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_2944 k b
  by_cases h3072 : i.val < 3200
  · let k : Fin 128 := ⟨i.val - 3072, by omega⟩
    have heq : (⟨3072 + k.val, by omega⟩ : Bad2L1) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using bad2_class_step_checked_block_3072 k b
  let k : Fin 70 := ⟨i.val - 3200, by omega⟩
  have heq : (⟨3200 + k.val, by omega⟩ : Bad2L1) = i := by
    apply Fin.ext
    dsimp [k]
    omega
  simpa only [heq] using bad2_class_step_checked_block_3200 k b

private theorem bad2_left_class_step_checked :
    ∀ i : Bad2L1, ∀ b : Bool,
      bad2LeftClassNext (bad2LeftClassOfL1 i) b =
        bad2LeftClassOfL1 (bad2ActualOrderedContextNext i b) := by
  intro i b
  exact (bad2_class_step_checked_all i b).1

private theorem bad2_right_class_step_checked :
    ∀ i : Bad2L1, ∀ b : Bool,
      bad2RightClassNext (bad2RightClassOfL1 i) b =
        bad2RightClassOfL1 (bad2ActualOrderedContextNext i b) := by
  intro i b
  exact (bad2_class_step_checked_all i b).2


private theorem bad2_left_class_2472_checked :
    bad2LeftClassOfL1 (2472 : Bad2L1) = bad2RootLeftClass := by
  decide +kernel

private theorem bad2_right_class_2460_checked :
    bad2RightClassOfL1 (2460 : Bad2L1) = bad2HelperRightClass := by
  decide +kernel

/-! The singleton fibres needed at the final extraction.  These do not infer
  a state from a boundary or from H1; they inspect the literal quotient maps. -/
private theorem bad2_left_root_fibre_singleton :
    ∀ i : Bad2L1,
      bad2LeftClassOfL1 i = bad2RootLeftClass → i = (2472 : Bad2L1) := by
  decide +kernel

private theorem bad2_right_helper_fibre_singleton :
    ∀ i : Bad2L1,
      bad2RightClassOfL1 i = bad2HelperRightClass → i = (2460 : Bad2L1) := by
  decide +kernel

/-! The endpoint key H is an actual equality state.  The second theorem says
  that the native-state hypothesis in the public target pins the equality id
  to 80; it does not use a guessed integer cast. -/
private theorem bad2_h_native_state_checked :
    nativeState bad2HEqualityId =
      ⟨toNative ![0, 1, 0, 0], 0, 0⟩ := by
  decide +kernel

private theorem bad2_h_native_state_unique :
    ∀ j : Bad2EqualityId,
      nativeState j = ⟨toNative ![0, 1, 0, 0], 0, 0⟩ ↔
        j = bad2HEqualityId := by
  decide +kernel

/-! A row is a semantic product witness for two already read L1 tapes and an
  equality endpoint.  Keeping the two folds explicit is what prevents the
  sign-forgetting quotient from being used as an order argument. -/
def bad2RelationRealizes (r : Bad2RelationId)
    (leftPrefix rightPrefix : List Bool) (endpoint : Bad2EqualityId) : Prop :=
  bad2RelationRow r =
    ⟨bad2LeftClassFold leftPrefix, endpoint,
      bad2RightClassFold rightPrefix⟩

/-! Finite closedness of the generated 4,545-state relation.  The checked
  proposition is deterministic and is split into 128-row kernel blocks.
  For an actual `eqNext` successor `j`, the literal option is either
  impossible (`none`) or directly identifies the unique row.  Thus kernel
  reduction never searches an existential over all 4,545 relation ids for
  each edge. -/
private def bad2StepClosed (r : Bad2RelationId) (left right : Bool) : Prop :=
  match bad2ActualEqualityNext (bad2RelationRow r).equalityId left right with
  | none => True
  | some j =>
      match bad2PairStepOption r left right with
      | none => False
      | some r' =>
          bad2RelationRow r' =
            ⟨bad2LeftClassNext (bad2RelationRow r).leftClass left,
              j, bad2RightClassNext (bad2RelationRow r).rightClass right⟩

private instance bad2StepClosed_decidable (r : Bad2RelationId) (left right : Bool) :
    Decidable (bad2StepClosed r left right) := by
  unfold bad2StepClosed
  cases bad2ActualEqualityNext (bad2RelationRow r).equalityId left right with
  | none => infer_instance
  | some j =>
      cases bad2PairStepOption r left right with
      | none => infer_instance
      | some r' => infer_instance

private theorem bad2_pair_step_table_checked_block_0000 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨0 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_0128 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨128 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_0256 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨256 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_0384 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨384 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_0512 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨512 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_0640 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨640 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_0768 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨768 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_0896 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨896 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_1024 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨1024 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_1152 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨1152 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_1280 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨1280 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_1408 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨1408 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_1536 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨1536 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_1664 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨1664 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_1792 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨1792 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_1920 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨1920 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_2048 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨2048 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_2176 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨2176 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_2304 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨2304 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_2432 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨2432 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_2560 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨2560 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_2688 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨2688 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_2816 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨2816 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_2944 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨2944 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_3072 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨3072 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_3200 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨3200 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_3328 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨3328 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_3456 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨3456 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_3584 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨3584 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_3712 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨3712 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_3840 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨3840 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_3968 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨3968 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_4096 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨4096 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_4224 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨4224 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_4352 :
    ∀ k : Fin 128, ∀ left right : Bool,
      bad2StepClosed (⟨4352 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked_block_4480 :
    ∀ k : Fin 65, ∀ left right : Bool,
      bad2StepClosed (⟨4480 + k.val, by omega⟩ : Bad2RelationId) left right := by
  decide +kernel

private theorem bad2_pair_step_table_checked
    (r : Bad2RelationId) (left right : Bool)
    {j : Bad2EqualityId}
    (heq :
      bad2ActualEqualityNext (bad2RelationRow r).equalityId left right =
        some j) :
    match bad2PairStepOption r left right with
    | none => False
    | some r' =>
        bad2RelationRow r' =
          ⟨bad2LeftClassNext (bad2RelationRow r).leftClass left,
            j,
            bad2RightClassNext (bad2RelationRow r).rightClass right⟩ := by
  by_cases h0 : r.val < 128
  · let k : Fin 128 := ⟨r.val - 0, by omega⟩
    have heqIndex : (⟨0 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨0 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_0000 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h128 : r.val < 256
  · let k : Fin 128 := ⟨r.val - 128, by omega⟩
    have heqIndex : (⟨128 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨128 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_0128 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h256 : r.val < 384
  · let k : Fin 128 := ⟨r.val - 256, by omega⟩
    have heqIndex : (⟨256 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨256 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_0256 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h384 : r.val < 512
  · let k : Fin 128 := ⟨r.val - 384, by omega⟩
    have heqIndex : (⟨384 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨384 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_0384 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h512 : r.val < 640
  · let k : Fin 128 := ⟨r.val - 512, by omega⟩
    have heqIndex : (⟨512 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨512 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_0512 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h640 : r.val < 768
  · let k : Fin 128 := ⟨r.val - 640, by omega⟩
    have heqIndex : (⟨640 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨640 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_0640 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h768 : r.val < 896
  · let k : Fin 128 := ⟨r.val - 768, by omega⟩
    have heqIndex : (⟨768 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨768 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_0768 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h896 : r.val < 1024
  · let k : Fin 128 := ⟨r.val - 896, by omega⟩
    have heqIndex : (⟨896 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨896 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_0896 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h1024 : r.val < 1152
  · let k : Fin 128 := ⟨r.val - 1024, by omega⟩
    have heqIndex : (⟨1024 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨1024 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_1024 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h1152 : r.val < 1280
  · let k : Fin 128 := ⟨r.val - 1152, by omega⟩
    have heqIndex : (⟨1152 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨1152 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_1152 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h1280 : r.val < 1408
  · let k : Fin 128 := ⟨r.val - 1280, by omega⟩
    have heqIndex : (⟨1280 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨1280 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_1280 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h1408 : r.val < 1536
  · let k : Fin 128 := ⟨r.val - 1408, by omega⟩
    have heqIndex : (⟨1408 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨1408 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_1408 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h1536 : r.val < 1664
  · let k : Fin 128 := ⟨r.val - 1536, by omega⟩
    have heqIndex : (⟨1536 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨1536 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_1536 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h1664 : r.val < 1792
  · let k : Fin 128 := ⟨r.val - 1664, by omega⟩
    have heqIndex : (⟨1664 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨1664 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_1664 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h1792 : r.val < 1920
  · let k : Fin 128 := ⟨r.val - 1792, by omega⟩
    have heqIndex : (⟨1792 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨1792 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_1792 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h1920 : r.val < 2048
  · let k : Fin 128 := ⟨r.val - 1920, by omega⟩
    have heqIndex : (⟨1920 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨1920 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_1920 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h2048 : r.val < 2176
  · let k : Fin 128 := ⟨r.val - 2048, by omega⟩
    have heqIndex : (⟨2048 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨2048 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_2048 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h2176 : r.val < 2304
  · let k : Fin 128 := ⟨r.val - 2176, by omega⟩
    have heqIndex : (⟨2176 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨2176 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_2176 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h2304 : r.val < 2432
  · let k : Fin 128 := ⟨r.val - 2304, by omega⟩
    have heqIndex : (⟨2304 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨2304 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_2304 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h2432 : r.val < 2560
  · let k : Fin 128 := ⟨r.val - 2432, by omega⟩
    have heqIndex : (⟨2432 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨2432 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_2432 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h2560 : r.val < 2688
  · let k : Fin 128 := ⟨r.val - 2560, by omega⟩
    have heqIndex : (⟨2560 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨2560 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_2560 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h2688 : r.val < 2816
  · let k : Fin 128 := ⟨r.val - 2688, by omega⟩
    have heqIndex : (⟨2688 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨2688 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_2688 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h2816 : r.val < 2944
  · let k : Fin 128 := ⟨r.val - 2816, by omega⟩
    have heqIndex : (⟨2816 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨2816 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_2816 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h2944 : r.val < 3072
  · let k : Fin 128 := ⟨r.val - 2944, by omega⟩
    have heqIndex : (⟨2944 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨2944 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_2944 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h3072 : r.val < 3200
  · let k : Fin 128 := ⟨r.val - 3072, by omega⟩
    have heqIndex : (⟨3072 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨3072 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_3072 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h3200 : r.val < 3328
  · let k : Fin 128 := ⟨r.val - 3200, by omega⟩
    have heqIndex : (⟨3200 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨3200 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_3200 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h3328 : r.val < 3456
  · let k : Fin 128 := ⟨r.val - 3328, by omega⟩
    have heqIndex : (⟨3328 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨3328 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_3328 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h3456 : r.val < 3584
  · let k : Fin 128 := ⟨r.val - 3456, by omega⟩
    have heqIndex : (⟨3456 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨3456 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_3456 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h3584 : r.val < 3712
  · let k : Fin 128 := ⟨r.val - 3584, by omega⟩
    have heqIndex : (⟨3584 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨3584 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_3584 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h3712 : r.val < 3840
  · let k : Fin 128 := ⟨r.val - 3712, by omega⟩
    have heqIndex : (⟨3712 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨3712 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_3712 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h3840 : r.val < 3968
  · let k : Fin 128 := ⟨r.val - 3840, by omega⟩
    have heqIndex : (⟨3840 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨3840 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_3840 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h3968 : r.val < 4096
  · let k : Fin 128 := ⟨r.val - 3968, by omega⟩
    have heqIndex : (⟨3968 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨3968 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_3968 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h4096 : r.val < 4224
  · let k : Fin 128 := ⟨r.val - 4096, by omega⟩
    have heqIndex : (⟨4096 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨4096 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_4096 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h4224 : r.val < 4352
  · let k : Fin 128 := ⟨r.val - 4224, by omega⟩
    have heqIndex : (⟨4224 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨4224 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_4224 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  by_cases h4352 : r.val < 4480
  · let k : Fin 128 := ⟨r.val - 4352, by omega⟩
    have heqIndex : (⟨4352 + k.val, by omega⟩ : Bad2RelationId) = r := by
      apply Fin.ext
      dsimp [k]
      omega
    have hblock :
        bad2ActualEqualityNext
              (bad2RelationRow
                (⟨4352 + k.val, by omega⟩ : Bad2RelationId)).equalityId
              left right = some j := by
      simpa only [heqIndex] using heq
    have h := bad2_pair_step_table_checked_block_4352 k left right
    unfold bad2StepClosed at h
    rw [hblock] at h
    simpa only [heqIndex] using h
  let k : Fin 65 := ⟨r.val - 4480, by omega⟩
  have heqIndex : (⟨4480 + k.val, by omega⟩ : Bad2RelationId) = r := by
    apply Fin.ext
    dsimp [k]
    omega
  have hblock :
      bad2ActualEqualityNext
            (bad2RelationRow
              (⟨4480 + k.val, by omega⟩ : Bad2RelationId)).equalityId
            left right = some j := by
    simpa only [heqIndex] using heq
  have h := bad2_pair_step_table_checked_block_4480 k left right
  unfold bad2StepClosed at h
  rw [hblock] at h
  simpa only [heqIndex] using h


/-! The actual-edge form consumed by the Trace induction.  The `eqNext` iff
  above is used to identify the endpoint selected by the table check; no
  self-defined edge relation is introduced. -/
private theorem bad2_pair_step_checked
    (r : Bad2RelationId) (left right : Bool)
    {j : Bad2EqualityId}
    (he : bad2TrueEdge (bad2RelationRow r).equalityId j (left, right)) :
    ∃ r' : Bad2RelationId,
      bad2PairStepOption r left right = some r' ∧
        bad2RelationRow r' =
          ⟨bad2LeftClassNext (bad2RelationRow r).leftClass left,
            j,
            bad2RightClassNext (bad2RelationRow r).rightClass right⟩ := by
  have hq := (bad2_true_edge_iff_eqNext
    (bad2RelationRow r).equalityId j left right).mp he
  have htable := bad2_pair_step_table_checked r left right hq
  cases h : bad2PairStepOption r left right with
  | none =>
      simp [h] at htable
  | some r' =>
      refine ⟨r', rfl, ?_⟩
      simpa [h] using htable

private theorem bad2_initial_relation_realizes :
    bad2RelationRealizes bad2RelationStart [] [] bad2InitialEqualityId := by
  unfold bad2RelationRealizes
  decide +kernel

private theorem bad2_relation_target_row :
    bad2RelationRow bad2RelationTarget =
      ⟨bad2RootLeftClass, bad2HEqualityId, bad2HelperRightClass⟩ := by
  decide +kernel

private theorem bad2_left_class_append (u : List Bool) (b : Bool) :
    bad2LeftClassFold (u ++ [b]) =
      bad2LeftClassNext (bad2LeftClassFold u) b := by
  simp only [bad2LeftClassFold, bad2L1Fold, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  exact (bad2_left_class_step_checked
    (bad2L1Fold u) b).symm

private theorem bad2_right_class_append (u : List Bool) (b : Bool) :
    bad2RightClassFold (u ++ [b]) =
      bad2RightClassNext (bad2RightClassFold u) b := by
  simp only [bad2RightClassFold, bad2L1Fold, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  exact (bad2_right_class_step_checked
    (bad2L1Fold u) b).symm

/-! One actual edge extends a semantic product witness by one pair digit. -/
private theorem bad2_relation_step_of_realizes
    {r : Bad2RelationId} {u v : List Bool}
    {i j : Bad2EqualityId} {left right : Bool}
    (hr : bad2RelationRealizes r u v i)
    (he : bad2TrueEdge i j (left, right)) :
    ∃ r' : Bad2RelationId,
      bad2PairStepOption r left right = some r' ∧
        bad2RelationRealizes r' (u ++ [left]) (v ++ [right]) j := by
  have hrow : bad2RelationRow r =
      ⟨bad2LeftClassFold u, i, bad2RightClassFold v⟩ := hr
  have he' :
      bad2TrueEdge (bad2RelationRow r).equalityId j (left, right) := by
    rw [hrow]
    exact he
  obtain ⟨r', hstep, hrow'⟩ := bad2_pair_step_checked r left right he'
  rw [hrow] at hrow'
  have hrow'' : bad2RelationRow r' =
      ⟨bad2LeftClassNext (bad2LeftClassFold u) left, j,
        bad2RightClassNext (bad2RightClassFold v) right⟩ := by
    simpa using hrow'
  refine ⟨r', hstep, ?_⟩
  calc
    bad2RelationRow r' =
        ⟨bad2LeftClassNext (bad2LeftClassFold u) left, j,
          bad2RightClassNext (bad2RightClassFold v) right⟩ := hrow''
    _ = ⟨bad2LeftClassFold (u ++ [left]), j,
          bad2RightClassFold (v ++ [right])⟩ := by
      rw [bad2_left_class_append, bad2_right_class_append]

/-! The requested all-history induction.  Prefixes `u` and `v` are arbitrary
  actual prefixes, so the theorem cannot silently replace a real right tape by
  a shortest representative. -/
private theorem bad2_trace_product_induction
    {i j : Bad2EqualityId} {w : PairWord}
    (ht : Trace i w j) (u v : List Bool) (r : Bad2RelationId)
    (hr : bad2RelationRealizes r u v i) :
    ∃ r' : Bad2RelationId,
      bad2RelationRealizes r' (u ++ w.map Prod.fst)
        (v ++ w.map Prod.snd) j := by
  induction ht generalizing u v r with
  | nil =>
      exact ⟨r, by simpa using hr⟩
  | @cons i k j a w hhead htail ih =>
      obtain ⟨r₁, hstep, hr₁⟩ :=
        bad2_relation_step_of_realizes hr hhead
      obtain ⟨r₂, hr₂⟩ :=
        ih (u := u ++ [a.1]) (v := v ++ [a.2]) (r := r₁) hr₁
      refine ⟨r₂, ?_⟩
      simpa [List.map_cons, List.append_assoc] using hr₂

/-! Public actual Trace-to-product bridge from the fixed zero state. -/
private theorem bad2_trace_product
    {w : PairWord} {j : Bad2EqualityId}
    (ht : Trace zeroStateId w j) :
    ∃ r : Bad2RelationId,
      bad2RelationRealizes r (w.map Prod.fst) (w.map Prod.snd) j := by
  obtain ⟨r, hr⟩ := bad2_trace_product_induction ht [] []
    bad2RelationStart bad2_initial_relation_realizes
  refine ⟨r, ?_⟩
  simpa using hr

/-! The target fibre is a literal relation fact.  The equality endpoint is H;
  sign is absent from this statement. -/
private theorem bad2_target_relation_fibre :
    ∀ r : Bad2RelationId,
      (bad2RelationRow r).leftClass = bad2RootLeftClass →
      (bad2RelationRow r).equalityId = bad2HEqualityId →
      (bad2RelationRow r).rightClass = bad2HelperRightClass := by
  decide +kernel

/-! Exact user-facing all-q pure-L1 synchronization theorem.  Its only
  geometric hypothesis is the actual `Trace`; no caller-supplied product
  invariant is hidden in the arguments. -/
theorem bad2_actual_right_l1_sync
    {w : PairWord} {j : Bad2EqualityId}
    (ht : Trace zeroStateId w j)
    (hleft : bad2L1Fold (w.map Prod.fst) = (2472 : Bad2L1))
    (hend : nativeState j = ⟨toNative ![0, 1, 0, 0], 0, 0⟩) :
    bad2L1Fold (w.map Prod.snd) = (2460 : Bad2L1) := by
  have hj : j = bad2HEqualityId :=
    (bad2_h_native_state_unique j).mp hend
  obtain ⟨r, hrow⟩ := bad2_trace_product ht
  have hleftClass : (bad2RelationRow r).leftClass = bad2RootLeftClass := by
    rw [hrow]
    change bad2LeftClassOfL1 (bad2L1Fold (w.map Prod.fst)) =
      bad2RootLeftClass
    rw [hleft]
    exact bad2_left_class_2472_checked
  have heq : (bad2RelationRow r).equalityId = bad2HEqualityId := by
    rw [hrow]
    exact hj ▸ rfl
  have hrightClass :
      bad2RightClassFold (w.map Prod.snd) = bad2HelperRightClass := by
    have htarget := bad2_target_relation_fibre r hleftClass heq
    exact (congrArg Bad2QuotientTriple.rightClass hrow).symm.trans htarget
  exact bad2_right_helper_fibre_singleton
    (bad2L1Fold (w.map Prod.snd)) hrightClass

/-! A complete-block spelling is useful to downstream callers that already
  have a whole `PairWord`; it is only an alias for the same actual theorem and
  does not weaken it to a representative-prefix or sign premise. -/
private theorem bad2_completeBlock_right_l1_sync
    (w : PairWord) (j : Bad2EqualityId)
    (ht : Trace zeroStateId w j)
    (hleft : bad2L1Fold (w.map Prod.fst) = (2472 : Bad2L1))
    (hend : nativeState j = ⟨toNative ![0, 1, 0, 0], 0, 0⟩) :
    bad2L1Fold (w.map Prod.snd) = (2460 : Bad2L1) :=
  bad2_actual_right_l1_sync ht hleft hend

/-! Direct actual-address entry point.  The existing all-history theorem
  `actual_equal_prefix_trace` supplies the exact finite `Trace` at depth `n`
  and identifies its endpoint with `actualState d e n`.  Thus this theorem
  consumes arbitrary admissible equal-code addresses, rather than asking a
  caller to manufacture a representative `PairWord` or an endpoint index.
  The left and right folds are the literal prefixes of the two addresses.
-/
theorem bad2_actual_addresses_right_l1_sync
    {d e : Digits} (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode d = originalCode e) (n : ℕ)
    (hleft :
      bad2L1Fold (List.ofFn (fun i : Fin n => d i.val)) = (2472 : Bad2L1))
    (hend :
      actualState d e n = ⟨toNative ![0, 1, 0, 0], 0, 0⟩) :
    bad2L1Fold (List.ofFn (fun i : Fin n => e i.val)) = (2460 : Bad2L1) := by
  obtain ⟨j, ht, hj⟩ := actual_equal_prefix_trace hd he hcode n
  have hleftPair :
      bad2L1Fold ((pairPrefixAt d e 0 n).map Prod.fst) = (2472 : Bad2L1) := by
    simpa [pairPrefixAt, List.map_ofFn, Function.comp_def] using hleft
  have hrightPair := bad2_actual_right_l1_sync ht hleftPair (hj.trans hend)
  simpa [pairPrefixAt, List.map_ofFn, Function.comp_def] using hrightPair

end RauzyN4.R148Bad2HelperQuotientSemantics
