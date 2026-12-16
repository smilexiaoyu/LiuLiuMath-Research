import RauzyN4.R148WholeCutFrameData

/-!
UNCOMPILED WORKSPACE CANDIDATE; root owns every Lean/native/audit run.

All finite propositions below reduce actual fixed GI transitions, actual EP
predicates and actual FQ47 native integer frames. The generated data provide
only witnesses/equality right sides. The saturation induction quantifies over
ARBITRARILY LONG bit words; it never substitutes bounded representatives.

To connect this to an actual primitive new cell, the semantic bridge must
provide its actual complete parent GI fold and its diagonal endpoint with
unsafe-parent/safe-child boundary predicates. Contact completeness and FQ47
soundness remain required when filtering the full predecessor attachment.
No early-helper scheduling or zero-interference theorem is asserted here.
-/

noncomputable section
namespace RauzyN4.R148WholeCutFrameCertificates
open OriginalStopping R148GIOrderedHistoryData R148OrderedContextStep
open R148EqualityTailData R148WholeCutFrameFinite R148WholeCutFrameData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- The actual complete diagonal endpoint, with an unsafe parent boundary. -/
def diagonalCutEndpoint (t : GI) : Prop :=
  t.equalityId = zeroStateId ∧
  t.orderTag = R148OrderedHistorySemantics.orderEqual ∧
  t.boundaryId ≠ R148BoundarySubsetData.emptyBoundaryId

instance diagonalCutEndpoint_decidable (t : GI) :
    Decidable (diagonalCutEndpoint t) := by
  unfold diagonalCutEndpoint
  infer_instance

def cutGuard (i : OrderedContextId) : Prop :=
  saturated i ∧ ∃ t ∈ orderedContextFinset i, diagonalCutEndpoint t

def outputGuard (i : OrderedContextId) (c : Fin 4) : Prop :=
  saturated i ∧ ∃ t ∈ orderedContextFinset i,
    diagonalCutEndpoint t ∧
      R148EPActualPredicateBridge.wholeSafe t.boundaryId
        (R148ActualSecondMacroStoppingCompletion.rightReturnTail c.val)

instance cutGuard_decidable (i : OrderedContextId) : Decidable (cutGuard i) := by
  unfold cutGuard
  infer_instance

instance outputGuard_decidable (i : OrderedContextId) (c : Fin 4) :
    Decidable (outputGuard i c) := by
  unfold outputGuard R148EPActualPredicateBridge.wholeSafe
  infer_instance

def cutLookupCheck (i : OrderedContextId) : Prop :=
  match cutLookup i with
  | none => ¬ cutGuard i
  | some k => cutGuard i ∧ cutRow k = i

def outputLookupCheck (i : OrderedContextId) (c : Fin 4) : Prop :=
  match outputLookup i c with
  | none => ¬ outputGuard i c
  | some o => outputGuard i c ∧ outputRow o = i ∧ outputColour o = c

instance cutLookupCheck_decidable (i : OrderedContextId) :
    Decidable (cutLookupCheck i) := by
  unfold cutLookupCheck
  split <;> infer_instance

instance outputLookupCheck_decidable (i : OrderedContextId) (c : Fin 4) :
    Decidable (outputLookupCheck i c) := by
  unfold outputLookupCheck
  split <;> infer_instance

def rawRowCheck (i : OrderedContextId) : Prop :=
  (∀ a : Bool, saturated i → saturated (orderedContextNext i a)) ∧
    cutLookupCheck i ∧ ∀ c : Fin 4, outputLookupCheck i c

instance rawRowCheck_decidable (i : OrderedContextId) :
    Decidable (rawRowCheck i) := by
  unfold rawRowCheck
  infer_instance

def outputFrameCheck (o : OutputId) : Prop :=
  cutFrameFinset (outputRow o) (outputColour o) =
      profileOldFrames (outputProfile o) ∧
    outputColour o = profileColour (outputProfile o)

instance outputFrameCheck_decidable (o : OutputId) :
    Decidable (outputFrameCheck o) := by
  unfold outputFrameCheck
  infer_instance

private theorem raw_rows_checked_block_0000 :
    ∀ k : Fin 32, rawRowCheck (⟨0 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0032 :
    ∀ k : Fin 32, rawRowCheck (⟨32 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0064 :
    ∀ k : Fin 32, rawRowCheck (⟨64 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0096 :
    ∀ k : Fin 32, rawRowCheck (⟨96 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0128 :
    ∀ k : Fin 32, rawRowCheck (⟨128 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0160 :
    ∀ k : Fin 32, rawRowCheck (⟨160 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0192 :
    ∀ k : Fin 32, rawRowCheck (⟨192 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0224 :
    ∀ k : Fin 32, rawRowCheck (⟨224 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0256 :
    ∀ k : Fin 32, rawRowCheck (⟨256 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0288 :
    ∀ k : Fin 32, rawRowCheck (⟨288 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0320 :
    ∀ k : Fin 32, rawRowCheck (⟨320 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0352 :
    ∀ k : Fin 32, rawRowCheck (⟨352 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0384 :
    ∀ k : Fin 32, rawRowCheck (⟨384 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0416 :
    ∀ k : Fin 32, rawRowCheck (⟨416 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0448 :
    ∀ k : Fin 32, rawRowCheck (⟨448 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0480 :
    ∀ k : Fin 32, rawRowCheck (⟨480 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0512 :
    ∀ k : Fin 32, rawRowCheck (⟨512 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0544 :
    ∀ k : Fin 32, rawRowCheck (⟨544 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0576 :
    ∀ k : Fin 32, rawRowCheck (⟨576 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0608 :
    ∀ k : Fin 32, rawRowCheck (⟨608 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0640 :
    ∀ k : Fin 32, rawRowCheck (⟨640 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0672 :
    ∀ k : Fin 32, rawRowCheck (⟨672 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0704 :
    ∀ k : Fin 32, rawRowCheck (⟨704 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0736 :
    ∀ k : Fin 32, rawRowCheck (⟨736 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0768 :
    ∀ k : Fin 32, rawRowCheck (⟨768 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0800 :
    ∀ k : Fin 32, rawRowCheck (⟨800 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0832 :
    ∀ k : Fin 32, rawRowCheck (⟨832 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0864 :
    ∀ k : Fin 32, rawRowCheck (⟨864 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0896 :
    ∀ k : Fin 32, rawRowCheck (⟨896 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0928 :
    ∀ k : Fin 32, rawRowCheck (⟨928 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0960 :
    ∀ k : Fin 32, rawRowCheck (⟨960 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_0992 :
    ∀ k : Fin 32, rawRowCheck (⟨992 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1024 :
    ∀ k : Fin 32, rawRowCheck (⟨1024 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1056 :
    ∀ k : Fin 32, rawRowCheck (⟨1056 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1088 :
    ∀ k : Fin 32, rawRowCheck (⟨1088 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1120 :
    ∀ k : Fin 32, rawRowCheck (⟨1120 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1152 :
    ∀ k : Fin 32, rawRowCheck (⟨1152 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1184 :
    ∀ k : Fin 32, rawRowCheck (⟨1184 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1216 :
    ∀ k : Fin 32, rawRowCheck (⟨1216 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1248 :
    ∀ k : Fin 32, rawRowCheck (⟨1248 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1280 :
    ∀ k : Fin 32, rawRowCheck (⟨1280 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1312 :
    ∀ k : Fin 32, rawRowCheck (⟨1312 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1344 :
    ∀ k : Fin 32, rawRowCheck (⟨1344 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1376 :
    ∀ k : Fin 32, rawRowCheck (⟨1376 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1408 :
    ∀ k : Fin 32, rawRowCheck (⟨1408 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1440 :
    ∀ k : Fin 32, rawRowCheck (⟨1440 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1472 :
    ∀ k : Fin 32, rawRowCheck (⟨1472 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1504 :
    ∀ k : Fin 32, rawRowCheck (⟨1504 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1536 :
    ∀ k : Fin 32, rawRowCheck (⟨1536 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1568 :
    ∀ k : Fin 32, rawRowCheck (⟨1568 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1600 :
    ∀ k : Fin 32, rawRowCheck (⟨1600 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1632 :
    ∀ k : Fin 32, rawRowCheck (⟨1632 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1664 :
    ∀ k : Fin 32, rawRowCheck (⟨1664 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1696 :
    ∀ k : Fin 32, rawRowCheck (⟨1696 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1728 :
    ∀ k : Fin 32, rawRowCheck (⟨1728 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1760 :
    ∀ k : Fin 32, rawRowCheck (⟨1760 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1792 :
    ∀ k : Fin 32, rawRowCheck (⟨1792 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1824 :
    ∀ k : Fin 32, rawRowCheck (⟨1824 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1856 :
    ∀ k : Fin 32, rawRowCheck (⟨1856 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1888 :
    ∀ k : Fin 32, rawRowCheck (⟨1888 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1920 :
    ∀ k : Fin 32, rawRowCheck (⟨1920 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1952 :
    ∀ k : Fin 32, rawRowCheck (⟨1952 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_1984 :
    ∀ k : Fin 32, rawRowCheck (⟨1984 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2016 :
    ∀ k : Fin 32, rawRowCheck (⟨2016 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2048 :
    ∀ k : Fin 32, rawRowCheck (⟨2048 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2080 :
    ∀ k : Fin 32, rawRowCheck (⟨2080 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2112 :
    ∀ k : Fin 32, rawRowCheck (⟨2112 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2144 :
    ∀ k : Fin 32, rawRowCheck (⟨2144 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2176 :
    ∀ k : Fin 32, rawRowCheck (⟨2176 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2208 :
    ∀ k : Fin 32, rawRowCheck (⟨2208 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2240 :
    ∀ k : Fin 32, rawRowCheck (⟨2240 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2272 :
    ∀ k : Fin 32, rawRowCheck (⟨2272 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2304 :
    ∀ k : Fin 32, rawRowCheck (⟨2304 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2336 :
    ∀ k : Fin 32, rawRowCheck (⟨2336 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2368 :
    ∀ k : Fin 32, rawRowCheck (⟨2368 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2400 :
    ∀ k : Fin 32, rawRowCheck (⟨2400 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2432 :
    ∀ k : Fin 32, rawRowCheck (⟨2432 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2464 :
    ∀ k : Fin 32, rawRowCheck (⟨2464 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2496 :
    ∀ k : Fin 32, rawRowCheck (⟨2496 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2528 :
    ∀ k : Fin 32, rawRowCheck (⟨2528 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2560 :
    ∀ k : Fin 32, rawRowCheck (⟨2560 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2592 :
    ∀ k : Fin 32, rawRowCheck (⟨2592 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2624 :
    ∀ k : Fin 32, rawRowCheck (⟨2624 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2656 :
    ∀ k : Fin 32, rawRowCheck (⟨2656 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2688 :
    ∀ k : Fin 32, rawRowCheck (⟨2688 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2720 :
    ∀ k : Fin 32, rawRowCheck (⟨2720 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2752 :
    ∀ k : Fin 32, rawRowCheck (⟨2752 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2784 :
    ∀ k : Fin 32, rawRowCheck (⟨2784 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2816 :
    ∀ k : Fin 32, rawRowCheck (⟨2816 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2848 :
    ∀ k : Fin 32, rawRowCheck (⟨2848 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2880 :
    ∀ k : Fin 32, rawRowCheck (⟨2880 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2912 :
    ∀ k : Fin 32, rawRowCheck (⟨2912 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2944 :
    ∀ k : Fin 32, rawRowCheck (⟨2944 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_2976 :
    ∀ k : Fin 32, rawRowCheck (⟨2976 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_3008 :
    ∀ k : Fin 32, rawRowCheck (⟨3008 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_3040 :
    ∀ k : Fin 32, rawRowCheck (⟨3040 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_3072 :
    ∀ k : Fin 32, rawRowCheck (⟨3072 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_3104 :
    ∀ k : Fin 32, rawRowCheck (⟨3104 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_3136 :
    ∀ k : Fin 32, rawRowCheck (⟨3136 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_3168 :
    ∀ k : Fin 32, rawRowCheck (⟨3168 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_3200 :
    ∀ k : Fin 32, rawRowCheck (⟨3200 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_3232 :
    ∀ k : Fin 32, rawRowCheck (⟨3232 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

private theorem raw_rows_checked_block_3264 :
    ∀ k : Fin 6, rawRowCheck (⟨3264 + k.val, by omega⟩ : OrderedContextId) := by
  decide +kernel

theorem raw_rows_checked_all (i : OrderedContextId) : rawRowCheck i := by
  by_cases h0 : i.val < 32
  · let k : Fin 32 := ⟨i.val - 0, by omega⟩
    have heq : (⟨0 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0000 k
  by_cases h32 : i.val < 64
  · let k : Fin 32 := ⟨i.val - 32, by omega⟩
    have heq : (⟨32 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0032 k
  by_cases h64 : i.val < 96
  · let k : Fin 32 := ⟨i.val - 64, by omega⟩
    have heq : (⟨64 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0064 k
  by_cases h96 : i.val < 128
  · let k : Fin 32 := ⟨i.val - 96, by omega⟩
    have heq : (⟨96 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0096 k
  by_cases h128 : i.val < 160
  · let k : Fin 32 := ⟨i.val - 128, by omega⟩
    have heq : (⟨128 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0128 k
  by_cases h160 : i.val < 192
  · let k : Fin 32 := ⟨i.val - 160, by omega⟩
    have heq : (⟨160 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0160 k
  by_cases h192 : i.val < 224
  · let k : Fin 32 := ⟨i.val - 192, by omega⟩
    have heq : (⟨192 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0192 k
  by_cases h224 : i.val < 256
  · let k : Fin 32 := ⟨i.val - 224, by omega⟩
    have heq : (⟨224 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0224 k
  by_cases h256 : i.val < 288
  · let k : Fin 32 := ⟨i.val - 256, by omega⟩
    have heq : (⟨256 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0256 k
  by_cases h288 : i.val < 320
  · let k : Fin 32 := ⟨i.val - 288, by omega⟩
    have heq : (⟨288 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0288 k
  by_cases h320 : i.val < 352
  · let k : Fin 32 := ⟨i.val - 320, by omega⟩
    have heq : (⟨320 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0320 k
  by_cases h352 : i.val < 384
  · let k : Fin 32 := ⟨i.val - 352, by omega⟩
    have heq : (⟨352 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0352 k
  by_cases h384 : i.val < 416
  · let k : Fin 32 := ⟨i.val - 384, by omega⟩
    have heq : (⟨384 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0384 k
  by_cases h416 : i.val < 448
  · let k : Fin 32 := ⟨i.val - 416, by omega⟩
    have heq : (⟨416 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0416 k
  by_cases h448 : i.val < 480
  · let k : Fin 32 := ⟨i.val - 448, by omega⟩
    have heq : (⟨448 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0448 k
  by_cases h480 : i.val < 512
  · let k : Fin 32 := ⟨i.val - 480, by omega⟩
    have heq : (⟨480 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0480 k
  by_cases h512 : i.val < 544
  · let k : Fin 32 := ⟨i.val - 512, by omega⟩
    have heq : (⟨512 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0512 k
  by_cases h544 : i.val < 576
  · let k : Fin 32 := ⟨i.val - 544, by omega⟩
    have heq : (⟨544 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0544 k
  by_cases h576 : i.val < 608
  · let k : Fin 32 := ⟨i.val - 576, by omega⟩
    have heq : (⟨576 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0576 k
  by_cases h608 : i.val < 640
  · let k : Fin 32 := ⟨i.val - 608, by omega⟩
    have heq : (⟨608 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0608 k
  by_cases h640 : i.val < 672
  · let k : Fin 32 := ⟨i.val - 640, by omega⟩
    have heq : (⟨640 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0640 k
  by_cases h672 : i.val < 704
  · let k : Fin 32 := ⟨i.val - 672, by omega⟩
    have heq : (⟨672 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0672 k
  by_cases h704 : i.val < 736
  · let k : Fin 32 := ⟨i.val - 704, by omega⟩
    have heq : (⟨704 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0704 k
  by_cases h736 : i.val < 768
  · let k : Fin 32 := ⟨i.val - 736, by omega⟩
    have heq : (⟨736 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0736 k
  by_cases h768 : i.val < 800
  · let k : Fin 32 := ⟨i.val - 768, by omega⟩
    have heq : (⟨768 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0768 k
  by_cases h800 : i.val < 832
  · let k : Fin 32 := ⟨i.val - 800, by omega⟩
    have heq : (⟨800 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0800 k
  by_cases h832 : i.val < 864
  · let k : Fin 32 := ⟨i.val - 832, by omega⟩
    have heq : (⟨832 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0832 k
  by_cases h864 : i.val < 896
  · let k : Fin 32 := ⟨i.val - 864, by omega⟩
    have heq : (⟨864 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0864 k
  by_cases h896 : i.val < 928
  · let k : Fin 32 := ⟨i.val - 896, by omega⟩
    have heq : (⟨896 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0896 k
  by_cases h928 : i.val < 960
  · let k : Fin 32 := ⟨i.val - 928, by omega⟩
    have heq : (⟨928 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0928 k
  by_cases h960 : i.val < 992
  · let k : Fin 32 := ⟨i.val - 960, by omega⟩
    have heq : (⟨960 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0960 k
  by_cases h992 : i.val < 1024
  · let k : Fin 32 := ⟨i.val - 992, by omega⟩
    have heq : (⟨992 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_0992 k
  by_cases h1024 : i.val < 1056
  · let k : Fin 32 := ⟨i.val - 1024, by omega⟩
    have heq : (⟨1024 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1024 k
  by_cases h1056 : i.val < 1088
  · let k : Fin 32 := ⟨i.val - 1056, by omega⟩
    have heq : (⟨1056 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1056 k
  by_cases h1088 : i.val < 1120
  · let k : Fin 32 := ⟨i.val - 1088, by omega⟩
    have heq : (⟨1088 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1088 k
  by_cases h1120 : i.val < 1152
  · let k : Fin 32 := ⟨i.val - 1120, by omega⟩
    have heq : (⟨1120 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1120 k
  by_cases h1152 : i.val < 1184
  · let k : Fin 32 := ⟨i.val - 1152, by omega⟩
    have heq : (⟨1152 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1152 k
  by_cases h1184 : i.val < 1216
  · let k : Fin 32 := ⟨i.val - 1184, by omega⟩
    have heq : (⟨1184 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1184 k
  by_cases h1216 : i.val < 1248
  · let k : Fin 32 := ⟨i.val - 1216, by omega⟩
    have heq : (⟨1216 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1216 k
  by_cases h1248 : i.val < 1280
  · let k : Fin 32 := ⟨i.val - 1248, by omega⟩
    have heq : (⟨1248 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1248 k
  by_cases h1280 : i.val < 1312
  · let k : Fin 32 := ⟨i.val - 1280, by omega⟩
    have heq : (⟨1280 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1280 k
  by_cases h1312 : i.val < 1344
  · let k : Fin 32 := ⟨i.val - 1312, by omega⟩
    have heq : (⟨1312 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1312 k
  by_cases h1344 : i.val < 1376
  · let k : Fin 32 := ⟨i.val - 1344, by omega⟩
    have heq : (⟨1344 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1344 k
  by_cases h1376 : i.val < 1408
  · let k : Fin 32 := ⟨i.val - 1376, by omega⟩
    have heq : (⟨1376 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1376 k
  by_cases h1408 : i.val < 1440
  · let k : Fin 32 := ⟨i.val - 1408, by omega⟩
    have heq : (⟨1408 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1408 k
  by_cases h1440 : i.val < 1472
  · let k : Fin 32 := ⟨i.val - 1440, by omega⟩
    have heq : (⟨1440 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1440 k
  by_cases h1472 : i.val < 1504
  · let k : Fin 32 := ⟨i.val - 1472, by omega⟩
    have heq : (⟨1472 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1472 k
  by_cases h1504 : i.val < 1536
  · let k : Fin 32 := ⟨i.val - 1504, by omega⟩
    have heq : (⟨1504 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1504 k
  by_cases h1536 : i.val < 1568
  · let k : Fin 32 := ⟨i.val - 1536, by omega⟩
    have heq : (⟨1536 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1536 k
  by_cases h1568 : i.val < 1600
  · let k : Fin 32 := ⟨i.val - 1568, by omega⟩
    have heq : (⟨1568 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1568 k
  by_cases h1600 : i.val < 1632
  · let k : Fin 32 := ⟨i.val - 1600, by omega⟩
    have heq : (⟨1600 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1600 k
  by_cases h1632 : i.val < 1664
  · let k : Fin 32 := ⟨i.val - 1632, by omega⟩
    have heq : (⟨1632 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1632 k
  by_cases h1664 : i.val < 1696
  · let k : Fin 32 := ⟨i.val - 1664, by omega⟩
    have heq : (⟨1664 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1664 k
  by_cases h1696 : i.val < 1728
  · let k : Fin 32 := ⟨i.val - 1696, by omega⟩
    have heq : (⟨1696 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1696 k
  by_cases h1728 : i.val < 1760
  · let k : Fin 32 := ⟨i.val - 1728, by omega⟩
    have heq : (⟨1728 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1728 k
  by_cases h1760 : i.val < 1792
  · let k : Fin 32 := ⟨i.val - 1760, by omega⟩
    have heq : (⟨1760 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1760 k
  by_cases h1792 : i.val < 1824
  · let k : Fin 32 := ⟨i.val - 1792, by omega⟩
    have heq : (⟨1792 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1792 k
  by_cases h1824 : i.val < 1856
  · let k : Fin 32 := ⟨i.val - 1824, by omega⟩
    have heq : (⟨1824 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1824 k
  by_cases h1856 : i.val < 1888
  · let k : Fin 32 := ⟨i.val - 1856, by omega⟩
    have heq : (⟨1856 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1856 k
  by_cases h1888 : i.val < 1920
  · let k : Fin 32 := ⟨i.val - 1888, by omega⟩
    have heq : (⟨1888 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1888 k
  by_cases h1920 : i.val < 1952
  · let k : Fin 32 := ⟨i.val - 1920, by omega⟩
    have heq : (⟨1920 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1920 k
  by_cases h1952 : i.val < 1984
  · let k : Fin 32 := ⟨i.val - 1952, by omega⟩
    have heq : (⟨1952 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1952 k
  by_cases h1984 : i.val < 2016
  · let k : Fin 32 := ⟨i.val - 1984, by omega⟩
    have heq : (⟨1984 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_1984 k
  by_cases h2016 : i.val < 2048
  · let k : Fin 32 := ⟨i.val - 2016, by omega⟩
    have heq : (⟨2016 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2016 k
  by_cases h2048 : i.val < 2080
  · let k : Fin 32 := ⟨i.val - 2048, by omega⟩
    have heq : (⟨2048 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2048 k
  by_cases h2080 : i.val < 2112
  · let k : Fin 32 := ⟨i.val - 2080, by omega⟩
    have heq : (⟨2080 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2080 k
  by_cases h2112 : i.val < 2144
  · let k : Fin 32 := ⟨i.val - 2112, by omega⟩
    have heq : (⟨2112 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2112 k
  by_cases h2144 : i.val < 2176
  · let k : Fin 32 := ⟨i.val - 2144, by omega⟩
    have heq : (⟨2144 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2144 k
  by_cases h2176 : i.val < 2208
  · let k : Fin 32 := ⟨i.val - 2176, by omega⟩
    have heq : (⟨2176 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2176 k
  by_cases h2208 : i.val < 2240
  · let k : Fin 32 := ⟨i.val - 2208, by omega⟩
    have heq : (⟨2208 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2208 k
  by_cases h2240 : i.val < 2272
  · let k : Fin 32 := ⟨i.val - 2240, by omega⟩
    have heq : (⟨2240 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2240 k
  by_cases h2272 : i.val < 2304
  · let k : Fin 32 := ⟨i.val - 2272, by omega⟩
    have heq : (⟨2272 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2272 k
  by_cases h2304 : i.val < 2336
  · let k : Fin 32 := ⟨i.val - 2304, by omega⟩
    have heq : (⟨2304 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2304 k
  by_cases h2336 : i.val < 2368
  · let k : Fin 32 := ⟨i.val - 2336, by omega⟩
    have heq : (⟨2336 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2336 k
  by_cases h2368 : i.val < 2400
  · let k : Fin 32 := ⟨i.val - 2368, by omega⟩
    have heq : (⟨2368 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2368 k
  by_cases h2400 : i.val < 2432
  · let k : Fin 32 := ⟨i.val - 2400, by omega⟩
    have heq : (⟨2400 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2400 k
  by_cases h2432 : i.val < 2464
  · let k : Fin 32 := ⟨i.val - 2432, by omega⟩
    have heq : (⟨2432 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2432 k
  by_cases h2464 : i.val < 2496
  · let k : Fin 32 := ⟨i.val - 2464, by omega⟩
    have heq : (⟨2464 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2464 k
  by_cases h2496 : i.val < 2528
  · let k : Fin 32 := ⟨i.val - 2496, by omega⟩
    have heq : (⟨2496 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2496 k
  by_cases h2528 : i.val < 2560
  · let k : Fin 32 := ⟨i.val - 2528, by omega⟩
    have heq : (⟨2528 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2528 k
  by_cases h2560 : i.val < 2592
  · let k : Fin 32 := ⟨i.val - 2560, by omega⟩
    have heq : (⟨2560 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2560 k
  by_cases h2592 : i.val < 2624
  · let k : Fin 32 := ⟨i.val - 2592, by omega⟩
    have heq : (⟨2592 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2592 k
  by_cases h2624 : i.val < 2656
  · let k : Fin 32 := ⟨i.val - 2624, by omega⟩
    have heq : (⟨2624 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2624 k
  by_cases h2656 : i.val < 2688
  · let k : Fin 32 := ⟨i.val - 2656, by omega⟩
    have heq : (⟨2656 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2656 k
  by_cases h2688 : i.val < 2720
  · let k : Fin 32 := ⟨i.val - 2688, by omega⟩
    have heq : (⟨2688 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2688 k
  by_cases h2720 : i.val < 2752
  · let k : Fin 32 := ⟨i.val - 2720, by omega⟩
    have heq : (⟨2720 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2720 k
  by_cases h2752 : i.val < 2784
  · let k : Fin 32 := ⟨i.val - 2752, by omega⟩
    have heq : (⟨2752 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2752 k
  by_cases h2784 : i.val < 2816
  · let k : Fin 32 := ⟨i.val - 2784, by omega⟩
    have heq : (⟨2784 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2784 k
  by_cases h2816 : i.val < 2848
  · let k : Fin 32 := ⟨i.val - 2816, by omega⟩
    have heq : (⟨2816 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2816 k
  by_cases h2848 : i.val < 2880
  · let k : Fin 32 := ⟨i.val - 2848, by omega⟩
    have heq : (⟨2848 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2848 k
  by_cases h2880 : i.val < 2912
  · let k : Fin 32 := ⟨i.val - 2880, by omega⟩
    have heq : (⟨2880 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2880 k
  by_cases h2912 : i.val < 2944
  · let k : Fin 32 := ⟨i.val - 2912, by omega⟩
    have heq : (⟨2912 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2912 k
  by_cases h2944 : i.val < 2976
  · let k : Fin 32 := ⟨i.val - 2944, by omega⟩
    have heq : (⟨2944 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2944 k
  by_cases h2976 : i.val < 3008
  · let k : Fin 32 := ⟨i.val - 2976, by omega⟩
    have heq : (⟨2976 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_2976 k
  by_cases h3008 : i.val < 3040
  · let k : Fin 32 := ⟨i.val - 3008, by omega⟩
    have heq : (⟨3008 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_3008 k
  by_cases h3040 : i.val < 3072
  · let k : Fin 32 := ⟨i.val - 3040, by omega⟩
    have heq : (⟨3040 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_3040 k
  by_cases h3072 : i.val < 3104
  · let k : Fin 32 := ⟨i.val - 3072, by omega⟩
    have heq : (⟨3072 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_3072 k
  by_cases h3104 : i.val < 3136
  · let k : Fin 32 := ⟨i.val - 3104, by omega⟩
    have heq : (⟨3104 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_3104 k
  by_cases h3136 : i.val < 3168
  · let k : Fin 32 := ⟨i.val - 3136, by omega⟩
    have heq : (⟨3136 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_3136 k
  by_cases h3168 : i.val < 3200
  · let k : Fin 32 := ⟨i.val - 3168, by omega⟩
    have heq : (⟨3168 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_3168 k
  by_cases h3200 : i.val < 3232
  · let k : Fin 32 := ⟨i.val - 3200, by omega⟩
    have heq : (⟨3200 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_3200 k
  by_cases h3232 : i.val < 3264
  · let k : Fin 32 := ⟨i.val - 3232, by omega⟩
    have heq : (⟨3232 + k.val, by omega⟩ : OrderedContextId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using raw_rows_checked_block_3232 k
  let k : Fin 6 := ⟨i.val - 3264, by omega⟩
  have heq : (⟨3264 + k.val, by omega⟩ : OrderedContextId) = i := by
    apply Fin.ext
    dsimp [k]
    omega
  simpa only [heq] using raw_rows_checked_block_3264 k

theorem saturated_next (i : OrderedContextId) (a : Bool)
    (hi : saturated i) : saturated (orderedContextNext i a) :=
  (raw_rows_checked_all i).1 a hi

theorem cutGuard_has_cutId (i : OrderedContextId) (hi : cutGuard i) :
    ∃ k : CutId, cutRow k = i := by
  have hc := (raw_rows_checked_all i).2.1
  unfold cutLookupCheck at hc
  cases hlookup : cutLookup i with
  | none => simp only [hlookup] at hc; exact (hc hi).elim
  | some k => simp only [hlookup] at hc; exact ⟨k, hc.2⟩

theorem outputGuard_has_outputId (i : OrderedContextId) (c : Fin 4)
    (hi : outputGuard i c) :
    ∃ o : OutputId, outputRow o = i ∧ outputColour o = c := by
  have hc := (raw_rows_checked_all i).2.2 c
  unfold outputLookupCheck at hc
  cases hlookup : outputLookup i c with
  | none => simp only [hlookup] at hc; exact (hc hi).elim
  | some o => simp only [hlookup] at hc; exact ⟨o, hc.2⟩

def rawRead (w : List Bool) : OrderedContextId :=
  w.foldl orderedContextNext orderedInitialContextId

/-- The 256 literal length-eight input words, recomputed with real GI steps. -/
theorem saturated_eight_bits : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool,
    saturated (rawRead [a0,a1,a2,a3,a4,a5,a6,a7]) := by
  decide +kernel

theorem saturated_length_eight (w : List Bool) (h : w.length = 8) :
    saturated (rawRead w) := by
  cases w with
  | nil => simp at h
  | cons a0 w =>
    cases w with
    | nil => simp at h
    | cons a1 w =>
      cases w with
      | nil => simp at h
      | cons a2 w =>
        cases w with
        | nil => simp at h
        | cons a3 w =>
          cases w with
          | nil => simp at h
          | cons a4 w =>
            cases w with
            | nil => simp at h
            | cons a5 w =>
              cases w with
              | nil => simp at h
              | cons a6 w =>
                cases w with
                | nil => simp at h
                | cons a7 w =>
                  have hw : w = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
                  subst w
                  exact saturated_eight_bits a0 a1 a2 a3 a4 a5 a6 a7

theorem saturated_fold (w : List Bool) (i : OrderedContextId)
    (hi : saturated i) : saturated (w.foldl orderedContextNext i) := by
  induction w generalizing i with
  | nil => exact hi
  | cons a w ih =>
      exact ih (orderedContextNext i a) (saturated_next i a hi)

/-- Unbounded-history entrance and two-bit closure, not a representative bound. -/
theorem saturated_of_length_ge_eight (w : List Bool) (h : 8 ≤ w.length) :
    saturated (rawRead w) := by
  have hlen : (w.take 8).length = 8 := by
    rw [List.length_take]
    omega
  have hhead := saturated_length_eight (w.take 8) hlen
  have hwhole := saturated_fold (w.drop 8) (rawRead (w.take 8)) hhead
  simpa only [rawRead, ← List.foldl_append, List.take_append_drop] using hwhole

private theorem output_frames_checked_block_0000 :
    ∀ k : Fin 8, outputFrameCheck (⟨0 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0008 :
    ∀ k : Fin 8, outputFrameCheck (⟨8 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0016 :
    ∀ k : Fin 8, outputFrameCheck (⟨16 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0024 :
    ∀ k : Fin 8, outputFrameCheck (⟨24 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0032 :
    ∀ k : Fin 8, outputFrameCheck (⟨32 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0040 :
    ∀ k : Fin 8, outputFrameCheck (⟨40 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0048 :
    ∀ k : Fin 8, outputFrameCheck (⟨48 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0056 :
    ∀ k : Fin 8, outputFrameCheck (⟨56 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0064 :
    ∀ k : Fin 8, outputFrameCheck (⟨64 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0072 :
    ∀ k : Fin 8, outputFrameCheck (⟨72 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0080 :
    ∀ k : Fin 8, outputFrameCheck (⟨80 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0088 :
    ∀ k : Fin 8, outputFrameCheck (⟨88 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0096 :
    ∀ k : Fin 8, outputFrameCheck (⟨96 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0104 :
    ∀ k : Fin 8, outputFrameCheck (⟨104 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0112 :
    ∀ k : Fin 8, outputFrameCheck (⟨112 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0120 :
    ∀ k : Fin 8, outputFrameCheck (⟨120 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0128 :
    ∀ k : Fin 8, outputFrameCheck (⟨128 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0136 :
    ∀ k : Fin 8, outputFrameCheck (⟨136 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0144 :
    ∀ k : Fin 8, outputFrameCheck (⟨144 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0152 :
    ∀ k : Fin 8, outputFrameCheck (⟨152 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0160 :
    ∀ k : Fin 8, outputFrameCheck (⟨160 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0168 :
    ∀ k : Fin 8, outputFrameCheck (⟨168 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0176 :
    ∀ k : Fin 8, outputFrameCheck (⟨176 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0184 :
    ∀ k : Fin 8, outputFrameCheck (⟨184 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0192 :
    ∀ k : Fin 8, outputFrameCheck (⟨192 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0200 :
    ∀ k : Fin 8, outputFrameCheck (⟨200 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0208 :
    ∀ k : Fin 8, outputFrameCheck (⟨208 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0216 :
    ∀ k : Fin 8, outputFrameCheck (⟨216 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0224 :
    ∀ k : Fin 8, outputFrameCheck (⟨224 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0232 :
    ∀ k : Fin 8, outputFrameCheck (⟨232 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0240 :
    ∀ k : Fin 8, outputFrameCheck (⟨240 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0248 :
    ∀ k : Fin 8, outputFrameCheck (⟨248 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0256 :
    ∀ k : Fin 8, outputFrameCheck (⟨256 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0264 :
    ∀ k : Fin 8, outputFrameCheck (⟨264 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0272 :
    ∀ k : Fin 8, outputFrameCheck (⟨272 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0280 :
    ∀ k : Fin 8, outputFrameCheck (⟨280 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0288 :
    ∀ k : Fin 8, outputFrameCheck (⟨288 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0296 :
    ∀ k : Fin 8, outputFrameCheck (⟨296 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0304 :
    ∀ k : Fin 8, outputFrameCheck (⟨304 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0312 :
    ∀ k : Fin 8, outputFrameCheck (⟨312 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0320 :
    ∀ k : Fin 8, outputFrameCheck (⟨320 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0328 :
    ∀ k : Fin 8, outputFrameCheck (⟨328 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0336 :
    ∀ k : Fin 8, outputFrameCheck (⟨336 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0344 :
    ∀ k : Fin 8, outputFrameCheck (⟨344 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0352 :
    ∀ k : Fin 8, outputFrameCheck (⟨352 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0360 :
    ∀ k : Fin 8, outputFrameCheck (⟨360 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0368 :
    ∀ k : Fin 8, outputFrameCheck (⟨368 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0376 :
    ∀ k : Fin 8, outputFrameCheck (⟨376 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0384 :
    ∀ k : Fin 8, outputFrameCheck (⟨384 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0392 :
    ∀ k : Fin 8, outputFrameCheck (⟨392 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0400 :
    ∀ k : Fin 8, outputFrameCheck (⟨400 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0408 :
    ∀ k : Fin 8, outputFrameCheck (⟨408 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0416 :
    ∀ k : Fin 8, outputFrameCheck (⟨416 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0424 :
    ∀ k : Fin 8, outputFrameCheck (⟨424 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0432 :
    ∀ k : Fin 8, outputFrameCheck (⟨432 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0440 :
    ∀ k : Fin 8, outputFrameCheck (⟨440 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0448 :
    ∀ k : Fin 8, outputFrameCheck (⟨448 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0456 :
    ∀ k : Fin 8, outputFrameCheck (⟨456 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0464 :
    ∀ k : Fin 8, outputFrameCheck (⟨464 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0472 :
    ∀ k : Fin 8, outputFrameCheck (⟨472 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0480 :
    ∀ k : Fin 8, outputFrameCheck (⟨480 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0488 :
    ∀ k : Fin 8, outputFrameCheck (⟨488 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0496 :
    ∀ k : Fin 8, outputFrameCheck (⟨496 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0504 :
    ∀ k : Fin 8, outputFrameCheck (⟨504 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0512 :
    ∀ k : Fin 8, outputFrameCheck (⟨512 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0520 :
    ∀ k : Fin 8, outputFrameCheck (⟨520 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0528 :
    ∀ k : Fin 8, outputFrameCheck (⟨528 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0536 :
    ∀ k : Fin 8, outputFrameCheck (⟨536 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0544 :
    ∀ k : Fin 8, outputFrameCheck (⟨544 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0552 :
    ∀ k : Fin 8, outputFrameCheck (⟨552 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0560 :
    ∀ k : Fin 8, outputFrameCheck (⟨560 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0568 :
    ∀ k : Fin 8, outputFrameCheck (⟨568 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0576 :
    ∀ k : Fin 8, outputFrameCheck (⟨576 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0584 :
    ∀ k : Fin 8, outputFrameCheck (⟨584 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0592 :
    ∀ k : Fin 8, outputFrameCheck (⟨592 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0600 :
    ∀ k : Fin 8, outputFrameCheck (⟨600 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0608 :
    ∀ k : Fin 8, outputFrameCheck (⟨608 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0616 :
    ∀ k : Fin 8, outputFrameCheck (⟨616 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0624 :
    ∀ k : Fin 8, outputFrameCheck (⟨624 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0632 :
    ∀ k : Fin 8, outputFrameCheck (⟨632 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0640 :
    ∀ k : Fin 8, outputFrameCheck (⟨640 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0648 :
    ∀ k : Fin 8, outputFrameCheck (⟨648 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0656 :
    ∀ k : Fin 8, outputFrameCheck (⟨656 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0664 :
    ∀ k : Fin 8, outputFrameCheck (⟨664 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0672 :
    ∀ k : Fin 8, outputFrameCheck (⟨672 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0680 :
    ∀ k : Fin 8, outputFrameCheck (⟨680 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0688 :
    ∀ k : Fin 8, outputFrameCheck (⟨688 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0696 :
    ∀ k : Fin 8, outputFrameCheck (⟨696 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0704 :
    ∀ k : Fin 8, outputFrameCheck (⟨704 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0712 :
    ∀ k : Fin 8, outputFrameCheck (⟨712 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0720 :
    ∀ k : Fin 8, outputFrameCheck (⟨720 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0728 :
    ∀ k : Fin 8, outputFrameCheck (⟨728 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0736 :
    ∀ k : Fin 8, outputFrameCheck (⟨736 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0744 :
    ∀ k : Fin 8, outputFrameCheck (⟨744 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0752 :
    ∀ k : Fin 8, outputFrameCheck (⟨752 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0760 :
    ∀ k : Fin 8, outputFrameCheck (⟨760 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0768 :
    ∀ k : Fin 8, outputFrameCheck (⟨768 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0776 :
    ∀ k : Fin 8, outputFrameCheck (⟨776 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0784 :
    ∀ k : Fin 8, outputFrameCheck (⟨784 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0792 :
    ∀ k : Fin 8, outputFrameCheck (⟨792 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0800 :
    ∀ k : Fin 8, outputFrameCheck (⟨800 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0808 :
    ∀ k : Fin 8, outputFrameCheck (⟨808 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0816 :
    ∀ k : Fin 8, outputFrameCheck (⟨816 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0824 :
    ∀ k : Fin 8, outputFrameCheck (⟨824 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0832 :
    ∀ k : Fin 8, outputFrameCheck (⟨832 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0840 :
    ∀ k : Fin 8, outputFrameCheck (⟨840 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0848 :
    ∀ k : Fin 8, outputFrameCheck (⟨848 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0856 :
    ∀ k : Fin 8, outputFrameCheck (⟨856 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0864 :
    ∀ k : Fin 8, outputFrameCheck (⟨864 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0872 :
    ∀ k : Fin 8, outputFrameCheck (⟨872 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0880 :
    ∀ k : Fin 8, outputFrameCheck (⟨880 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0888 :
    ∀ k : Fin 8, outputFrameCheck (⟨888 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0896 :
    ∀ k : Fin 8, outputFrameCheck (⟨896 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0904 :
    ∀ k : Fin 8, outputFrameCheck (⟨904 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0912 :
    ∀ k : Fin 8, outputFrameCheck (⟨912 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0920 :
    ∀ k : Fin 8, outputFrameCheck (⟨920 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0928 :
    ∀ k : Fin 8, outputFrameCheck (⟨928 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0936 :
    ∀ k : Fin 8, outputFrameCheck (⟨936 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0944 :
    ∀ k : Fin 8, outputFrameCheck (⟨944 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0952 :
    ∀ k : Fin 8, outputFrameCheck (⟨952 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0960 :
    ∀ k : Fin 8, outputFrameCheck (⟨960 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0968 :
    ∀ k : Fin 8, outputFrameCheck (⟨968 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0976 :
    ∀ k : Fin 8, outputFrameCheck (⟨976 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0984 :
    ∀ k : Fin 8, outputFrameCheck (⟨984 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_0992 :
    ∀ k : Fin 8, outputFrameCheck (⟨992 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1000 :
    ∀ k : Fin 8, outputFrameCheck (⟨1000 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1008 :
    ∀ k : Fin 8, outputFrameCheck (⟨1008 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1016 :
    ∀ k : Fin 8, outputFrameCheck (⟨1016 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1024 :
    ∀ k : Fin 8, outputFrameCheck (⟨1024 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1032 :
    ∀ k : Fin 8, outputFrameCheck (⟨1032 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1040 :
    ∀ k : Fin 8, outputFrameCheck (⟨1040 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1048 :
    ∀ k : Fin 8, outputFrameCheck (⟨1048 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1056 :
    ∀ k : Fin 8, outputFrameCheck (⟨1056 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1064 :
    ∀ k : Fin 8, outputFrameCheck (⟨1064 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1072 :
    ∀ k : Fin 8, outputFrameCheck (⟨1072 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1080 :
    ∀ k : Fin 8, outputFrameCheck (⟨1080 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1088 :
    ∀ k : Fin 8, outputFrameCheck (⟨1088 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1096 :
    ∀ k : Fin 8, outputFrameCheck (⟨1096 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1104 :
    ∀ k : Fin 8, outputFrameCheck (⟨1104 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

private theorem output_frames_checked_block_1112 :
    ∀ k : Fin 4, outputFrameCheck (⟨1112 + k.val, by omega⟩ : OutputId) := by
  decide +kernel

theorem output_frames_checked_all (i : OutputId) : outputFrameCheck i := by
  by_cases h0 : i.val < 8
  · let k : Fin 8 := ⟨i.val - 0, by omega⟩
    have heq : (⟨0 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0000 k
  by_cases h8 : i.val < 16
  · let k : Fin 8 := ⟨i.val - 8, by omega⟩
    have heq : (⟨8 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0008 k
  by_cases h16 : i.val < 24
  · let k : Fin 8 := ⟨i.val - 16, by omega⟩
    have heq : (⟨16 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0016 k
  by_cases h24 : i.val < 32
  · let k : Fin 8 := ⟨i.val - 24, by omega⟩
    have heq : (⟨24 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0024 k
  by_cases h32 : i.val < 40
  · let k : Fin 8 := ⟨i.val - 32, by omega⟩
    have heq : (⟨32 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0032 k
  by_cases h40 : i.val < 48
  · let k : Fin 8 := ⟨i.val - 40, by omega⟩
    have heq : (⟨40 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0040 k
  by_cases h48 : i.val < 56
  · let k : Fin 8 := ⟨i.val - 48, by omega⟩
    have heq : (⟨48 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0048 k
  by_cases h56 : i.val < 64
  · let k : Fin 8 := ⟨i.val - 56, by omega⟩
    have heq : (⟨56 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0056 k
  by_cases h64 : i.val < 72
  · let k : Fin 8 := ⟨i.val - 64, by omega⟩
    have heq : (⟨64 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0064 k
  by_cases h72 : i.val < 80
  · let k : Fin 8 := ⟨i.val - 72, by omega⟩
    have heq : (⟨72 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0072 k
  by_cases h80 : i.val < 88
  · let k : Fin 8 := ⟨i.val - 80, by omega⟩
    have heq : (⟨80 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0080 k
  by_cases h88 : i.val < 96
  · let k : Fin 8 := ⟨i.val - 88, by omega⟩
    have heq : (⟨88 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0088 k
  by_cases h96 : i.val < 104
  · let k : Fin 8 := ⟨i.val - 96, by omega⟩
    have heq : (⟨96 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0096 k
  by_cases h104 : i.val < 112
  · let k : Fin 8 := ⟨i.val - 104, by omega⟩
    have heq : (⟨104 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0104 k
  by_cases h112 : i.val < 120
  · let k : Fin 8 := ⟨i.val - 112, by omega⟩
    have heq : (⟨112 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0112 k
  by_cases h120 : i.val < 128
  · let k : Fin 8 := ⟨i.val - 120, by omega⟩
    have heq : (⟨120 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0120 k
  by_cases h128 : i.val < 136
  · let k : Fin 8 := ⟨i.val - 128, by omega⟩
    have heq : (⟨128 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0128 k
  by_cases h136 : i.val < 144
  · let k : Fin 8 := ⟨i.val - 136, by omega⟩
    have heq : (⟨136 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0136 k
  by_cases h144 : i.val < 152
  · let k : Fin 8 := ⟨i.val - 144, by omega⟩
    have heq : (⟨144 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0144 k
  by_cases h152 : i.val < 160
  · let k : Fin 8 := ⟨i.val - 152, by omega⟩
    have heq : (⟨152 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0152 k
  by_cases h160 : i.val < 168
  · let k : Fin 8 := ⟨i.val - 160, by omega⟩
    have heq : (⟨160 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0160 k
  by_cases h168 : i.val < 176
  · let k : Fin 8 := ⟨i.val - 168, by omega⟩
    have heq : (⟨168 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0168 k
  by_cases h176 : i.val < 184
  · let k : Fin 8 := ⟨i.val - 176, by omega⟩
    have heq : (⟨176 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0176 k
  by_cases h184 : i.val < 192
  · let k : Fin 8 := ⟨i.val - 184, by omega⟩
    have heq : (⟨184 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0184 k
  by_cases h192 : i.val < 200
  · let k : Fin 8 := ⟨i.val - 192, by omega⟩
    have heq : (⟨192 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0192 k
  by_cases h200 : i.val < 208
  · let k : Fin 8 := ⟨i.val - 200, by omega⟩
    have heq : (⟨200 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0200 k
  by_cases h208 : i.val < 216
  · let k : Fin 8 := ⟨i.val - 208, by omega⟩
    have heq : (⟨208 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0208 k
  by_cases h216 : i.val < 224
  · let k : Fin 8 := ⟨i.val - 216, by omega⟩
    have heq : (⟨216 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0216 k
  by_cases h224 : i.val < 232
  · let k : Fin 8 := ⟨i.val - 224, by omega⟩
    have heq : (⟨224 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0224 k
  by_cases h232 : i.val < 240
  · let k : Fin 8 := ⟨i.val - 232, by omega⟩
    have heq : (⟨232 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0232 k
  by_cases h240 : i.val < 248
  · let k : Fin 8 := ⟨i.val - 240, by omega⟩
    have heq : (⟨240 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0240 k
  by_cases h248 : i.val < 256
  · let k : Fin 8 := ⟨i.val - 248, by omega⟩
    have heq : (⟨248 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0248 k
  by_cases h256 : i.val < 264
  · let k : Fin 8 := ⟨i.val - 256, by omega⟩
    have heq : (⟨256 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0256 k
  by_cases h264 : i.val < 272
  · let k : Fin 8 := ⟨i.val - 264, by omega⟩
    have heq : (⟨264 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0264 k
  by_cases h272 : i.val < 280
  · let k : Fin 8 := ⟨i.val - 272, by omega⟩
    have heq : (⟨272 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0272 k
  by_cases h280 : i.val < 288
  · let k : Fin 8 := ⟨i.val - 280, by omega⟩
    have heq : (⟨280 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0280 k
  by_cases h288 : i.val < 296
  · let k : Fin 8 := ⟨i.val - 288, by omega⟩
    have heq : (⟨288 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0288 k
  by_cases h296 : i.val < 304
  · let k : Fin 8 := ⟨i.val - 296, by omega⟩
    have heq : (⟨296 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0296 k
  by_cases h304 : i.val < 312
  · let k : Fin 8 := ⟨i.val - 304, by omega⟩
    have heq : (⟨304 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0304 k
  by_cases h312 : i.val < 320
  · let k : Fin 8 := ⟨i.val - 312, by omega⟩
    have heq : (⟨312 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0312 k
  by_cases h320 : i.val < 328
  · let k : Fin 8 := ⟨i.val - 320, by omega⟩
    have heq : (⟨320 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0320 k
  by_cases h328 : i.val < 336
  · let k : Fin 8 := ⟨i.val - 328, by omega⟩
    have heq : (⟨328 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0328 k
  by_cases h336 : i.val < 344
  · let k : Fin 8 := ⟨i.val - 336, by omega⟩
    have heq : (⟨336 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0336 k
  by_cases h344 : i.val < 352
  · let k : Fin 8 := ⟨i.val - 344, by omega⟩
    have heq : (⟨344 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0344 k
  by_cases h352 : i.val < 360
  · let k : Fin 8 := ⟨i.val - 352, by omega⟩
    have heq : (⟨352 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0352 k
  by_cases h360 : i.val < 368
  · let k : Fin 8 := ⟨i.val - 360, by omega⟩
    have heq : (⟨360 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0360 k
  by_cases h368 : i.val < 376
  · let k : Fin 8 := ⟨i.val - 368, by omega⟩
    have heq : (⟨368 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0368 k
  by_cases h376 : i.val < 384
  · let k : Fin 8 := ⟨i.val - 376, by omega⟩
    have heq : (⟨376 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0376 k
  by_cases h384 : i.val < 392
  · let k : Fin 8 := ⟨i.val - 384, by omega⟩
    have heq : (⟨384 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0384 k
  by_cases h392 : i.val < 400
  · let k : Fin 8 := ⟨i.val - 392, by omega⟩
    have heq : (⟨392 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0392 k
  by_cases h400 : i.val < 408
  · let k : Fin 8 := ⟨i.val - 400, by omega⟩
    have heq : (⟨400 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0400 k
  by_cases h408 : i.val < 416
  · let k : Fin 8 := ⟨i.val - 408, by omega⟩
    have heq : (⟨408 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0408 k
  by_cases h416 : i.val < 424
  · let k : Fin 8 := ⟨i.val - 416, by omega⟩
    have heq : (⟨416 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0416 k
  by_cases h424 : i.val < 432
  · let k : Fin 8 := ⟨i.val - 424, by omega⟩
    have heq : (⟨424 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0424 k
  by_cases h432 : i.val < 440
  · let k : Fin 8 := ⟨i.val - 432, by omega⟩
    have heq : (⟨432 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0432 k
  by_cases h440 : i.val < 448
  · let k : Fin 8 := ⟨i.val - 440, by omega⟩
    have heq : (⟨440 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0440 k
  by_cases h448 : i.val < 456
  · let k : Fin 8 := ⟨i.val - 448, by omega⟩
    have heq : (⟨448 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0448 k
  by_cases h456 : i.val < 464
  · let k : Fin 8 := ⟨i.val - 456, by omega⟩
    have heq : (⟨456 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0456 k
  by_cases h464 : i.val < 472
  · let k : Fin 8 := ⟨i.val - 464, by omega⟩
    have heq : (⟨464 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0464 k
  by_cases h472 : i.val < 480
  · let k : Fin 8 := ⟨i.val - 472, by omega⟩
    have heq : (⟨472 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0472 k
  by_cases h480 : i.val < 488
  · let k : Fin 8 := ⟨i.val - 480, by omega⟩
    have heq : (⟨480 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0480 k
  by_cases h488 : i.val < 496
  · let k : Fin 8 := ⟨i.val - 488, by omega⟩
    have heq : (⟨488 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0488 k
  by_cases h496 : i.val < 504
  · let k : Fin 8 := ⟨i.val - 496, by omega⟩
    have heq : (⟨496 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0496 k
  by_cases h504 : i.val < 512
  · let k : Fin 8 := ⟨i.val - 504, by omega⟩
    have heq : (⟨504 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0504 k
  by_cases h512 : i.val < 520
  · let k : Fin 8 := ⟨i.val - 512, by omega⟩
    have heq : (⟨512 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0512 k
  by_cases h520 : i.val < 528
  · let k : Fin 8 := ⟨i.val - 520, by omega⟩
    have heq : (⟨520 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0520 k
  by_cases h528 : i.val < 536
  · let k : Fin 8 := ⟨i.val - 528, by omega⟩
    have heq : (⟨528 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0528 k
  by_cases h536 : i.val < 544
  · let k : Fin 8 := ⟨i.val - 536, by omega⟩
    have heq : (⟨536 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0536 k
  by_cases h544 : i.val < 552
  · let k : Fin 8 := ⟨i.val - 544, by omega⟩
    have heq : (⟨544 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0544 k
  by_cases h552 : i.val < 560
  · let k : Fin 8 := ⟨i.val - 552, by omega⟩
    have heq : (⟨552 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0552 k
  by_cases h560 : i.val < 568
  · let k : Fin 8 := ⟨i.val - 560, by omega⟩
    have heq : (⟨560 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0560 k
  by_cases h568 : i.val < 576
  · let k : Fin 8 := ⟨i.val - 568, by omega⟩
    have heq : (⟨568 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0568 k
  by_cases h576 : i.val < 584
  · let k : Fin 8 := ⟨i.val - 576, by omega⟩
    have heq : (⟨576 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0576 k
  by_cases h584 : i.val < 592
  · let k : Fin 8 := ⟨i.val - 584, by omega⟩
    have heq : (⟨584 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0584 k
  by_cases h592 : i.val < 600
  · let k : Fin 8 := ⟨i.val - 592, by omega⟩
    have heq : (⟨592 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0592 k
  by_cases h600 : i.val < 608
  · let k : Fin 8 := ⟨i.val - 600, by omega⟩
    have heq : (⟨600 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0600 k
  by_cases h608 : i.val < 616
  · let k : Fin 8 := ⟨i.val - 608, by omega⟩
    have heq : (⟨608 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0608 k
  by_cases h616 : i.val < 624
  · let k : Fin 8 := ⟨i.val - 616, by omega⟩
    have heq : (⟨616 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0616 k
  by_cases h624 : i.val < 632
  · let k : Fin 8 := ⟨i.val - 624, by omega⟩
    have heq : (⟨624 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0624 k
  by_cases h632 : i.val < 640
  · let k : Fin 8 := ⟨i.val - 632, by omega⟩
    have heq : (⟨632 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0632 k
  by_cases h640 : i.val < 648
  · let k : Fin 8 := ⟨i.val - 640, by omega⟩
    have heq : (⟨640 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0640 k
  by_cases h648 : i.val < 656
  · let k : Fin 8 := ⟨i.val - 648, by omega⟩
    have heq : (⟨648 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0648 k
  by_cases h656 : i.val < 664
  · let k : Fin 8 := ⟨i.val - 656, by omega⟩
    have heq : (⟨656 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0656 k
  by_cases h664 : i.val < 672
  · let k : Fin 8 := ⟨i.val - 664, by omega⟩
    have heq : (⟨664 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0664 k
  by_cases h672 : i.val < 680
  · let k : Fin 8 := ⟨i.val - 672, by omega⟩
    have heq : (⟨672 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0672 k
  by_cases h680 : i.val < 688
  · let k : Fin 8 := ⟨i.val - 680, by omega⟩
    have heq : (⟨680 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0680 k
  by_cases h688 : i.val < 696
  · let k : Fin 8 := ⟨i.val - 688, by omega⟩
    have heq : (⟨688 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0688 k
  by_cases h696 : i.val < 704
  · let k : Fin 8 := ⟨i.val - 696, by omega⟩
    have heq : (⟨696 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0696 k
  by_cases h704 : i.val < 712
  · let k : Fin 8 := ⟨i.val - 704, by omega⟩
    have heq : (⟨704 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0704 k
  by_cases h712 : i.val < 720
  · let k : Fin 8 := ⟨i.val - 712, by omega⟩
    have heq : (⟨712 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0712 k
  by_cases h720 : i.val < 728
  · let k : Fin 8 := ⟨i.val - 720, by omega⟩
    have heq : (⟨720 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0720 k
  by_cases h728 : i.val < 736
  · let k : Fin 8 := ⟨i.val - 728, by omega⟩
    have heq : (⟨728 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0728 k
  by_cases h736 : i.val < 744
  · let k : Fin 8 := ⟨i.val - 736, by omega⟩
    have heq : (⟨736 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0736 k
  by_cases h744 : i.val < 752
  · let k : Fin 8 := ⟨i.val - 744, by omega⟩
    have heq : (⟨744 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0744 k
  by_cases h752 : i.val < 760
  · let k : Fin 8 := ⟨i.val - 752, by omega⟩
    have heq : (⟨752 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0752 k
  by_cases h760 : i.val < 768
  · let k : Fin 8 := ⟨i.val - 760, by omega⟩
    have heq : (⟨760 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0760 k
  by_cases h768 : i.val < 776
  · let k : Fin 8 := ⟨i.val - 768, by omega⟩
    have heq : (⟨768 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0768 k
  by_cases h776 : i.val < 784
  · let k : Fin 8 := ⟨i.val - 776, by omega⟩
    have heq : (⟨776 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0776 k
  by_cases h784 : i.val < 792
  · let k : Fin 8 := ⟨i.val - 784, by omega⟩
    have heq : (⟨784 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0784 k
  by_cases h792 : i.val < 800
  · let k : Fin 8 := ⟨i.val - 792, by omega⟩
    have heq : (⟨792 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0792 k
  by_cases h800 : i.val < 808
  · let k : Fin 8 := ⟨i.val - 800, by omega⟩
    have heq : (⟨800 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0800 k
  by_cases h808 : i.val < 816
  · let k : Fin 8 := ⟨i.val - 808, by omega⟩
    have heq : (⟨808 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0808 k
  by_cases h816 : i.val < 824
  · let k : Fin 8 := ⟨i.val - 816, by omega⟩
    have heq : (⟨816 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0816 k
  by_cases h824 : i.val < 832
  · let k : Fin 8 := ⟨i.val - 824, by omega⟩
    have heq : (⟨824 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0824 k
  by_cases h832 : i.val < 840
  · let k : Fin 8 := ⟨i.val - 832, by omega⟩
    have heq : (⟨832 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0832 k
  by_cases h840 : i.val < 848
  · let k : Fin 8 := ⟨i.val - 840, by omega⟩
    have heq : (⟨840 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0840 k
  by_cases h848 : i.val < 856
  · let k : Fin 8 := ⟨i.val - 848, by omega⟩
    have heq : (⟨848 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0848 k
  by_cases h856 : i.val < 864
  · let k : Fin 8 := ⟨i.val - 856, by omega⟩
    have heq : (⟨856 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0856 k
  by_cases h864 : i.val < 872
  · let k : Fin 8 := ⟨i.val - 864, by omega⟩
    have heq : (⟨864 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0864 k
  by_cases h872 : i.val < 880
  · let k : Fin 8 := ⟨i.val - 872, by omega⟩
    have heq : (⟨872 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0872 k
  by_cases h880 : i.val < 888
  · let k : Fin 8 := ⟨i.val - 880, by omega⟩
    have heq : (⟨880 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0880 k
  by_cases h888 : i.val < 896
  · let k : Fin 8 := ⟨i.val - 888, by omega⟩
    have heq : (⟨888 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0888 k
  by_cases h896 : i.val < 904
  · let k : Fin 8 := ⟨i.val - 896, by omega⟩
    have heq : (⟨896 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0896 k
  by_cases h904 : i.val < 912
  · let k : Fin 8 := ⟨i.val - 904, by omega⟩
    have heq : (⟨904 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0904 k
  by_cases h912 : i.val < 920
  · let k : Fin 8 := ⟨i.val - 912, by omega⟩
    have heq : (⟨912 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0912 k
  by_cases h920 : i.val < 928
  · let k : Fin 8 := ⟨i.val - 920, by omega⟩
    have heq : (⟨920 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0920 k
  by_cases h928 : i.val < 936
  · let k : Fin 8 := ⟨i.val - 928, by omega⟩
    have heq : (⟨928 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0928 k
  by_cases h936 : i.val < 944
  · let k : Fin 8 := ⟨i.val - 936, by omega⟩
    have heq : (⟨936 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0936 k
  by_cases h944 : i.val < 952
  · let k : Fin 8 := ⟨i.val - 944, by omega⟩
    have heq : (⟨944 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0944 k
  by_cases h952 : i.val < 960
  · let k : Fin 8 := ⟨i.val - 952, by omega⟩
    have heq : (⟨952 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0952 k
  by_cases h960 : i.val < 968
  · let k : Fin 8 := ⟨i.val - 960, by omega⟩
    have heq : (⟨960 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0960 k
  by_cases h968 : i.val < 976
  · let k : Fin 8 := ⟨i.val - 968, by omega⟩
    have heq : (⟨968 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0968 k
  by_cases h976 : i.val < 984
  · let k : Fin 8 := ⟨i.val - 976, by omega⟩
    have heq : (⟨976 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0976 k
  by_cases h984 : i.val < 992
  · let k : Fin 8 := ⟨i.val - 984, by omega⟩
    have heq : (⟨984 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0984 k
  by_cases h992 : i.val < 1000
  · let k : Fin 8 := ⟨i.val - 992, by omega⟩
    have heq : (⟨992 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_0992 k
  by_cases h1000 : i.val < 1008
  · let k : Fin 8 := ⟨i.val - 1000, by omega⟩
    have heq : (⟨1000 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1000 k
  by_cases h1008 : i.val < 1016
  · let k : Fin 8 := ⟨i.val - 1008, by omega⟩
    have heq : (⟨1008 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1008 k
  by_cases h1016 : i.val < 1024
  · let k : Fin 8 := ⟨i.val - 1016, by omega⟩
    have heq : (⟨1016 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1016 k
  by_cases h1024 : i.val < 1032
  · let k : Fin 8 := ⟨i.val - 1024, by omega⟩
    have heq : (⟨1024 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1024 k
  by_cases h1032 : i.val < 1040
  · let k : Fin 8 := ⟨i.val - 1032, by omega⟩
    have heq : (⟨1032 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1032 k
  by_cases h1040 : i.val < 1048
  · let k : Fin 8 := ⟨i.val - 1040, by omega⟩
    have heq : (⟨1040 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1040 k
  by_cases h1048 : i.val < 1056
  · let k : Fin 8 := ⟨i.val - 1048, by omega⟩
    have heq : (⟨1048 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1048 k
  by_cases h1056 : i.val < 1064
  · let k : Fin 8 := ⟨i.val - 1056, by omega⟩
    have heq : (⟨1056 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1056 k
  by_cases h1064 : i.val < 1072
  · let k : Fin 8 := ⟨i.val - 1064, by omega⟩
    have heq : (⟨1064 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1064 k
  by_cases h1072 : i.val < 1080
  · let k : Fin 8 := ⟨i.val - 1072, by omega⟩
    have heq : (⟨1072 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1072 k
  by_cases h1080 : i.val < 1088
  · let k : Fin 8 := ⟨i.val - 1080, by omega⟩
    have heq : (⟨1080 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1080 k
  by_cases h1088 : i.val < 1096
  · let k : Fin 8 := ⟨i.val - 1088, by omega⟩
    have heq : (⟨1088 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1088 k
  by_cases h1096 : i.val < 1104
  · let k : Fin 8 := ⟨i.val - 1096, by omega⟩
    have heq : (⟨1096 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1096 k
  by_cases h1104 : i.val < 1112
  · let k : Fin 8 := ⟨i.val - 1104, by omega⟩
    have heq : (⟨1104 + k.val, by omega⟩ : OutputId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using output_frames_checked_block_1104 k
  let k : Fin 4 := ⟨i.val - 1112, by omega⟩
  have heq : (⟨1112 + k.val, by omega⟩ : OutputId) = i := by
    apply Fin.ext
    dsimp [k]
    omega
  simpa only [heq] using output_frames_checked_block_1112 k

/-- All 1116 real GI-output complete old cut-frame families match the 202
literal profiles, including the simultaneous WHOLE family and its colour. -/
theorem output_whole_family_exact (o : OutputId) :
    cutFrameFinset (outputRow o) (outputColour o) =
      profileOldFrames (outputProfile o) :=
  (output_frames_checked_all o).1

theorem guarded_whole_family_exact (i : OrderedContextId) (c : Fin 4)
    (hi : outputGuard i c) :
    ∃ p : ProfileId, cutFrameFinset i c = profileOldFrames p ∧
      c = profileColour p := by
  obtain ⟨o, hrow, hcolour⟩ := outputGuard_has_outputId i c hi
  refine ⟨outputProfile o, ?_, ?_⟩
  · rw [← hrow, ← hcolour]
    exact (output_frames_checked_all o).1
  · rw [← hcolour]
    exact (output_frames_checked_all o).2

/-- The typed finite cover is valid after ANY arbitrarily long history.
The endpoint premise is the actual diagonal safety guard; it is not an
enumeration/list premise and contains no supplied geometry or topology. -/
theorem arbitrary_history_whole_family_exact
    (w : List Bool) (c : Fin 4) (hlen : 8 ≤ w.length)
    (hdiag : ∃ t ∈ orderedContextFinset (rawRead w),
      diagonalCutEndpoint t ∧
        R148EPActualPredicateBridge.wholeSafe t.boundaryId
          (R148ActualSecondMacroStoppingCompletion.rightReturnTail c.val)) :
    ∃ p : ProfileId, cutFrameFinset (rawRead w) c = profileOldFrames p ∧
      c = profileColour p :=
  guarded_whole_family_exact (rawRead w) c
    ⟨saturated_of_length_ge_eight w hlen, hdiag⟩

theorem arbitrary_history_whole_union_exact
    (w : List Bool) (c : Fin 4) (hlen : 8 ≤ w.length)
    (hdiag : ∃ t ∈ orderedContextFinset (rawRead w),
      diagonalCutEndpoint t ∧
        R148EPActualPredicateBridge.wholeSafe t.boundaryId
          (R148ActualSecondMacroStoppingCompletion.rightReturnTail c.val)) :
    ∃ p : ProfileId,
      frameUnion (cutFrameFinset (rawRead w) c) = frameUnion (profileOldFrames p) := by
  obtain ⟨p, hp, _⟩ := arbitrary_history_whole_family_exact w c hlen hdiag
  exact ⟨p, congrArg frameUnion hp⟩

end RauzyN4.R148WholeCutFrameCertificates
