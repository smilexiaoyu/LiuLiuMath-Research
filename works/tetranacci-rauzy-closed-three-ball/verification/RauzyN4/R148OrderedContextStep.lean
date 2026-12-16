import RauzyN4.R148GIOrderedHistoryData
import RauzyN4.R148OrderedHistorySemantics
import RauzyN4.R148ContextTableStep

/-!
  Actual GI ordered-history step bridge.

  The data candidate supplies 3,270 literal rows, 51,677 triples, and 6,540
  flattened targets.  This module binds those literals to the actual equality
  edge, boundary subset, and OrderTag semantics.  Row checks are split into
  32-row kernel blocks (with a final six-row block); no JSON/count assumption
  is used by the semantic bridge.
-/

noncomputable section
open Set
namespace RauzyN4.R148OrderedContextStep
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

open RauzyN4.R148AllHistoryContextSemantics
open RauzyN4.R148BoundarySubsetData
open RauzyN4.R148BoundarySubsetSemantics
open RauzyN4.R148ContextTableData
open RauzyN4.R148ContextTableStep
open RauzyN4.R148EqualityTailData
open RauzyN4.R148EqualityTailRealization
open RauzyN4.R148GIOrderedHistoryData
open RauzyN4.R148OrderedHistorySemantics

abbrev OrderedId := R148GIOrderedHistoryData.OrderedContextId

def orderedNodeOf (p : OrderedTriple) : OrderedContextNode :=
  {state := p.equalityId
   boundary := boundarySubset p.boundaryId
   comparison := p.orderTag}

def orderedContextFinset (i : OrderedId) : Finset OrderedTriple :=
  (orderedContextRow i).toFinset

def orderedContextSet (i : OrderedId) : Set OrderedContextNode :=
  {x | ∃ p ∈ orderedContextFinset i, orderedNodeOf p = x}

def orderedRowStepFinset (i : OrderedId) (left : Bool) :
    Finset OrderedTriple :=
  (orderedContextFinset i).biUnion (fun p =>
    (Finset.univ : Finset Bool).biUnion (fun right =>
      match eqNext p.equalityId left right with
      | none => ∅
      | some q =>
          {orderedTriple q (boundaryTransition p.boundaryId right)
            (orderTagStep p.orderTag left right)}))

def orderedRowStepSet (i : OrderedId) (left : Bool) : Set OrderedContextNode :=
  {x | ∃ p ∈ orderedRowStepFinset i left, orderedNodeOf p = x}

def orderedContextStepCheck (i : OrderedId) (left : Bool) : Prop :=
  orderedContextFinset (orderedContextNext i left) =
    orderedRowStepFinset i left

instance orderedContextStepCheck_decidable (i : OrderedId) (left : Bool) :
    Decidable (orderedContextStepCheck i left) := by
  unfold orderedContextStepCheck orderedRowStepFinset
    orderedContextFinset orderedContextRow
  infer_instance

private theorem orderedRowStep_relationStep (i : OrderedId) (left : Bool) :
    orderedRowStepSet i left =
      orderedRelationStep (orderedContextSet i) left := by
  ext t
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨p0, hp0, hinner⟩
    rcases Finset.mem_biUnion.mp hinner with ⟨right, hright, hmem⟩
    cases hq : eqNext p0.equalityId left right with
    | none => simp [hq] at hmem
    | some q =>
        have hpq' :
            p = orderedTriple q (boundaryTransition p0.boundaryId right)
              (orderTagStep p0.orderTag left right) := by
          simpa [hq] using hmem
        have hpq :
            orderedTriple q (boundaryTransition p0.boundaryId right)
                (orderTagStep p0.orderTag left right) = p :=
          hpq'.symm
        subst p
        refine ⟨orderedNodeOf p0, ⟨p0, hp0, rfl⟩, right, ?_, ?_, ?_⟩
        · exact (eqNext_iff_edge p0.equalityId q left right).mp hq
        · exact boundarySubset_step p0.boundaryId right
        · rfl
  · rintro ⟨s, ⟨p0, hp0, rfl⟩, right, hedge, hboundary, hcomparison⟩
    have hq : eqNext p0.equalityId left right = some t.state :=
      (eqNext_iff_edge p0.equalityId t.state left right).mpr hedge
    have hp :
        orderedTriple t.state (boundaryTransition p0.boundaryId right)
            (orderTagStep p0.orderTag left right) ∈
          orderedRowStepFinset i left := by
      apply Finset.mem_biUnion.mpr
      refine ⟨p0, hp0, ?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨right, Finset.mem_univ _, ?_⟩
      simp [hq]
    refine ⟨orderedTriple t.state (boundaryTransition p0.boundaryId right)
      (orderTagStep p0.orderTag left right), hp, ?_⟩
    have hboundary' :
        boundarySubset (boundaryTransition p0.boundaryId right) = t.boundary :=
      (boundarySubset_step p0.boundaryId right).symm.trans hboundary
    cases t with
    | mk state boundary comparison =>
      cases hboundary'
      cases hcomparison
      rfl

/-! The accepted ContextTableStep already exposes correctness for the two
    small transition caches.  This local reflection layer only changes the
    row equality check from nested Finset.biUnion to a Boolean equality of
    Nat-code membership lists; it keeps the actual row relation unchanged. -/

private def orderedTripleCode (p : OrderedTriple) : Nat :=
  (p.equalityId.val * 236 + p.boundaryId.val) * 3 + p.orderTag.val

private theorem orderedTripleCode_injective :
    Function.Injective orderedTripleCode := by
  intro p q h
  cases p with
  | mk pe pb po =>
    cases q with
    | mk qe qb qo =>
      change (pe.val * 236 + pb.val) * 3 + po.val =
        (qe.val * 236 + qb.val) * 3 + qo.val at h
      have hpe := pe.isLt
      have hqe := qe.isLt
      have hpb := pb.isLt
      have hqb := qb.isLt
      have hpo := po.isLt
      have hqo := qo.isLt
      have he : pe = qe := Fin.ext (by omega)
      have hb : pb = qb := Fin.ext (by omega)
      have ho : po = qo := Fin.ext (by omega)
      cases he
      cases hb
      cases ho
      rfl

private theorem orderedTripleCode_unpack (z : OrderedPackedTriple) :
    orderedTripleCode (unpackTriple z) = z.val := by
  change (((z.val / 3) / 236) * 236 + (z.val / 3) % 236) * 3 + z.val % 3 = z.val
  have hq :
      ((z.val / 3) / 236) * 236 + (z.val / 3) % 236 = z.val / 3 :=
    Nat.div_add_mod' (z.val / 3) 236
  rw [hq]
  exact Nat.div_add_mod' z.val 3

private theorem orderedMemContextRowFinset_iff_packed
    (i : OrderedId) (p : OrderedTriple) :
    p ∈ orderedContextFinset i ↔
      ∃ z ∈ orderedContextRowPacked i, unpackTriple z = p := by
  rw [orderedContextFinset, orderedContextRow, List.mem_toFinset, List.mem_map]

private def orderedPackedRowCodes (i : OrderedId) : List Nat :=
  (orderedContextRowPacked i).map Fin.val

private theorem orderedPackedRowCodes_mem_iff
    (i : OrderedId) (p : OrderedTriple) :
    orderedTripleCode p ∈ orderedPackedRowCodes i ↔
      p ∈ orderedContextFinset i := by
  rw [orderedMemContextRowFinset_iff_packed]
  unfold orderedPackedRowCodes
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, hcode⟩
    exact ⟨z, hz,
      orderedTripleCode_injective ((orderedTripleCode_unpack z).trans hcode)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (orderedTripleCode_unpack z).symm⟩

private def orderedPackedNextCodes
    (z : OrderedPackedTriple) (left right : Bool) : List Nat :=
  match RauzyN4.R148ContextTableStep.cachedEqNext
      (unpackTriple z).equalityId left right with
  | none => []
  | some q =>
      [orderedTripleCode
        (orderedTriple q
          (RauzyN4.R148ContextTableStep.cachedBoundaryTransition
            (unpackTriple z).boundaryId right)
          (orderTagStep (unpackTriple z).orderTag left right))]

private theorem orderedPackedNextCodes_mem_iff
    (z : OrderedPackedTriple) (left right : Bool) (p : OrderedTriple) :
    orderedTripleCode p ∈ orderedPackedNextCodes z left right ↔
      p ∈ (match eqNext (unpackTriple z).equalityId left right with
        | none => (∅ : Finset OrderedTriple)
        | some q =>
            ({orderedTriple q
              (boundaryTransition (unpackTriple z).boundaryId right)
              (orderTagStep (unpackTriple z).orderTag left right)} :
              Finset OrderedTriple)) := by
  cases hq : eqNext (unpackTriple z).equalityId left right with
  | none =>
      simp [orderedPackedNextCodes,
        RauzyN4.R148ContextTableStep.cachedEqNext_eq,
        RauzyN4.R148ContextTableStep.cachedBoundaryTransition_eq, hq]
  | some q =>
      have hinj :
          orderedTripleCode p =
              orderedTripleCode
                (orderedTriple q
                  (boundaryTransition (unpackTriple z).boundaryId right)
                  (orderTagStep (unpackTriple z).orderTag left right)) ↔
            p = orderedTriple q
              (boundaryTransition (unpackTriple z).boundaryId right)
              (orderTagStep (unpackTriple z).orderTag left right) :=
        ⟨(fun h => orderedTripleCode_injective h),
          fun h => congrArg orderedTripleCode h⟩
      simpa only [orderedPackedNextCodes,
        RauzyN4.R148ContextTableStep.cachedEqNext_eq,
        RauzyN4.R148ContextTableStep.cachedBoundaryTransition_eq, hq,
        List.mem_singleton, Finset.mem_singleton] using hinj

private def orderedPackedStepCodes (i : OrderedId) (left : Bool) : List Nat :=
  (orderedContextRowPacked i).flatMap (fun z =>
    orderedPackedNextCodes z left false ++ orderedPackedNextCodes z left true)

private theorem orderedPackedStepCodes_mem_iff
    (i : OrderedId) (left : Bool) (p : OrderedTriple) :
    orderedTripleCode p ∈ orderedPackedStepCodes i left ↔
      p ∈ orderedRowStepFinset i left := by
  constructor
  · intro hp
    obtain ⟨z, hz, hnext⟩ := List.mem_flatMap.mp hp
    have hsource : unpackTriple z ∈ orderedContextFinset i :=
      (orderedMemContextRowFinset_iff_packed i (unpackTriple z)).mpr
        ⟨z, hz, rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨unpackTriple z, hsource, ?_⟩
    apply Finset.mem_biUnion.mpr
    rcases List.mem_append.mp hnext with hfalse | htrue
    · exact ⟨false, Finset.mem_univ _,
        (orderedPackedNextCodes_mem_iff z left false p).mp hfalse⟩
    · exact ⟨true, Finset.mem_univ _,
        (orderedPackedNextCodes_mem_iff z left true p).mp htrue⟩
  · intro hp
    obtain ⟨p0, hp0, hnext⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨right, _, htarget⟩ := Finset.mem_biUnion.mp hnext
    obtain ⟨z, hz, rfl⟩ :=
      (orderedMemContextRowFinset_iff_packed i p0).mp hp0
    apply List.mem_flatMap.mpr
    refine ⟨z, hz, ?_⟩
    apply List.mem_append.mpr
    cases right with
    | false =>
        exact Or.inl ((orderedPackedNextCodes_mem_iff z left false p).mpr htarget)
    | true =>
        exact Or.inr ((orderedPackedNextCodes_mem_iff z left true p).mpr htarget)

private def orderedPackedContextStepCheck
    (i : OrderedId) (left : Bool) : Bool :=
  RauzyN4.R148ContextTableStep.sameCodes
    (orderedPackedRowCodes (orderedContextNext i left))
    (orderedPackedStepCodes i left)

private theorem orderedContextStepCheck_of_packed
    (i : OrderedId) (left : Bool)
    (h : orderedPackedContextStepCheck i left = true) :
    orderedContextStepCheck i left := by
  have hmem :=
    (RauzyN4.R148ContextTableStep.sameCodes_iff
      (orderedPackedRowCodes (orderedContextNext i left))
      (orderedPackedStepCodes i left)).mp h
  apply Finset.ext
  intro p
  rw [← orderedPackedRowCodes_mem_iff,
    ← orderedPackedStepCodes_mem_iff]
  exact hmem (orderedTripleCode p)

private theorem ordered_initial_row_checked :
    orderedContextFinset orderedInitialContextId =
      ({orderedTriple 62 0 orderEQ} : Finset OrderedTriple) := by
  decide +kernel

private theorem ordered_initial_context_set :
    orderedContextSet orderedInitialContextId = {orderedInitialNode} := by
  unfold orderedContextSet
  rw [ordered_initial_row_checked]
  ext x
  have hboundary0 :
      boundarySubset (0 : OrderedBoundaryId) =
        R148BoundaryObserver.rootSubset := by
    simpa [initialBoundaryId] using initial_subset_eq_root
  simp [orderedNodeOf, orderedInitialNode, orderedTriple, orderEQ,
    orderEqual, zeroStateId, hboundary0]

private theorem orderedContextSet_next_of_check (i : OrderedId) (left : Bool)
    (h : orderedContextStepCheck i left) :
    orderedContextSet (orderedContextNext i left) =
      orderedRowStepSet i left := by
  change {x | ∃ p ∈ orderedContextFinset (orderedContextNext i left),
      orderedNodeOf p = x} =
    {x | ∃ p ∈ orderedRowStepFinset i left, orderedNodeOf p = x}
  exact congrArg (fun S : Finset OrderedTriple =>
    {x | ∃ p ∈ S, orderedNodeOf p = x}) h

private theorem orderedContextSet_next_relationStep (i : OrderedId) (left : Bool)
    (h : orderedContextStepCheck i left) :
    orderedContextSet (orderedContextNext i left) =
      orderedRelationStep (orderedContextSet i) left := by
  rw [orderedContextSet_next_of_check i left h, orderedRowStep_relationStep]

private theorem orderedContextStep_checked_block_0000 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨0 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨0 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨0 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨0 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0032 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨32 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨32 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨32 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨32 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0064 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨64 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨64 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨64 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨64 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0096 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨96 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨96 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨96 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨96 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0128 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨128 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨128 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨128 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨128 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0160 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨160 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨160 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨160 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨160 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0192 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨192 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨192 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨192 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨192 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0224 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨224 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨224 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨224 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨224 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0256 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨256 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨256 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨256 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨256 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0288 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨288 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨288 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨288 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨288 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0320 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨320 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨320 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨320 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨320 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0352 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨352 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨352 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨352 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨352 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0384 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨384 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨384 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨384 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨384 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0416 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨416 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨416 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨416 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨416 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0448 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨448 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨448 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨448 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨448 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0480 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨480 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨480 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨480 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨480 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0512 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨512 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨512 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨512 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨512 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0544 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨544 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨544 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨544 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨544 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0576 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨576 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨576 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨576 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨576 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0608 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨608 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨608 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨608 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨608 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0640 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨640 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨640 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨640 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨640 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0672 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨672 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨672 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨672 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨672 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0704 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨704 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨704 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨704 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨704 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0736 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨736 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨736 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨736 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨736 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0768 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨768 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨768 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨768 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨768 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0800 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨800 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨800 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨800 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨800 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0832 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨832 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨832 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨832 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨832 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0864 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨864 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨864 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨864 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨864 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0896 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨896 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨896 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨896 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨896 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0928 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨928 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨928 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨928 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨928 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0960 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨960 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨960 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨960 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨960 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_0992 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨992 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨992 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨992 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨992 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1024 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1024 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1024 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1024 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1024 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1056 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1056 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1056 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1056 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1056 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1088 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1088 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1088 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1088 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1088 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1120 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1120 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1120 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1120 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1120 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1152 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1152 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1152 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1152 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1152 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1184 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1184 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1184 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1184 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1184 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1216 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1216 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1216 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1216 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1216 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1248 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1248 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1248 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1248 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1248 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1280 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1280 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1280 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1280 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1280 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1312 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1312 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1312 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1312 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1312 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1344 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1344 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1344 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1344 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1344 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1376 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1376 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1376 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1376 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1376 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1408 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1408 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1408 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1408 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1408 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1440 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1440 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1440 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1440 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1440 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1472 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1472 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1472 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1472 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1472 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1504 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1504 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1504 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1504 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1504 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1536 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1536 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1536 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1536 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1536 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1568 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1568 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1568 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1568 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1568 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1600 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1600 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1600 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1600 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1600 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1632 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1632 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1632 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1632 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1632 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1664 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1664 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1664 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1664 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1664 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1696 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1696 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1696 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1696 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1696 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1728 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1728 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1728 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1728 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1728 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1760 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1760 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1760 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1760 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1760 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1792 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1792 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1792 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1792 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1792 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1824 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1824 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1824 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1824 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1824 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1856 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1856 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1856 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1856 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1856 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1888 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1888 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1888 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1888 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1888 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1920 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1920 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1920 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1920 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1920 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1952 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1952 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1952 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1952 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1952 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_1984 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨1984 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨1984 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨1984 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨1984 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2016 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2016 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2016 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2016 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2016 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2048 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2048 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2048 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2048 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2048 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2080 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2080 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2080 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2080 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2080 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2112 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2112 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2112 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2112 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2112 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2144 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2144 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2144 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2144 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2144 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2176 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2176 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2176 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2176 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2176 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2208 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2208 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2208 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2208 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2208 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2240 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2240 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2240 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2240 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2240 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2272 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2272 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2272 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2272 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2272 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2304 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2304 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2304 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2304 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2304 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2336 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2336 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2336 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2336 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2336 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2368 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2368 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2368 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2368 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2368 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2400 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2400 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2400 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2400 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2400 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2432 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2432 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2432 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2432 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2432 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2464 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2464 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2464 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2464 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2464 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2496 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2496 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2496 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2496 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2496 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2528 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2528 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2528 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2528 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2528 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2560 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2560 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2560 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2560 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2560 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2592 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2592 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2592 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2592 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2592 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2624 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2624 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2624 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2624 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2624 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2656 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2656 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2656 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2656 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2656 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2688 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2688 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2688 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2688 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2688 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2720 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2720 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2720 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2720 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2720 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2752 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2752 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2752 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2752 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2752 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2784 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2784 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2784 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2784 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2784 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2816 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2816 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2816 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2816 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2816 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2848 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2848 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2848 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2848 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2848 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2880 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2880 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2880 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2880 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2880 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2912 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2912 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2912 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2912 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2912 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2944 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2944 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2944 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2944 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2944 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_2976 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨2976 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨2976 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨2976 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨2976 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_3008 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨3008 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨3008 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨3008 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨3008 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_3040 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨3040 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨3040 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨3040 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨3040 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_3072 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨3072 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨3072 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨3072 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨3072 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_3104 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨3104 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨3104 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨3104 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨3104 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_3136 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨3136 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨3136 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨3136 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨3136 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_3168 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨3168 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨3168 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨3168 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨3168 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_3200 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨3200 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨3200 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨3200 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨3200 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_3232 :
    ∀ k : Fin 32,
      orderedContextStepCheck (⟨3232 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨3232 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 32,
        orderedPackedContextStepCheck (⟨3232 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨3232 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_block_3264 :
    ∀ k : Fin 6,
      orderedContextStepCheck (⟨3264 + k.val, by omega⟩) false ∧
      orderedContextStepCheck (⟨3264 + k.val, by omega⟩) true := by
  have h :
      ∀ k : Fin 6,
        orderedPackedContextStepCheck (⟨3264 + k.val, by omega⟩) false = true ∧
        orderedPackedContextStepCheck (⟨3264 + k.val, by omega⟩) true = true := by
    decide +kernel
  intro k
  have hk := h k
  exact ⟨orderedContextStepCheck_of_packed _ _ hk.1,
    orderedContextStepCheck_of_packed _ _ hk.2⟩

private theorem orderedContextStep_checked_all_pair (i : OrderedId) :
    orderedContextStepCheck i false ∧ orderedContextStepCheck i true := by
  by_cases h0 : i.val < 32
  · let k : Fin 32 := ⟨i.val-0, by omega⟩
    have heq : (⟨0+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0000 k
  by_cases h32 : i.val < 64
  · let k : Fin 32 := ⟨i.val-32, by omega⟩
    have heq : (⟨32+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0032 k
  by_cases h64 : i.val < 96
  · let k : Fin 32 := ⟨i.val-64, by omega⟩
    have heq : (⟨64+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0064 k
  by_cases h96 : i.val < 128
  · let k : Fin 32 := ⟨i.val-96, by omega⟩
    have heq : (⟨96+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0096 k
  by_cases h128 : i.val < 160
  · let k : Fin 32 := ⟨i.val-128, by omega⟩
    have heq : (⟨128+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0128 k
  by_cases h160 : i.val < 192
  · let k : Fin 32 := ⟨i.val-160, by omega⟩
    have heq : (⟨160+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0160 k
  by_cases h192 : i.val < 224
  · let k : Fin 32 := ⟨i.val-192, by omega⟩
    have heq : (⟨192+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0192 k
  by_cases h224 : i.val < 256
  · let k : Fin 32 := ⟨i.val-224, by omega⟩
    have heq : (⟨224+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0224 k
  by_cases h256 : i.val < 288
  · let k : Fin 32 := ⟨i.val-256, by omega⟩
    have heq : (⟨256+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0256 k
  by_cases h288 : i.val < 320
  · let k : Fin 32 := ⟨i.val-288, by omega⟩
    have heq : (⟨288+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0288 k
  by_cases h320 : i.val < 352
  · let k : Fin 32 := ⟨i.val-320, by omega⟩
    have heq : (⟨320+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0320 k
  by_cases h352 : i.val < 384
  · let k : Fin 32 := ⟨i.val-352, by omega⟩
    have heq : (⟨352+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0352 k
  by_cases h384 : i.val < 416
  · let k : Fin 32 := ⟨i.val-384, by omega⟩
    have heq : (⟨384+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0384 k
  by_cases h416 : i.val < 448
  · let k : Fin 32 := ⟨i.val-416, by omega⟩
    have heq : (⟨416+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0416 k
  by_cases h448 : i.val < 480
  · let k : Fin 32 := ⟨i.val-448, by omega⟩
    have heq : (⟨448+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0448 k
  by_cases h480 : i.val < 512
  · let k : Fin 32 := ⟨i.val-480, by omega⟩
    have heq : (⟨480+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0480 k
  by_cases h512 : i.val < 544
  · let k : Fin 32 := ⟨i.val-512, by omega⟩
    have heq : (⟨512+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0512 k
  by_cases h544 : i.val < 576
  · let k : Fin 32 := ⟨i.val-544, by omega⟩
    have heq : (⟨544+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0544 k
  by_cases h576 : i.val < 608
  · let k : Fin 32 := ⟨i.val-576, by omega⟩
    have heq : (⟨576+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0576 k
  by_cases h608 : i.val < 640
  · let k : Fin 32 := ⟨i.val-608, by omega⟩
    have heq : (⟨608+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0608 k
  by_cases h640 : i.val < 672
  · let k : Fin 32 := ⟨i.val-640, by omega⟩
    have heq : (⟨640+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0640 k
  by_cases h672 : i.val < 704
  · let k : Fin 32 := ⟨i.val-672, by omega⟩
    have heq : (⟨672+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0672 k
  by_cases h704 : i.val < 736
  · let k : Fin 32 := ⟨i.val-704, by omega⟩
    have heq : (⟨704+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0704 k
  by_cases h736 : i.val < 768
  · let k : Fin 32 := ⟨i.val-736, by omega⟩
    have heq : (⟨736+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0736 k
  by_cases h768 : i.val < 800
  · let k : Fin 32 := ⟨i.val-768, by omega⟩
    have heq : (⟨768+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0768 k
  by_cases h800 : i.val < 832
  · let k : Fin 32 := ⟨i.val-800, by omega⟩
    have heq : (⟨800+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0800 k
  by_cases h832 : i.val < 864
  · let k : Fin 32 := ⟨i.val-832, by omega⟩
    have heq : (⟨832+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0832 k
  by_cases h864 : i.val < 896
  · let k : Fin 32 := ⟨i.val-864, by omega⟩
    have heq : (⟨864+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0864 k
  by_cases h896 : i.val < 928
  · let k : Fin 32 := ⟨i.val-896, by omega⟩
    have heq : (⟨896+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0896 k
  by_cases h928 : i.val < 960
  · let k : Fin 32 := ⟨i.val-928, by omega⟩
    have heq : (⟨928+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0928 k
  by_cases h960 : i.val < 992
  · let k : Fin 32 := ⟨i.val-960, by omega⟩
    have heq : (⟨960+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0960 k
  by_cases h992 : i.val < 1024
  · let k : Fin 32 := ⟨i.val-992, by omega⟩
    have heq : (⟨992+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_0992 k
  by_cases h1024 : i.val < 1056
  · let k : Fin 32 := ⟨i.val-1024, by omega⟩
    have heq : (⟨1024+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1024 k
  by_cases h1056 : i.val < 1088
  · let k : Fin 32 := ⟨i.val-1056, by omega⟩
    have heq : (⟨1056+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1056 k
  by_cases h1088 : i.val < 1120
  · let k : Fin 32 := ⟨i.val-1088, by omega⟩
    have heq : (⟨1088+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1088 k
  by_cases h1120 : i.val < 1152
  · let k : Fin 32 := ⟨i.val-1120, by omega⟩
    have heq : (⟨1120+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1120 k
  by_cases h1152 : i.val < 1184
  · let k : Fin 32 := ⟨i.val-1152, by omega⟩
    have heq : (⟨1152+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1152 k
  by_cases h1184 : i.val < 1216
  · let k : Fin 32 := ⟨i.val-1184, by omega⟩
    have heq : (⟨1184+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1184 k
  by_cases h1216 : i.val < 1248
  · let k : Fin 32 := ⟨i.val-1216, by omega⟩
    have heq : (⟨1216+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1216 k
  by_cases h1248 : i.val < 1280
  · let k : Fin 32 := ⟨i.val-1248, by omega⟩
    have heq : (⟨1248+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1248 k
  by_cases h1280 : i.val < 1312
  · let k : Fin 32 := ⟨i.val-1280, by omega⟩
    have heq : (⟨1280+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1280 k
  by_cases h1312 : i.val < 1344
  · let k : Fin 32 := ⟨i.val-1312, by omega⟩
    have heq : (⟨1312+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1312 k
  by_cases h1344 : i.val < 1376
  · let k : Fin 32 := ⟨i.val-1344, by omega⟩
    have heq : (⟨1344+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1344 k
  by_cases h1376 : i.val < 1408
  · let k : Fin 32 := ⟨i.val-1376, by omega⟩
    have heq : (⟨1376+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1376 k
  by_cases h1408 : i.val < 1440
  · let k : Fin 32 := ⟨i.val-1408, by omega⟩
    have heq : (⟨1408+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1408 k
  by_cases h1440 : i.val < 1472
  · let k : Fin 32 := ⟨i.val-1440, by omega⟩
    have heq : (⟨1440+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1440 k
  by_cases h1472 : i.val < 1504
  · let k : Fin 32 := ⟨i.val-1472, by omega⟩
    have heq : (⟨1472+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1472 k
  by_cases h1504 : i.val < 1536
  · let k : Fin 32 := ⟨i.val-1504, by omega⟩
    have heq : (⟨1504+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1504 k
  by_cases h1536 : i.val < 1568
  · let k : Fin 32 := ⟨i.val-1536, by omega⟩
    have heq : (⟨1536+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1536 k
  by_cases h1568 : i.val < 1600
  · let k : Fin 32 := ⟨i.val-1568, by omega⟩
    have heq : (⟨1568+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1568 k
  by_cases h1600 : i.val < 1632
  · let k : Fin 32 := ⟨i.val-1600, by omega⟩
    have heq : (⟨1600+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1600 k
  by_cases h1632 : i.val < 1664
  · let k : Fin 32 := ⟨i.val-1632, by omega⟩
    have heq : (⟨1632+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1632 k
  by_cases h1664 : i.val < 1696
  · let k : Fin 32 := ⟨i.val-1664, by omega⟩
    have heq : (⟨1664+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1664 k
  by_cases h1696 : i.val < 1728
  · let k : Fin 32 := ⟨i.val-1696, by omega⟩
    have heq : (⟨1696+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1696 k
  by_cases h1728 : i.val < 1760
  · let k : Fin 32 := ⟨i.val-1728, by omega⟩
    have heq : (⟨1728+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1728 k
  by_cases h1760 : i.val < 1792
  · let k : Fin 32 := ⟨i.val-1760, by omega⟩
    have heq : (⟨1760+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1760 k
  by_cases h1792 : i.val < 1824
  · let k : Fin 32 := ⟨i.val-1792, by omega⟩
    have heq : (⟨1792+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1792 k
  by_cases h1824 : i.val < 1856
  · let k : Fin 32 := ⟨i.val-1824, by omega⟩
    have heq : (⟨1824+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1824 k
  by_cases h1856 : i.val < 1888
  · let k : Fin 32 := ⟨i.val-1856, by omega⟩
    have heq : (⟨1856+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1856 k
  by_cases h1888 : i.val < 1920
  · let k : Fin 32 := ⟨i.val-1888, by omega⟩
    have heq : (⟨1888+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1888 k
  by_cases h1920 : i.val < 1952
  · let k : Fin 32 := ⟨i.val-1920, by omega⟩
    have heq : (⟨1920+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1920 k
  by_cases h1952 : i.val < 1984
  · let k : Fin 32 := ⟨i.val-1952, by omega⟩
    have heq : (⟨1952+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1952 k
  by_cases h1984 : i.val < 2016
  · let k : Fin 32 := ⟨i.val-1984, by omega⟩
    have heq : (⟨1984+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_1984 k
  by_cases h2016 : i.val < 2048
  · let k : Fin 32 := ⟨i.val-2016, by omega⟩
    have heq : (⟨2016+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2016 k
  by_cases h2048 : i.val < 2080
  · let k : Fin 32 := ⟨i.val-2048, by omega⟩
    have heq : (⟨2048+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2048 k
  by_cases h2080 : i.val < 2112
  · let k : Fin 32 := ⟨i.val-2080, by omega⟩
    have heq : (⟨2080+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2080 k
  by_cases h2112 : i.val < 2144
  · let k : Fin 32 := ⟨i.val-2112, by omega⟩
    have heq : (⟨2112+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2112 k
  by_cases h2144 : i.val < 2176
  · let k : Fin 32 := ⟨i.val-2144, by omega⟩
    have heq : (⟨2144+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2144 k
  by_cases h2176 : i.val < 2208
  · let k : Fin 32 := ⟨i.val-2176, by omega⟩
    have heq : (⟨2176+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2176 k
  by_cases h2208 : i.val < 2240
  · let k : Fin 32 := ⟨i.val-2208, by omega⟩
    have heq : (⟨2208+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2208 k
  by_cases h2240 : i.val < 2272
  · let k : Fin 32 := ⟨i.val-2240, by omega⟩
    have heq : (⟨2240+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2240 k
  by_cases h2272 : i.val < 2304
  · let k : Fin 32 := ⟨i.val-2272, by omega⟩
    have heq : (⟨2272+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2272 k
  by_cases h2304 : i.val < 2336
  · let k : Fin 32 := ⟨i.val-2304, by omega⟩
    have heq : (⟨2304+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2304 k
  by_cases h2336 : i.val < 2368
  · let k : Fin 32 := ⟨i.val-2336, by omega⟩
    have heq : (⟨2336+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2336 k
  by_cases h2368 : i.val < 2400
  · let k : Fin 32 := ⟨i.val-2368, by omega⟩
    have heq : (⟨2368+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2368 k
  by_cases h2400 : i.val < 2432
  · let k : Fin 32 := ⟨i.val-2400, by omega⟩
    have heq : (⟨2400+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2400 k
  by_cases h2432 : i.val < 2464
  · let k : Fin 32 := ⟨i.val-2432, by omega⟩
    have heq : (⟨2432+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2432 k
  by_cases h2464 : i.val < 2496
  · let k : Fin 32 := ⟨i.val-2464, by omega⟩
    have heq : (⟨2464+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2464 k
  by_cases h2496 : i.val < 2528
  · let k : Fin 32 := ⟨i.val-2496, by omega⟩
    have heq : (⟨2496+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2496 k
  by_cases h2528 : i.val < 2560
  · let k : Fin 32 := ⟨i.val-2528, by omega⟩
    have heq : (⟨2528+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2528 k
  by_cases h2560 : i.val < 2592
  · let k : Fin 32 := ⟨i.val-2560, by omega⟩
    have heq : (⟨2560+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2560 k
  by_cases h2592 : i.val < 2624
  · let k : Fin 32 := ⟨i.val-2592, by omega⟩
    have heq : (⟨2592+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2592 k
  by_cases h2624 : i.val < 2656
  · let k : Fin 32 := ⟨i.val-2624, by omega⟩
    have heq : (⟨2624+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2624 k
  by_cases h2656 : i.val < 2688
  · let k : Fin 32 := ⟨i.val-2656, by omega⟩
    have heq : (⟨2656+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2656 k
  by_cases h2688 : i.val < 2720
  · let k : Fin 32 := ⟨i.val-2688, by omega⟩
    have heq : (⟨2688+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2688 k
  by_cases h2720 : i.val < 2752
  · let k : Fin 32 := ⟨i.val-2720, by omega⟩
    have heq : (⟨2720+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2720 k
  by_cases h2752 : i.val < 2784
  · let k : Fin 32 := ⟨i.val-2752, by omega⟩
    have heq : (⟨2752+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2752 k
  by_cases h2784 : i.val < 2816
  · let k : Fin 32 := ⟨i.val-2784, by omega⟩
    have heq : (⟨2784+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2784 k
  by_cases h2816 : i.val < 2848
  · let k : Fin 32 := ⟨i.val-2816, by omega⟩
    have heq : (⟨2816+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2816 k
  by_cases h2848 : i.val < 2880
  · let k : Fin 32 := ⟨i.val-2848, by omega⟩
    have heq : (⟨2848+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2848 k
  by_cases h2880 : i.val < 2912
  · let k : Fin 32 := ⟨i.val-2880, by omega⟩
    have heq : (⟨2880+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2880 k
  by_cases h2912 : i.val < 2944
  · let k : Fin 32 := ⟨i.val-2912, by omega⟩
    have heq : (⟨2912+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2912 k
  by_cases h2944 : i.val < 2976
  · let k : Fin 32 := ⟨i.val-2944, by omega⟩
    have heq : (⟨2944+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2944 k
  by_cases h2976 : i.val < 3008
  · let k : Fin 32 := ⟨i.val-2976, by omega⟩
    have heq : (⟨2976+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_2976 k
  by_cases h3008 : i.val < 3040
  · let k : Fin 32 := ⟨i.val-3008, by omega⟩
    have heq : (⟨3008+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_3008 k
  by_cases h3040 : i.val < 3072
  · let k : Fin 32 := ⟨i.val-3040, by omega⟩
    have heq : (⟨3040+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_3040 k
  by_cases h3072 : i.val < 3104
  · let k : Fin 32 := ⟨i.val-3072, by omega⟩
    have heq : (⟨3072+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_3072 k
  by_cases h3104 : i.val < 3136
  · let k : Fin 32 := ⟨i.val-3104, by omega⟩
    have heq : (⟨3104+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_3104 k
  by_cases h3136 : i.val < 3168
  · let k : Fin 32 := ⟨i.val-3136, by omega⟩
    have heq : (⟨3136+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_3136 k
  by_cases h3168 : i.val < 3200
  · let k : Fin 32 := ⟨i.val-3168, by omega⟩
    have heq : (⟨3168+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_3168 k
  by_cases h3200 : i.val < 3232
  · let k : Fin 32 := ⟨i.val-3200, by omega⟩
    have heq : (⟨3200+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_3200 k
  by_cases h3232 : i.val < 3264
  · let k : Fin 32 := ⟨i.val-3232, by omega⟩
    have heq : (⟨3232+k.val, by omega⟩ : OrderedId) = i := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [heq] using orderedContextStep_checked_block_3232 k
  let k : Fin 6 := ⟨i.val-3264, by omega⟩
  have heq : (⟨3264+k.val, by omega⟩ : OrderedId) = i := by
    apply Fin.ext
    dsimp [k]
    omega
  simpa only [heq] using orderedContextStep_checked_block_3264 k

private theorem orderedContextStep_checked_all (i : OrderedId) (left : Bool) :
    orderedContextStepCheck i left := by
  have h := orderedContextStep_checked_all_pair i
  cases left
  · exact h.1
  · exact h.2

theorem ordered_rows_bind_all_histories (a : List Bool) :
    orderedContextSet (a.foldl orderedContextNext orderedInitialContextId) =
      orderedActualContext a := by
  apply finite_ordered_rows_bind_all_histories
  · exact ordered_initial_context_set
  · intro i left
    exact orderedContextSet_next_relationStep i left
      (orderedContextStep_checked_all i left)

theorem ordered_actualPairWord_witness
    (a : List Bool) (p : OrderedTriple)
    (hp : p ∈ orderedContextFinset
      (a.foldl orderedContextNext orderedInitialContextId)) :
    ∃ w : PairWord,
      w.map Prod.fst = a ∧
      Trace zeroStateId w p.equalityId ∧
      R148BoundaryObserver.leftRun (w.map Prod.snd) =
        boundarySubset p.boundaryId ∧
      orderTagRead orderEqual w = p.orderTag := by
  have hmem : orderedNodeOf p ∈
      orderedContextSet (a.foldl orderedContextNext orderedInitialContextId) :=
    ⟨p, hp, rfl⟩
  rw [ordered_rows_bind_all_histories] at hmem
  simpa [orderedNodeOf] using
    ((mem_orderedActualContext_iff a (orderedNodeOf p)).mp hmem)

/-! The actual-address entry point.  The finite row is read along the actual
    left prefix, while the boundary and comparison decoration are retained
    from the same actual pair prefix. -/
theorem ordered_actual_equal_prefix_context
    {d e : Digits} (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode d = originalCode e) (n : ℕ) :
    ∃ j : Fin 128,
      (⟨j,
        R148BoundaryObserver.leftRun
          (List.ofFn (fun i : Fin n => e i.val)),
        orderTagRead orderEqual (pairPrefixAt d e 0 n)⟩ :
          OrderedContextNode) ∈
        orderedContextSet
          ((List.ofFn (fun i : Fin n => d i.val)).foldl
            orderedContextNext orderedInitialContextId) ∧
      nativeState j = actualState d e n := by
  let dPrefix : List Bool := List.ofFn (fun i : Fin n => d i.val)
  let ePrefix : List Bool := List.ofFn (fun i : Fin n => e i.val)
  obtain ⟨j, ht, hj⟩ := actual_equal_prefix_trace hd he hcode n
  have hleft : (pairPrefixAt d e 0 n).map Prod.fst = dPrefix := by
    simp [dPrefix, pairPrefixAt, List.map_ofFn, Function.comp_def]
  have hright :
      R148BoundaryObserver.leftRun ((pairPrefixAt d e 0 n).map Prod.snd) =
        R148BoundaryObserver.leftRun ePrefix := by
    simp [ePrefix, pairPrefixAt, List.map_ofFn, Function.comp_def]
  have hordered :
      (⟨j, R148BoundaryObserver.leftRun ePrefix,
        orderTagRead orderEqual (pairPrefixAt d e 0 n)⟩ :
          OrderedContextNode) ∈ orderedActualContext dPrefix := by
    apply (mem_orderedActualContext_iff dPrefix _).mpr
    exact ⟨pairPrefixAt d e 0 n, hleft, ht, hright, rfl⟩
  refine ⟨j, ?_, hj⟩
  rw [ordered_rows_bind_all_histories dPrefix]
  exact hordered

/-! The same literal-row witness also realizes the two complete original
    addresses attached to its terminal equality state.  The zero-origin
    hypothesis is essential for the equal-code conclusion. -/
theorem ordered_actualPairWord_realizes_full_addresses
    (a : List Bool) (p : OrderedTriple)
    (hp : p ∈ orderedContextFinset
      (a.foldl orderedContextNext orderedInitialContextId)) :
    ∃ w : PairWord,
      w.map Prod.fst = a ∧
      Trace zeroStateId w p.equalityId ∧
      R148BoundaryObserver.leftRun (w.map Prod.snd) =
        boundarySubset p.boundaryId ∧
      orderTagRead orderEqual w = p.orderTag ∧
      Admissible
        (RauzyN4.prefixLeft w
          (RauzyN4.R148EqualityTailData.tailDigitL p.equalityId)) ∧
      Admissible
        (RauzyN4.prefixRight w
          (RauzyN4.R148EqualityTailData.tailDigitR p.equalityId)) ∧
      originalCode
          (RauzyN4.prefixRight w
            (RauzyN4.R148EqualityTailData.tailDigitR p.equalityId)) =
        originalCode
          (RauzyN4.prefixLeft w
            (RauzyN4.R148EqualityTailData.tailDigitL p.equalityId)) := by
  obtain ⟨w, ha, ht, hB, hc⟩ :=
    ordered_actualPairWord_witness a p hp
  refine ⟨w, ha, ht, hB, hc, ?_⟩
  exact
    RauzyN4.R148EqualityTailRealization.zero_initial_trace_realizes_same_point ht

end RauzyN4.R148OrderedContextStep
