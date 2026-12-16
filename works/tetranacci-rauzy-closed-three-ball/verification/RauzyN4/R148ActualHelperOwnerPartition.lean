import RauzyN4.R148ActualBad1HelperSafety
import RauzyN4.R148ActualBad2HelperSafety
import RauzyN4.R148ActualBad2RequesterUniqueness
import RauzyN4.R148ActualStoppingSourceSeed

/-!
Actual all-q ownership of the two fixed helper rules.

UNCOMPILED WORKSPACE CANDIDATE, 2026-10-22.  This author has not run Lean,
lake, native, audit, or lease, and has not written to the n4 source tree.

`H1` and `H2` below are the literal two rules on actual complete block lists
and their actual ordered GI fold.  In particular, no caller supplies safety,
incoming uniqueness, ownership, a representative history, or a point address.

The partition is a partition of actual complete-cell LABELS.  It makes no
claim that geometric helper cells are pairwise disjoint, that points have
unique symbolic addresses, or that intermediate supports have zero contact.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualHelperOwnerPartition

open OriginalStopping
open R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open R148ActualStoppingSourceSeed R148ActualOriginalPredecessorOrder
open R148ActualBad2HelperRealization R148ActualBad2HelperSafety
open R148ActualBad2RequesterUniqueness R148Bad2HelperQuotientSemantics
open R148GIOrderedHistoryData

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- The literal actual ordered GI fold of a complete stopping word. -/
def actualL1 (p : Blocks) : Fin 3270 :=
  ((word p).map Prod.fst).foldl orderedContextNext orderedInitialContextId

/-- The ambient actual safe set used by both helper rules. -/
def actualU : Set stablePlane := interior (planeTranslate 0)

/-- The fixed Bad1 request.  Both cells have the same actual parent. -/
def H1 (q : ℕ) (z h : Blocks) : Prop :=
  ∃ p : Blocks, (word p).length = q ∧ actualL1 p = (2355 : Fin 3270) ∧
    z = p ++ [1] ∧ h = p ++ [2]

/-- The fixed Bad2 request, using GO's actual complete helper relation. -/
def H2 (q : ℕ) (z h : Blocks) : Prop :=
  ∃ p b : Blocks, (word p).length = q ∧ actualL1 p = (2472 : Fin 3270) ∧
    ActualBad2Helper p b ∧ z = p ++ [0] ∧ h = b ++ [0]

/-- Exactly the two fixed actual helper rules. -/
def H (q : ℕ) (z h : Blocks) : Prop := H1 q z h ∨ H2 q z h

/-- An actual primitive-new label is active exactly when it has no incoming
fixed request. -/
def Active (q : ℕ) (z : Blocks) : Prop :=
  primitiveNew actualU q z ∧ ¬ ∃ r : Blocks, H q r z

/-- The owner's own label together with the labels requested by that owner. -/
def support (q : ℕ) (z : Blocks) : Set Blocks :=
  {v | v = z ∨ H q z v}

/-- The labels added at an original slot.  Inactive slots add no labels. -/
def slotLabels (q : ℕ) (z : Blocks) : Set Blocks :=
  {v | Active q z ∧ v ∈ support q z}

/-- One actual owner slot adds the entire whole cell of each owned label. -/
def ownedCell (q : ℕ) (z : Blocks) : Set stablePlane :=
  ⋃ v ∈ slotLabels q z, planeCell v

/-- The entire actual primitive-new cell union. -/
def primitiveCellUnion (q : ℕ) : Set stablePlane :=
  ⋃ v ∈ {v : Blocks | primitiveNew actualU q v}, planeCell v

/-- The literal result after all active owner slots, with the old safe core. -/
def terminalUnion (q : ℕ) : Set stablePlane :=
  safeCore actualU q ∪ ⋃ z : Blocks, ownedCell q z

/-- The Bad2 quotient spelling is definitionally the same actual GI fold. -/
theorem actualL1_eq_bad2L1Fold (p : Blocks) :
    actualL1 p = bad2L1Fold ((word p).map Prod.fst) := by
  have hstep :
      R148Bad2HelperQuotientData.bad2ActualOrderedContextNext =
        orderedContextNext := by
    funext i bit
    rfl
  simp only [actualL1, bad2L1Fold, hstep]

private theorem append_singleton_eq_iff
    {p r : Blocks} {c d : Coloured.Colour} :
    p ++ [c] = r ++ [d] ↔ p = r ∧ c = d := by
  constructor
  · intro h
    have hpr : p = r := by
      simpa using congrArg List.dropLast h
    subst r
    exact ⟨rfl, by simpa using List.append_cancel_left h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem boolLexLT_not_self (a : List Bool) : ¬ boolLexLT a a := by
  induction a with
  | nil => simp [boolLexLT]
  | cons b a ih =>
    cases b <;>
      simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using ih

private theorem actualOriginalLT_not_self (a : List Bool) :
    ¬ actualOriginalLT a a := by
  intro h
  rcases h with hlen | ⟨_, hlex⟩
  · exact (Nat.lt_irrefl _) hlen
  · exact boolLexLT_not_self _ hlex

/-- GO records the genuine strict order of the parents.  Equal suffixes
retain this order because their actual equal-length prefixes are distinct.
The proof uses the public actual append-order theorem, not a block-list
lexicographic surrogate. -/
theorem actual_bad2_zero_children_later
    (p b : Blocks) (hb : ActualBad2Helper p b) :
    actualPairWordLT (word (p ++ [0])) (word (b ++ [0])) := by
  let a : List Bool := pairRightAddress (word p)
  let c : List Bool := pairRightAddress (word b)
  have hlen : c.length = a.length := by
    dsimp [a, c, pairRightAddress]
    simpa only [List.length_map] using hb.sameLength
  have hparent : actualOriginalLT a c := hb.later
  have hne : c ≠ a := by
    intro heq
    apply actualOriginalLT_not_self a
    simpa only [heq] using hparent
  have hsign : rightVsRootLexSign a c = (1 : Int) :=
    (rightVsRootLexSign_eq_one_iff a c).2
      ((actualOriginalLT_of_length_eq_iff hlen.symm).1 hparent)
  have hchild :=
    (actualOriginalLT_append_iff_of_prefix_ne
      (root := c) (right := a)
      (tail := pairRightAddress (word ([0] : Blocks)))
      (left := pairRightAddress (word ([0] : Blocks)))
      hlen hne).2 (Or.inr ⟨rfl, hsign⟩)
  simpa only [actualPairWordLT, word_append, pairRightAddress_append, a, c]
    using hchild

/-- Every occurrence of the fixed Bad1 rule is available without a supplied
safety or stopping certificate. -/
theorem actual_bad1_rule (p : Blocks)
    (hfold : actualL1 p = (2355 : Fin 3270)) :
    H1 (word p).length (p ++ [1]) (p ++ [2]) :=
  ⟨p, rfl, hfold, rfl, rfl⟩

/-- Every occurrence of the fixed Bad2 rule constructs exactly one actual
helper label.  No helper or right-state witness is supplied by the caller. -/
theorem actual_bad2_rule_existsUnique (p : Blocks)
    (hfold : actualL1 p = (2472 : Fin 3270)) :
    ∃! h : Blocks, H2 (word p).length (p ++ [0]) h := by
  have hleft : bad2L1Fold ((word p).map Prod.fst) = (2472 : Fin 3270) :=
    (actualL1_eq_bad2L1Fold p).symm.trans hfold
  obtain ⟨b, hb, huniq⟩ := actual_bad2_helper_existsUnique p hleft
  refine ⟨b ++ [0], ⟨p, b, rfl, hfold, hb, rfl, rfl⟩, ?_⟩
  intro h hh
  obtain ⟨r, c, _, _, hrc, hs, ht⟩ := hh
  have hrp : r = p := (append_singleton_eq_iff.mp hs.symm).1
  subst r
  have hcb : c = b := huniq c hrc
  exact ht.trans (congrArg (fun t : Blocks => t ++ [0]) hcb)

/-- Every fixed request starts and ends in the actual primitive-new domain,
and its helper lies strictly later in the actual original word order. -/
theorem actual_helper_request_primitiveNew_and_later
    {q : ℕ} {z h : Blocks} (hreq : H q z h) :
    primitiveNew actualU q z ∧ primitiveNew actualU q h ∧
      actualPairWordLT (word z) (word h) := by
  rcases hreq with h1 | h2
  · obtain ⟨p, hpq, hfold, hz, hh⟩ := h1
    subst z
    subst h
    have hactual :=
      R148ActualBad1HelperSafety.actual_bad1_primitive_new_and_later p hfold
    simpa only [actualU, hpq] using hactual
  · obtain ⟨p, b, hpq, hfold, hb, hz, hh⟩ := h2
    subst z
    subst h
    have hpStop : StopsAt q p := by
      simpa only [hpq] using hb.sameStoppingLayer.1
    have hbStop : StopsAt q b := by
      simpa only [hpq] using hb.sameStoppingLayer.2
    have hbLen : (word b).length = q := hb.sameLength.trans hpq
    have hbFold :
        ((word b).map Prod.fst).foldl orderedContextNext
          orderedInitialContextId = (2460 : Fin 3270) := by
      change actualL1 b = (2460 : Fin 3270)
      rw [actualL1_eq_bad2L1Fold b]
      exact hb.rightL1
    exact ⟨actual_fold2472_zero_child_primitiveNew p hpStop hpq hfold,
      actual_fold2460_zero_child_primitiveNew b hbStop hbLen hbFold,
      actual_bad2_zero_children_later p b hb⟩

/-- A target label has only one incoming actual requester across BOTH rules. -/
theorem actual_helper_incoming_unique
    {q : ℕ} {z z' h : Blocks} (hz : H q z h) (hz' : H q z' h) :
    z = z' := by
  rcases hz with hz1 | hz2
  · obtain ⟨p, _, _, hs, ht⟩ := hz1
    rcases hz' with hz1' | hz2'
    · obtain ⟨r, _, _, hs', ht'⟩ := hz1'
      have hpr : p = r := (append_singleton_eq_iff.mp (ht.symm.trans ht')).1
      exact hs.trans ((congrArg (fun t : Blocks => t ++ [1]) hpr).trans hs'.symm)
    · obtain ⟨r, b, _, _, _, _, ht'⟩ := hz2'
      have h20 : (2 : Coloured.Colour) = 0 :=
        (append_singleton_eq_iff.mp (ht.symm.trans ht')).2
      exact False.elim ((by decide : (2 : Coloured.Colour) ≠ 0) h20)
  · obtain ⟨p, b, _, _, hb, hs, ht⟩ := hz2
    rcases hz' with hz1' | hz2'
    · obtain ⟨r, _, _, _, ht'⟩ := hz1'
      have h02 : (0 : Coloured.Colour) = 2 :=
        (append_singleton_eq_iff.mp (ht.symm.trans ht')).2
      exact False.elim ((by decide : (0 : Coloured.Colour) ≠ 2) h02)
    · obtain ⟨r, c, _, _, hc, hs', ht'⟩ := hz2'
      have hbc : b = c := (append_singleton_eq_iff.mp (ht.symm.trans ht')).1
      subst c
      have hpr : p = r := actual_bad2_incoming_requester_unique p r b hb hc
      exact hs.trans ((congrArg (fun t : Blocks => t ++ [0]) hpr).trans hs'.symm)

/-- An actual helper target cannot itself be a trigger of either fixed rule. -/
theorem actual_helper_not_trigger
    {q : ℕ} {z h : Blocks} (hreq : H q z h) :
    ¬ ∃ v : Blocks, H q h v := by
  rcases hreq with h1 | h2
  · obtain ⟨p, _, _, _, hh⟩ := h1
    rintro ⟨v, hv⟩
    rcases hv with hv1 | hv2
    · obtain ⟨r, _, _, hs, _⟩ := hv1
      have h21 : (2 : Coloured.Colour) = 1 :=
        (append_singleton_eq_iff.mp (hh.symm.trans hs)).2
      exact (by decide : (2 : Coloured.Colour) ≠ 1) h21
    · obtain ⟨r, c, _, _, _, hs, _⟩ := hv2
      have h20 : (2 : Coloured.Colour) = 0 :=
        (append_singleton_eq_iff.mp (hh.symm.trans hs)).2
      exact (by decide : (2 : Coloured.Colour) ≠ 0) h20
  · obtain ⟨p, b, _, _, hb, _, hh⟩ := h2
    rintro ⟨v, hv⟩
    rcases hv with hv1 | hv2
    · obtain ⟨r, _, _, hs, _⟩ := hv1
      have h01 : (0 : Coloured.Colour) = 1 :=
        (append_singleton_eq_iff.mp (hh.symm.trans hs)).2
      exact (by decide : (0 : Coloured.Colour) ≠ 1) h01
    · obtain ⟨r, c, _, hrfold, _, hs, _⟩ := hv2
      have hbr : b = r := (append_singleton_eq_iff.mp (hh.symm.trans hs)).1
      have hb2472 : bad2L1Fold ((word b).map Prod.fst) = (2472 : Fin 3270) :=
        (actualL1_eq_bad2L1Fold b).symm.trans (by simpa only [hbr] using hrfold)
      exact actual_bad2_helper_not_bad2_root p b hb hb2472

/-- Every actual request is made from an active slot. -/
theorem actual_helper_source_active
    {q : ℕ} {z h : Blocks} (hreq : H q z h) : Active q z := by
  refine ⟨(actual_helper_request_primitiveNew_and_later hreq).1, ?_⟩
  rintro ⟨r, hr⟩
  exact actual_helper_not_trigger hr ⟨h, hreq⟩

/-- Every actual helper is inactive at its own original slot. -/
theorem actual_helper_target_not_active
    {q : ℕ} {z h : Blocks} (hreq : H q z h) : ¬ Active q h := by
  intro hh
  exact hh.2 ⟨z, hreq⟩

/-- Every label in an active support is actual primitive-new. -/
theorem actual_active_support_primitiveNew
    {q : ℕ} {z v : Blocks} (hz : Active q z) (hv : v ∈ support q z) :
    primitiveNew actualU q v := by
  rcases hv with heq | hreq
  · simpa only [heq] using hz.1
  · exact (actual_helper_request_primitiveNew_and_later hreq).2.1

/-- A label in two active supports has the same actual owner. -/
theorem actual_support_owner_unique
    {q : ℕ} {z z' v : Blocks}
    (hz : Active q z) (hz' : Active q z')
    (hv : v ∈ support q z) (hv' : v ∈ support q z') : z = z' := by
  rcases hv with heq | hreq
  · rcases hv' with heq' | hreq'
    · exact heq.symm.trans heq'
    · exact False.elim (hz.2 ⟨z', by simpa only [heq] using hreq'⟩)
  · rcases hv' with heq' | hreq'
    · exact False.elim (hz'.2 ⟨z, by simpa only [heq'] using hreq⟩)
    · exact actual_helper_incoming_unique hreq hreq'

/-- All actual primitive-new labels, including those with no outgoing helper,
have exactly one active owner.  There is no caller ownership hypothesis. -/
theorem actual_primitiveNew_has_unique_active_owner
    {q : ℕ} {v : Blocks} (hv : primitiveNew actualU q v) :
    ∃! z : Blocks, Active q z ∧ v ∈ support q z := by
  classical
  by_cases hin : ∃ z : Blocks, H q z v
  · obtain ⟨z, hzv⟩ := hin
    have hz : Active q z := actual_helper_source_active hzv
    refine ⟨z, ⟨hz, Or.inr hzv⟩, ?_⟩
    intro z' hz'
    exact actual_support_owner_unique hz'.1 hz hz'.2 (Or.inr hzv)
  · have hvActive : Active q v := ⟨hv, hin⟩
    refine ⟨v, ⟨hvActive, Or.inl rfl⟩, ?_⟩
    intro z hz
    exact actual_support_owner_unique hz.1 hvActive hz.2 (Or.inl rfl)

/-- Distinct active supports are disjoint as sets of actual cell LABELS. -/
theorem actual_active_supports_disjoint
    {q : ℕ} {z z' : Blocks}
    (hz : Active q z) (hz' : Active q z') (hne : z ≠ z') :
    Disjoint (support q z) (support q z') := by
  apply Set.disjoint_left.mpr
  intro v hv hv'
  exact hne (actual_support_owner_unique hz hz' hv hv')

/-- The family of all active supports covers exactly the actual primitive-new
label set, with no restriction to a finite profile or a representative word. -/
theorem actual_active_support_label_union (q : ℕ) :
    (⋃ z : {z : Blocks // Active q z}, support q z.1) =
      {v : Blocks | primitiveNew actualU q v} := by
  ext v
  constructor
  · intro hv
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hv
    exact actual_active_support_primitiveNew z.2 hz
  · intro hv
    obtain ⟨z, ⟨hz, hs⟩, _⟩ := actual_primitiveNew_has_unique_active_owner hv
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hs⟩

theorem actual_slotLabels_of_active
    {q : ℕ} {z : Blocks} (hz : Active q z) : slotLabels q z = support q z := by
  ext v
  simp only [slotLabels, Set.mem_setOf_eq, hz, true_and]

theorem actual_slotLabels_of_not_active
    {q : ℕ} {z : Blocks} (hz : ¬ Active q z) : slotLabels q z = ∅ := by
  ext v
  simp only [slotLabels, Set.mem_setOf_eq, hz, false_and, Set.mem_empty_iff_false]

/-- The helper's original slot is literally skipped; its label was included
in its unique active owner's support. -/
theorem actual_helper_original_slot_skipped
    {q : ℕ} {z h : Blocks} (hreq : H q z h) :
    slotLabels q h = ∅ ∧ h ∈ slotLabels q z := by
  exact ⟨actual_slotLabels_of_not_active (actual_helper_target_not_active hreq),
    actual_helper_source_active hreq, Or.inr hreq⟩

/-- Adding the active owner labels at the original slots preserves exactly
the actual primitive-new label family. -/
theorem actual_slot_label_union (q : ℕ) :
    (⋃ z : Blocks, slotLabels q z) = {v : Blocks | primitiveNew actualU q v} := by
  ext v
  constructor
  · intro hv
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hv
    exact actual_active_support_primitiveNew hz.1 hz.2
  · intro hv
    obtain ⟨z, ⟨hz, hs⟩, _⟩ := actual_primitiveNew_has_unique_active_owner hv
    exact Set.mem_iUnion.mpr ⟨z, hz, hs⟩

/-- The whole-cell union of all owner slots is precisely the union of every
actual primitive-new whole cell.  Label uniqueness does not assert that the
underlying whole cells are pairwise disjoint. -/
theorem actual_owned_cell_union_eq_primitive_cell_union (q : ℕ) :
    (⋃ z : Blocks, ownedCell q z) = primitiveCellUnion q := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hxz⟩ := Set.mem_iUnion.mp hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hxz
    have hprimitive : primitiveNew actualU q v :=
      actual_active_support_primitiveNew hv.1 hv.2
    exact Set.mem_iUnion₂.mpr ⟨v, hprimitive, hxv⟩
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨z, ⟨hz, hs⟩, _⟩ := actual_primitiveNew_has_unique_active_owner hv
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion₂.mpr ⟨v, ⟨hz, hs⟩, hxv⟩⟩

/-- The actual source-seed union is exactly the previous safe core.  This is
the GJ sourceSeed/refined-cover identity, with its actual finite safe layer. -/
theorem actual_source_seed_cover_eq_safeCore (q : ℕ) :
    selectedLayer (sourceSeedWords actualU q) = safeCore actualU q := by
  classical
  change selectedLayer (refinedWords (safeWords actualU q) (q + 1)) =
    selectedLayer (safeWords actualU q)
  apply refined_cover_eq q (q + 1) (Nat.le_succ q) (safeWords actualU q)
  intro b hb
  exact (Finset.mem_filter.mp hb).1

/-- The actual safe successor layer consists of the real source seed and
the primitive-new domain. -/
theorem actual_safeCore_succ_eq_old_union_primitive (q : ℕ) :
    safeCore actualU (q + 1) = safeCore actualU q ∪ primitiveCellUnion q := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    have hvStop : StopsAt (q + 1) v :=
      (mem_stoppingWords (q + 1) v).mp (Finset.mem_filter.mp hv).1
    have hvSafe : planeCell v ⊆ actualU := (Finset.mem_filter.mp hv).2
    by_cases hseed : sourceSeed actualU q v
    · apply Or.inl
      rw [← actual_source_seed_cover_eq_safeCore q]
      exact Set.mem_iUnion₂.mpr
        ⟨v, (mem_sourceSeedWords_iff actualU q hvStop).2 hseed, hxv⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨v, ⟨hvStop, hvSafe, hseed⟩, hxv⟩)
  · rintro (hx | hx)
    · exact safeCore_monotone actualU (Nat.le_succ q) hx
    · obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr
        ⟨v, Finset.mem_filter.mpr
          ⟨(mem_stoppingWords (q + 1) v).mpr hv.1, hv.2.1⟩, hxv⟩

/-- The actual owner/skip terminal union equals the actual safe successor
core, for every q.  This is a final union identity, not an assertion about
attachments or zero contact at intermediate original slots. -/
theorem actual_owner_terminal_union_eq_safeCore_succ (q : ℕ) :
    terminalUnion q = safeCore actualU (q + 1) := by
  unfold terminalUnion
  rw [actual_owned_cell_union_eq_primitive_cell_union]
  exact (actual_safeCore_succ_eq_old_union_primitive q).symm

end RauzyN4.R148ActualHelperOwnerPartition
