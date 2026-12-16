import RauzyN4.R148ActualHelperOwnerPartition
import RauzyN4.R148ActualBad2ShortestNewContact
import RauzyN4.R148ActualBad1HelperContactClassification

/-!
UNCOMPILED WORKSPACE CANDIDATE.  No Lean/lake/native/audit/lease run.

For either fixed actual helper rule, a helper moved to its active requester's
slot has empty whole-cell intersection with the ENTIRE ownedCell of every
strictly intermediate active original slot.  The actual H1/H2/H relation,
actual primitive-new domain, actual word order and actual whole sets are
retained throughout.  No caller contact classifier or support-length premise
is supplied.

The Bad2 proof first derives the exact length of every intermediate support
member, then consumes the actual shortest-new-contact theorem.  The Bad1
proof consumes its complete actual primitive-new contact classification.
Both endpoint cases use the actual unique active owner; the late Bad1 case
uses the classifier's final-colour exclusions to prove that it owns itself.

All imported owner/contact candidates remain pending the owning root's Lean
and native acceptance.  This source proves no attachment connectivity,
fundamental-group image statement, or ball conclusion.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualHelperIntervalNoninterference

open OriginalStopping
open R148ActualOriginalPredecessorOrder R148ActualStoppingSourceSeed
open R148ActualHelperOwnerPartition R148ActualBad2HelperRealization

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem boolBitLT_trans_local
    {a b c : Bool} (hab : boolBitLT a b) (hbc : boolBitLT b c) :
    boolBitLT a c := by
  rcases hab with ⟨_, hb⟩
  rcases hbc with ⟨hb', _⟩
  have hfalse : (true : Bool) = false := hb.symm.trans hb'
  cases hfalse

private theorem boolBitLT_asymm_local
    {a b : Bool} (hab : boolBitLT a b) : ¬ boolBitLT b a := by
  intro hba
  rcases hab with ⟨_, hb⟩
  rcases hba with ⟨hb', _⟩
  have hfalse : (true : Bool) = false := hb.symm.trans hb'
  cases hfalse

private theorem actualOriginalLT_trans_local
    {a b c : List Bool}
    (hab : actualOriginalLT a b) (hbc : actualOriginalLT b c) :
    actualOriginalLT a c := by
  rcases hab with habLen | ⟨habLen, habLex⟩
  · rcases hbc with hbcLen | ⟨hbcLen, _⟩
    · exact Or.inl (Nat.lt_trans habLen hbcLen)
    · exact Or.inl (by omega)
  · rcases hbc with hbcLen | ⟨hbcLen, hbcLex⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨habLen.trans hbcLen,
        List.lex_trans boolBitLT_trans_local habLex hbcLex⟩

private theorem actualPairWordLT_trans_local
    {a b c : PairWord}
    (hab : actualPairWordLT a b) (hbc : actualPairWordLT b c) :
    actualPairWordLT a c :=
  actualOriginalLT_trans_local hab hbc

private theorem actualPairWordLT_irrefl_local (a : PairWord) :
    ¬ actualPairWordLT a a := by
  intro haa
  rcases haa with hlen | ⟨_, hlex⟩
  · exact (Nat.lt_irrefl _) hlen
  · exact List.lex_asymm boolBitLT_asymm_local hlex hlex

private theorem actualPairWordLT_length_le_local
    {a b : PairWord} (hab : actualPairWordLT a b) :
    a.length ≤ b.length := by
  rcases hab with hlen | ⟨hlen, _⟩
  · simpa only [pairRightAddress, List.length_map] using Nat.le_of_lt hlen
  · apply le_of_eq
    simpa only [pairRightAddress, List.length_map] using hlen

private theorem append_colour_length_local (p : Blocks) (c : Coloured.Colour) :
    (word (p ++ [c])).length = (word p).length + c.val + 1 := by
  rw [word_append]
  simp only [word, List.append_nil, List.length_append, returnWord_length, Nat.add_assoc]

private theorem bad1_source_length
    {q : ℕ} {z h : Blocks} (hreq : H1 q z h) :
    (word z).length = q + 2 := by
  obtain ⟨p, hpq, _, hz, _⟩ := hreq
  rw [hz, append_colour_length_local]
  change (word p).length + 1 + 1 = q + 2
  omega

private theorem bad2_endpoint_lengths
    {q : ℕ} {z h : Blocks} (hreq : H2 q z h) :
    (word z).length = q + 1 ∧ (word h).length = q + 1 := by
  obtain ⟨p, b, hpq, _, hb, hz, hh⟩ := hreq
  constructor
  · rw [hz, append_colour_length_local]
    change (word p).length + 0 + 1 = q + 1
    omega
  · rw [hh, append_colour_length_local]
    change (word b).length + 0 + 1 = q + 1
    have hsame := hb.sameLength
    omega

/-- H1 cannot be triggered at a shortest q+1 slot; H2 preserves that length.
This treats every member of a support, including a requested helper. -/
private theorem shortest_support_member_length
    {q : ℕ} {w v : Blocks}
    (hwlen : (word w).length = q + 1) (hv : v ∈ support q w) :
    (word v).length = q + 1 := by
  rcases hv with heq | hreq
  · simpa only [heq] using hwlen
  · rcases hreq with h1 | h2
    · have hlong := bad1_source_length h1
      omega
    · exact (bad2_endpoint_lengths h2).2

/-- Actual helpers are later than their owners, so an intermediate owner's
support member cannot precede the already earlier requester. -/
private theorem support_member_not_before_requester
    {q : ℕ} {z w v : Blocks}
    (hzw : actualPairWordLT (word z) (word w))
    (hv : v ∈ support q w) :
    ¬ actualPairWordLT (word v) (word z) := by
  intro hvz
  rcases hv with heq | hreq
  · subst v
    exact actualPairWordLT_irrefl_local (word z)
      (actualPairWordLT_trans_local hzw hvz)
  · have hwv := (actual_helper_request_primitiveNew_and_later hreq).2.2
    exact actualPairWordLT_irrefl_local (word z)
      (actualPairWordLT_trans_local hzw
        (actualPairWordLT_trans_local hwv hvz))

/-- Both moved endpoints have the requester as their unique active owner. -/
private theorem support_endpoint_conflict
    {q : ℕ} {z h w v : Blocks}
    (hreq : RauzyN4.R148ActualHelperOwnerPartition.H q z h) (hw : Active q w)
    (hzw : actualPairWordLT (word z) (word w))
    (hv : v ∈ support q w) (hend : v = z ∨ v = h) : False := by
  have hz : Active q z := actual_helper_source_active hreq
  have hvz : v ∈ support q z := by
    rcases hend with heq | heq
    · exact Or.inl heq
    · exact Or.inr (by simpa only [heq] using hreq)
  have hwz : w = z := actual_support_owner_unique hw hz hv hvz
  apply actualPairWordLT_irrefl_local (word z)
  simpa only [hwz] using hzw

private theorem no_incoming_of_helper_final_colour_exclusions
    {q : ℕ} {v : Blocks}
    (htwo : ∀ a : Blocks, v ≠ a ++ [2])
    (hzero : ∀ a : Blocks, v ≠ a ++ [0]) :
    ¬ ∃ a : Blocks, RauzyN4.R148ActualHelperOwnerPartition.H q a v := by
  rintro ⟨a, ha⟩
  rcases ha with h1 | h2
  · obtain ⟨p, _, _, _, hv⟩ := h1
    exact htwo p hv
  · obtain ⟨p, b, _, _, _, _, hv⟩ := h2
    exact hzero b hv

/-- For Bad2, every cell in the entire intermediate active support has the
shortest new length.  Its actual contact therefore belongs to one of the
requester's two owned endpoints, contradicting unique active ownership. -/
theorem actual_bad2_helper_interval_noninterference
    {q : ℕ} {z h w : Blocks}
    (hreq : H2 q z h) (hw : Active q w)
    (hzw : actualPairWordLT (word z) (word w))
    (hwh : actualPairWordLT (word w) (word h)) :
    planeCell h ∩ ownedCell q w = ∅ := by
  have hAll : RauzyN4.R148ActualHelperOwnerPartition.H q z h := Or.inr hreq
  have hendLen := bad2_endpoint_lengths hreq
  have hwlen : (word w).length = q + 1 := by
    have hleft := actualPairWordLT_length_le_local hzw
    have hright := actualPairWordLT_length_le_local hwh
    omega
  obtain ⟨p, b, hpq, _, hb, hz, hh⟩ := hreq
  subst z
  subst h
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨x, hxh, hxOwned⟩
  obtain ⟨v, hvSlot, hxv⟩ := Set.mem_iUnion₂.mp hxOwned
  have hvNew : primitiveNew actualU q v :=
    actual_active_support_primitiveNew hw hvSlot.2
  have hvlen : (word v).length = q + 1 :=
    shortest_support_member_length hwlen hvSlot.2
  have hend : v = p ++ [0] ∨ v = b ++ [0] :=
    R148ActualBad2ShortestNewContact.actual_bad2_shortest_primitive_new_contact
      p b v hb
      (by simpa only [actualU, hpq] using hvNew)
      (by simpa only [hpq] using hvlen)
      ⟨x, hxh, hxv⟩
  exact support_endpoint_conflict hAll hw hzw hvSlot.2 hend

/-- The full Bad1 contact classification handles every actual primitive-new
member of the intermediate support.  An intermediate owner's support cannot
precede the requester; the endpoints have the requester as unique owner; the
late colour-3 cell has no incoming helper rule and therefore owns itself
beyond the helper. -/
theorem actual_bad1_helper_interval_noninterference
    {q : ℕ} {z h w : Blocks}
    (hreq : H1 q z h) (hw : Active q w)
    (hzw : actualPairWordLT (word z) (word w))
    (hwh : actualPairWordLT (word w) (word h)) :
    planeCell h ∩ ownedCell q w = ∅ := by
  have hAll : RauzyN4.R148ActualHelperOwnerPartition.H q z h := Or.inl hreq
  obtain ⟨p, hpq, hfold, hz, hh⟩ := hreq
  subst z
  subst h
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨x, hxh, hxOwned⟩
  obtain ⟨v, hvSlot, hxv⟩ := Set.mem_iUnion₂.mp hxOwned
  have hvNew : primitiveNew actualU q v :=
    actual_active_support_primitiveNew hw hvSlot.2
  have hcontactCases :=
    R148ActualBad1HelperContactClassification.actual_bad1_helper_primitive_new_contact_classification
      p (by simpa only [actualL1] using hfold) v
      (by simpa only [actualU, hpq] using hvNew) ⟨x, hxh, hxv⟩
  rcases hcontactCases with hbefore | hz | hh | ⟨_, hafter, htwo, hzero⟩
  · exact support_member_not_before_requester hzw hvSlot.2 hbefore
  · exact support_endpoint_conflict hAll hw hzw hvSlot.2 (Or.inl hz)
  · exact support_endpoint_conflict hAll hw hzw hvSlot.2 (Or.inr hh)
  · have hvActive : Active q v :=
      ⟨hvNew, no_incoming_of_helper_final_colour_exclusions htwo hzero⟩
    have hwv : w = v :=
      actual_support_owner_unique hw hvActive hvSlot.2 (Or.inl rfl)
    have hvh : actualPairWordLT (word v) (word (p ++ [2])) := by
      simpa only [hwv] using hwh
    exact actualPairWordLT_irrefl_local (word v)
      (actualPairWordLT_trans_local hvh hafter)

/-- Every fixed actual helper has zero intersection with the entire owned
whole-cell support at every strictly intermediate active original slot. -/
theorem actual_helper_interval_noninterference
    {q : ℕ} {z h w : Blocks}
    (hreq : RauzyN4.R148ActualHelperOwnerPartition.H q z h) (hw : Active q w)
    (hzw : actualPairWordLT (word z) (word w))
    (hwh : actualPairWordLT (word w) (word h)) :
    planeCell h ∩ ownedCell q w = ∅ := by
  rcases hreq with h1 | h2
  · exact actual_bad1_helper_interval_noninterference h1 hw hzw hwh
  · exact actual_bad2_helper_interval_noninterference h2 hw hzw hwh

end RauzyN4.R148ActualHelperIntervalNoninterference
