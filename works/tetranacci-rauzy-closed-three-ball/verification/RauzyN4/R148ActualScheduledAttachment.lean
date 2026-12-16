import RauzyN4.R148ActualHelperIntervalNoninterference
import RauzyN4.R148ActualAllQPredecessorCutAtlas

/-!
UNCOMPILED WORKSPACE CANDIDATE, 2026-10-22.  The author has not run Lean,
lake, native, audit or lease and has not written to the n4 source tree.

The actual full scheduled predecessor union agrees with the actual full
ordinary predecessor union AFTER intersection with the ENTIRE current
active ownedCell.  Every earlier primitive-new label is accounted for by
its active owner, including helper labels whose own original slots skip.
The only extra scheduled cells are helpers whose original positions are
strictly later than the current active slot; GR removes their intersection
with the entire current support.

For a helper in the current support the ordinary cutoff remains the OWNER
word, not the helper's later original word.  `finiteCutOrdinaryAtlasBefore`
is the exact GQ endpoint atlas with this retained actual word cutoff.  Its
endpoint cell is the unique actual complete cell furnished by GQ; there is
no representative-word, finite-sample or point-address assumption.

All imported GR candidates remain subject to the owning root's acceptance.
No connectivity, pi1 image, all-q PC, or closed-ball conclusion is asserted.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualScheduledAttachment

open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open R148ActualStoppingSourceSeed R148ActualOriginalPredecessorOrder
open R148ActualHelperOwnerPartition R148ActualHelperIntervalNoninterference
open R148ActualOrderedEndpointWholeCell R148ActualAllQPredecessorCutAtlas
open R148EqualityTailData

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Old actual safe core and every strictly earlier actual primitive-new
whole cell.  The labels range over ALL complete Blocks. -/
def actualOrdinaryPrefix (q : ℕ) (w : Blocks) : Set stablePlane :=
  safeCore actualU q ∪
    ⋃ v ∈ {v : Blocks | primitiveNew actualU q v ∧
      actualPairWordLT (word v) (word w)}, planeCell v

/-- The actual old safe core and entire ownedCells of all strictly earlier
active owner slots, in the genuine original word order. -/
def actualScheduledPredecessorUnion (q : ℕ) (w : Blocks) : Set stablePlane :=
  safeCore actualU q ∪
    ⋃ z ∈ {z : Blocks | Active q z ∧
      actualPairWordLT (word z) (word w)}, ownedCell q z

/-- Precisely the helpers already pulled forward past their owners but not
yet at their original positions at the current active slot. -/
def actualAdvancedHelperUnion (q : ℕ) (w : Blocks) : Set stablePlane :=
  ⋃ h ∈ {h : Blocks | ∃ z : Blocks, RauzyN4.R148ActualHelperOwnerPartition.H q z h ∧
    actualPairWordLT (word z) (word w) ∧
    actualPairWordLT (word w) (word h)}, planeCell h

private theorem boolBitLT_trans_local
    {a b c : Bool} (hab : boolBitLT a b) (hbc : boolBitLT b c) :
    boolBitLT a c := by
  rcases hab with ⟨_, hb⟩
  rcases hbc with ⟨hb', _⟩
  have hfalse : (true : Bool) = false := hb.symm.trans hb'
  cases hfalse

private theorem actualPairWordLT_trans_local
    {a b c : PairWord}
    (hab : actualPairWordLT a b) (hbc : actualPairWordLT b c) :
    actualPairWordLT a c := by
  rcases hab with habLen | ⟨habLen, habLex⟩
  · rcases hbc with hbcLen | ⟨hbcLen, _⟩
    · exact Or.inl (Nat.lt_trans habLen hbcLen)
    · exact Or.inl (by omega)
  · rcases hbc with hbcLen | ⟨hbcLen, hbcLex⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨habLen.trans hbcLen,
        List.lex_trans boolBitLT_trans_local habLex hbcLex⟩

private theorem boolLexLT_trichotomy_of_length_eq
    {a b : List Bool} (hlen : a.length = b.length) :
    boolLexLT a b ∨ a = b ∨ boolLexLT b a := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => exact Or.inr (Or.inl rfl)
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          have htail : xs.length = ys.length := Nat.succ.inj hlen
          cases x <;> cases y
          · rcases ih htail with hlt | heq | hgt
            · exact Or.inl (by
                simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using hlt)
            · exact Or.inr (Or.inl (congrArg (List.cons false) heq))
            · exact Or.inr (Or.inr (by
                simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using hgt))
          · exact Or.inl (by
              simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff])
          · exact Or.inr (Or.inr (by
              simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff]))
          · rcases ih htail with hlt | heq | hgt
            · exact Or.inl (by
                simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using hlt)
            · exact Or.inr (Or.inl (congrArg (List.cons true) heq))
            · exact Or.inr (Or.inr (by
                simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using hgt))

private theorem actualOriginalLT_trichotomy (a b : List Bool) :
    actualOriginalLT a b ∨ a = b ∨ actualOriginalLT b a := by
  by_cases hab : a.length < b.length
  · exact Or.inl (Or.inl hab)
  by_cases hba : b.length < a.length
  · exact Or.inr (Or.inr (Or.inl hba))
  have hlen : a.length = b.length := by omega
  rcases boolLexLT_trichotomy_of_length_eq hlen with hlex | heq | hlex
  · exact Or.inr (Or.inr ((actualOriginalLT_of_length_eq_iff hlen.symm).2 hlex))
  · exact Or.inr (Or.inl heq)
  · exact Or.inl ((actualOriginalLT_of_length_eq_iff hlen).2 hlex)

private theorem diagonal_rebuild_right (u : PairWord) :
    DiagonalWord u → (u.map Prod.snd).map (fun a => (a, a)) = u := by
  induction u with
  | nil => intro _; rfl
  | cons a u ih =>
      intro hd
      have ha : a.1 = a.2 := hd a (by simp)
      have hu : DiagonalWord u := fun b hb => hd b (by simp [hb])
      have hhead : (a.2, a.2) = a := Prod.ext ha.symm rfl
      simp only [List.map_cons, hhead, ih hu]

private theorem stopping_label_eq_of_right_address_eq
    {q : ℕ} {a b : Blocks} (ha : StopsAt q a) (hb : StopsAt q b)
    (haddress : pairRightAddress (word a) = pairRightAddress (word b)) : a = b := by
  have hword : word a = word b := by
    calc
      word a = ((word a).map Prod.snd).map (fun bit => (bit, bit)) :=
        (diagonal_rebuild_right (word a) (word_diagonal a)).symm
      _ = ((word b).map Prod.snd).map (fun bit => (bit, bit)) :=
        congrArg (List.map (fun bit : Bool => (bit, bit))) haddress
      _ = word b := diagonal_rebuild_right (word b) (word_diagonal b)
  have hwhole : planeCell a = planeCell b := by
    rw [planeCell_eq_planeCylinder, planeCell_eq_planeCylinder, hword]
  by_contra hne
  obtain ⟨x, hx⟩ := (planeCell_interior_isPathConnected a).nonempty
  have hxb : x ∈ planeCell b := hwhole ▸ interior_subset hx
  exact Set.disjoint_left.mp
    (stopping_layer_non_invasion q a b
      ((mem_stoppingWords q a).mpr ha) ((mem_stoppingWords q b).mpr hb) hne)
    hx hxb

private theorem actual_slot_trichotomy
    {q : ℕ} {a b : Blocks} (ha : StopsAt q a) (hb : StopsAt q b) :
    actualPairWordLT (word a) (word b) ∨ a = b ∨
      actualPairWordLT (word b) (word a) := by
  rcases actualOriginalLT_trichotomy
      (pairRightAddress (word a)) (pairRightAddress (word b)) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (stopping_label_eq_of_right_address_eq ha hb heq))
  · exact Or.inr (Or.inr hgt)

/-- The GQ global ordinary predecessor union is exactly the old safe core
plus ALL earlier actual primitive-new whole cells.  In particular source
seeds remain present regardless of their own original positions. -/
theorem actual_ordinary_predecessor_union_eq_prefix (q : ℕ) (w : Blocks) :
    actualOrdinaryPredecessorUnionAt q w = actualOrdinaryPrefix q w := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    change actualOrdinaryPredecessorAt q w v at hv
    by_cases hseed : sourceSeed actualU q v
    · apply Or.inl
      rw [← actual_source_seed_cover_eq_safeCore q]
      exact Set.mem_iUnion₂.mpr
        ⟨v, (mem_sourceSeedWords_iff actualU q hv.1).2 hseed, hxv⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨v, ⟨⟨hv.1, hv.2.1, hseed⟩, hv.2.2.resolve_left hseed⟩, hxv⟩)
  · rintro (hx | hx)
    · rw [← actual_source_seed_cover_eq_safeCore q] at hx
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      have hvStop : StopsAt (q + 1) v :=
        (mem_stoppingWords (q + 1) v).mp (Finset.mem_filter.mp hv).1
      have hseed : sourceSeed actualU q v :=
        (mem_sourceSeedWords_iff actualU q hvStop).1 hv
      have hsafe : planeCell v ⊆ actualU :=
        (planeCell_cutAncestor_subset hvStop).trans hseed
      exact Set.mem_iUnion₂.mpr ⟨v, ⟨hvStop, hsafe, Or.inl hseed⟩, hxv⟩
    · obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr
        ⟨v, ⟨hv.1.1, hv.1.2.1, Or.inr hv.2⟩, hxv⟩

private theorem actual_ordinaryPrefix_subset_scheduled (q : ℕ) (w : Blocks) :
    actualOrdinaryPrefix q w ⊆ actualScheduledPredecessorUnion q w := by
  rintro x (hx | hx)
  · exact Or.inl hx
  · obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨z, ⟨hz, hsupport⟩, _⟩ :=
      actual_primitiveNew_has_unique_active_owner hv.1
    have hzw : actualPairWordLT (word z) (word w) := by
      rcases hsupport with hself | hreq
      · simpa only [hself] using hv.2
      · exact actualPairWordLT_trans_local
          (actual_helper_request_primitiveNew_and_later hreq).2.2 hv.2
    exact Or.inr (Set.mem_iUnion₂.mpr
      ⟨z, ⟨hz, hzw⟩, Set.mem_iUnion₂.mpr ⟨v, ⟨hz, hsupport⟩, hxv⟩⟩)

/-- Exact global accounting at an actual active slot: the only scheduled
extras beyond the complete ordinary prefix are genuine later helpers of
earlier owners.  A skipped helper already earlier than w is in the prefix
and remains covered by its own unique earlier active owner. -/
theorem actual_scheduled_predecessor_union_eq_prefix_union_advanced
    {q : ℕ} {w : Blocks} (hw : Active q w) :
    actualScheduledPredecessorUnion q w =
      actualOrdinaryPrefix q w ∪ actualAdvancedHelperUnion q w := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact Or.inl (Or.inl hx)
    · obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hxz
      rcases hv.2 with hself | hreq
      · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
          ⟨v, ⟨actual_active_support_primitiveNew hz.1 (Or.inl hself),
            by simpa only [hself] using hz.2⟩, hxv⟩))
      · have hvNew := (actual_helper_request_primitiveNew_and_later hreq).2.1
        by_cases hvw : actualPairWordLT (word v) (word w)
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨v, ⟨hvNew, hvw⟩, hxv⟩))
        · have hwv : actualPairWordLT (word w) (word v) := by
            rcases actual_slot_trichotomy hvNew.1 hw.1.1 with hlt | heq | hgt
            · exact (hvw hlt).elim
            · exact (hw.2 ⟨z, by simpa only [heq] using hreq⟩).elim
            · exact hgt
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨v, ⟨z, hreq, hz.2, hwv⟩, hxv⟩)
  · rintro (hx | hx)
    · exact actual_ordinaryPrefix_subset_scheduled q w hx
    · obtain ⟨h, ⟨z, hreq, hzw, _⟩, hxh⟩ := Set.mem_iUnion₂.mp hx
      have hz : Active q z := actual_helper_source_active hreq
      exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨z, ⟨hz, hzw⟩, Set.mem_iUnion₂.mpr ⟨h, ⟨hz, Or.inr hreq⟩, hxh⟩⟩)

/-- GR zero interference applies to the union of EVERY advanced helper and
the ENTIRE current owned support, including all helpers of the current slot. -/
theorem actual_advanced_helpers_inter_ownedCell_eq_empty
    {q : ℕ} {w : Blocks} (hw : Active q w) :
    actualAdvancedHelperUnion q w ∩ ownedCell q w = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨x, hxAdvanced, hxOwned⟩
  obtain ⟨h, ⟨z, hreq, hzw, hwh⟩, hxh⟩ := Set.mem_iUnion₂.mp hxAdvanced
  have hempty := actual_helper_interval_noninterference hreq hw hzw hwh
  have hxEmpty : x ∈ (∅ : Set stablePlane) := by
    rw [← hempty]
    exact ⟨hxh, hxOwned⟩
  exact hxEmpty

/-- The full scheduled attachment at EVERY actual active owner slot is its
ordinary attachment with the SAME owner-word cutoff, on the ENTIRE ownedCell.
This is a whole-set equality, with no additional geometric premise. -/
theorem actual_scheduled_whole_support_attachment_eq_ordinary
    {q : ℕ} {w : Blocks} (hw : Active q w) :
    ownedCell q w ∩ actualScheduledPredecessorUnion q w =
      ownedCell q w ∩ actualOrdinaryPredecessorUnionAt q w := by
  rw [actual_ordinary_predecessor_union_eq_prefix,
    actual_scheduled_predecessor_union_eq_prefix_union_advanced hw]
  ext x
  constructor
  · rintro ⟨hxOwned, hxOld | hxAdvanced⟩
    · exact ⟨hxOwned, hxOld⟩
    · have hxEmpty : x ∈ (∅ : Set stablePlane) := by
        rw [← actual_advanced_helpers_inter_ownedCell_eq_empty hw]
        exact ⟨hxAdvanced, hxOwned⟩
      exact hxEmpty.elim
  · rintro ⟨hxOwned, hxOld⟩
    exact ⟨hxOwned, Or.inl hxOld⟩

/-- GQ's finite endpoint atlas at an arbitrary actual original cutoff word.
The complete endpoint label is UNIQUE by GQ, and is retained to compare its
actual word with the owner cutoff.  In particular a later current helper
does not silently use its own later ordinary predecessor domain. -/
def finiteCutOrdinaryAtlasBefore (p w : Blocks) : Set stablePlane :=
  {y | ∃ t ∈ actualOrderedRow p, ∃ n : Fin 4,
    n.val + (rightPhaseAt t.equalityId).val < 4 ∧
      ∃ b : Blocks, ActualEndpointCompleteCell p t n.val b ∧
        actualOrdinaryPredecessorAt (word p).length w b ∧
        y ∈ endpointCutCarrier t n.val}

/-- At its own original position the retained-cutoff atlas is EXACTLY GQ's
existing ordinary finite cut atlas.  The new definition only allows the
cutoff to remain at an earlier owner when the current member is a helper. -/
theorem finiteCutOrdinaryAtlasBefore_self_eq (p : Blocks) (c : Coloured.Colour) :
    finiteCutOrdinaryAtlasBefore p (p ++ [c]) = finiteCutOrdinaryAtlas p c := by
  ext y
  constructor
  · rintro ⟨t, ht, n, hn, b, cert, hb, hy⟩
    exact ⟨t, ht, n, hn, (cert.predecessor c).mp hb, hy⟩
  · rintro ⟨t, ht, n, hn, hpred, hy⟩
    obtain ⟨b, cert, _⟩ :=
      ordered_endpoint_complete_cell_existsUnique p t ht n.val hn
    exact ⟨t, ht, n, hn, b, cert, (cert.predecessor c).mpr hpred, hy⟩

/-- Full GQ whole-contact census and its complete-cell realization give the
exact ordinary attachment for ANY actual cutoff, under one parent chart.
All GI entries, all legal returns and all source-seed labels are retained. -/
theorem actual_ordinary_before_attachment_eq_cut_atlas
    (p : Blocks) (c : Coloured.Colour) (w : Blocks) :
    planeCell (p ++ [c]) ∩ actualOrdinaryPredecessorUnionAt (word p).length w =
      wordHomeomorph (word p) ''
        (planeCell [c] ∩ finiteCutOrdinaryAtlasBefore p w) := by
  classical
  have hnew : planeCell (p ++ [c]) = wordHomeomorph (word p) '' planeCell [c] :=
    R148ActualRecursivePortAffine.planeCell_append p [c]
  ext x
  constructor
  · rintro ⟨hxNew, hxOld⟩
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hxOld
    change actualOrdinaryPredecessorAt (word p).length w b at hb
    obtain ⟨t, ht, n, hn, cert⟩ :=
      actual_child_whole_contact_has_ordered_endpoint p c b hb.1 ⟨x, hxNew, hxb⟩
    obtain ⟨y, hyNew, hxy⟩ := hnew ▸ hxNew
    obtain ⟨z, hzCarrier, hxz⟩ := cert.whole ▸ hxb
    have hzy : z = y := (wordHomeomorph (word p)).injective (hxz.trans hxy.symm)
    have hn4 : n < 4 := by omega
    refine ⟨y, ⟨hyNew, ?_⟩, hxy⟩
    refine ⟨t, ht, ⟨n, hn4⟩, hn, b, cert, hb, ?_⟩
    simpa only [hzy] using hzCarrier
  · rintro ⟨y, ⟨hyNew, t, ht, n, hn, b, cert, hb, hyCarrier⟩, rfl⟩
    refine ⟨?_, Set.mem_iUnion₂.mpr ⟨b, hb, ?_⟩⟩
    · rw [hnew]
      exact ⟨y, hyNew, rfl⟩
    · rw [cert.whole]
      exact ⟨y, hyCarrier, rfl⟩

/-- Exact union of the transported GQ atlases of EVERY label in the current
actual slot, always using the actual owner cutoff.  Each primitive-new member
has its own complete parent cut chart, including a helper with another parent.
No address or source label is selected or discarded by this definition. -/
def actualOwnedOrdinaryCutAtlas (q : ℕ) (w : Blocks) : Set stablePlane :=
  {x | ∃ v ∈ slotLabels q w, ∃ p : Blocks, ∃ c : Coloured.Colour,
    (word p).length = q ∧ v = p ++ [c] ∧
      x ∈ wordHomeomorph (word p) ''
        (planeCell [c] ∩ finiteCutOrdinaryAtlasBefore p w)}

/-- The full scheduled attachment is reduced to the WHOLE GQ endpoint atlas
family, at every actual active owner slot and every q.  The endpoint cutoff
remains w throughout, including when v is one of w's later owned helpers. -/
theorem actual_scheduled_whole_support_attachment_eq_cut_atlas
    {q : ℕ} {w : Blocks} (hw : Active q w) :
    ownedCell q w ∩ actualScheduledPredecessorUnion q w =
      actualOwnedOrdinaryCutAtlas q w := by
  rw [actual_scheduled_whole_support_attachment_eq_ordinary hw]
  ext x
  constructor
  · rintro ⟨hxOwned, hxOld⟩
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hxOwned
    have hvNew : primitiveNew actualU q v :=
      actual_active_support_primitiveNew hw hv.2
    obtain ⟨p, c, hvpc, hpq, _, _⟩ :=
      (primitiveNew_iff_explicit_prefix actualU q hvNew.1).mp hvNew
    refine ⟨v, hv, p, c, hpq, hvpc, ?_⟩
    rw [← actual_ordinary_before_attachment_eq_cut_atlas p c w]
    exact ⟨by simpa only [hvpc] using hxv, by simpa only [hpq] using hxOld⟩
  · rintro ⟨v, hv, p, c, hpq, hvpc, hx⟩
    rw [← actual_ordinary_before_attachment_eq_cut_atlas p c w] at hx
    refine ⟨Set.mem_iUnion₂.mpr ⟨v, hv, ?_⟩, ?_⟩
    · simpa only [hvpc] using hx.1
    · simpa only [hpq] using hx.2

end RauzyN4.R148ActualScheduledAttachment
