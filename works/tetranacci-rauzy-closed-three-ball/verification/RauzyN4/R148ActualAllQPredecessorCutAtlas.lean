import RauzyN4.R148ActualOrderedEndpointWholeCell

/-!
UNCOMPILED WORKSPACE RESEARCH CANDIDATE. No Lean/lake/native/audit/lease run.

Every genuine contact from a full threshold-|p|+1 cell to the complete child
p++[c] is placed in the GI row read from the actual complete parent p. Both
actual, arbitrary infinite address tails are retained. The output identifies
the ENTIRE right complete Blocks cell, not just the original contact point.

The ordinary safe/source-seed/original-order attachment is then exactly a
finite cut-frame atlas under ONE wordHomeomorph(word p). No caller-supplied
finite list, all-history hypothesis, owner, common prefix or topology is used.
No equality of the entire global predecessor union to a small literal union
is claimed. No finite 900/1116 table, owner schedule or PC is proved here.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualAllQPredecessorCutAtlas

open OriginalStopping BinaryRuns OriginalContextCandidateGeometry
open AffineCylinderInteriors
open R148CarryCoordinates
open R148EqualityTailData R148EqualityTailRealization
open R148AllHistoryContextSemantics R148CompleteStoppingClock
open R148ActualStoppingLayerHit R148ActualStoppingSourceSeed
open R148ActualOrderedEndpointWholeCell

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- The actual global ordinary predecessor predicate has no finite endpoint
restriction. Its entire union is generally much larger than a profile atlas. -/
def actualOrdinaryPredecessorDomain (p : OriginalStopping.Blocks)
    (c : Coloured.Colour) : Set OriginalStopping.Blocks :=
  {b | actualOrdinaryPredecessor p c b}

def actualOrdinaryPredecessorUnion (p : OriginalStopping.Blocks)
    (c : Coloured.Colour) : Set stablePlane :=
  ⋃ b ∈ actualOrdinaryPredecessorDomain p c, planeCell b

/-- The actual ordinary predecessor domain before choosing a cut chart.
The quantifier over complete Blocks is unrestricted. -/
def actualOrdinaryPredecessorAt (q : ℕ)
    (a b : OriginalStopping.Blocks) : Prop :=
  StopsAt (q + 1) b ∧
    planeCell b ⊆ interior (planeTranslate 0) ∧
    (sourceSeed (interior (planeTranslate 0)) q b ∨
      R148ActualOriginalPredecessorOrder.actualPairWordLT (word b) (word a))

def actualOrdinaryPredecessorUnionAt (q : ℕ)
    (a : OriginalStopping.Blocks) : Set stablePlane :=
  ⋃ b ∈ {b | actualOrdinaryPredecessorAt q a b}, planeCell b

/-- Finite GI triples and finite first-return choices. All candidate whole
carriers are kept; no frozen tailHit value is needed to define this atlas. -/
def finiteCutOrdinaryAtlas (p : OriginalStopping.Blocks)
    (c : Coloured.Colour) : Set stablePlane :=
  {y | ∃ t ∈ actualOrderedRow p, ∃ n : Fin 4,
    n.val + (rightPhaseAt t.equalityId).val < 4 ∧
      endpointOrdinaryPredecessor t c.val n.val ∧
      y ∈ endpointCutCarrier t n.val}

/-- Exact readback for the supplied infinite addresses.  In particular the
pair prefix here is never replaced by a representative history. -/
structure ActualAddressEndpointReadback (p : OriginalStopping.Blocks)
    (t : GI) (n : ℕ) (b : OriginalStopping.Blocks)
    (d e : Digits) : Prop where
  left : (pairPrefixAt d e 0 (word p).length).map Prod.fst =
    (word p).map Prod.fst
  trace : Trace zeroStateId (pairPrefixAt d e 0 (word p).length) t.equalityId
  boundary : R148BoundaryObserver.leftRun
      ((pairPrefixAt d e 0 (word p).length).map Prod.snd) =
    R148BoundarySubsetData.boundarySubset t.boundaryId
  order : R148OrderedHistorySemantics.orderTagRead
      R148OrderedHistorySemantics.orderEqual
      (pairPrefixAt d e 0 (word p).length) = t.orderTag
  phase : rightPhaseAt t.equalityId = phaseRun e (word p).length
  completeWord : word b =
    rightWord (pairPrefixAt d e 0 (word p).length) ++ returnWord n

private theorem leftWord_pairPrefix_swap (d e : Digits) (q : ℕ) :
    leftWord (pairPrefixAt d e 0 q) = rightWord (pairPrefixAt e d 0 q) := by
  simp [leftWord, rightWord, pairPrefixAt, List.map_ofFn, Function.comp_def]

private theorem word_with_new_return (p : OriginalStopping.Blocks)
    (c : Coloured.Colour) :
    word (p ++ [c]) = word p ++ returnWord c.val := by
  rw [word_append]
  simp only [word, List.append_nil]

/-- Reverse clock at q+1, read at the old cut q, for EVERY actual tail.
The phase-zero branch exposes the previous complete endpoint q. The other
branch uses the genuine cut-q clock inside the same complete block. -/
private theorem stopsAt_succ_return_form
    (q : ℕ) (b : OriginalStopping.Blocks) (hb : StopsAt (q + 1) b)
    (e tail : Digits) (he : Admissible e)
    (heq : e = prefixRight (word b) tail) :
    ∃ n : ℕ,
      word b = (word b).take q ++ returnWord n ∧
      n + (phaseRun e q).val < 4 ∧
      (word b).length = q + n + 1 := by
  have hlen := hb.length_lower
  have hbne : b ≠ [] := by
    intro hnil
    have hzero := hb.empty_iff.mp hnil
    omega
  have hprev : (word b.dropLast).length < q + 1 := hb.previous_lt hbne
  have hprev_le : (word b.dropLast).length ≤ q := by omega
  by_cases hcut : (word b.dropLast).length = q
  · have hdecomp := word_dropLast_decomposition b hbne
    have htake : (word b).take q = word b.dropLast := by
      calc
        (word b).take q =
            (word b.dropLast ++ returnWord (b.getLast hbne).val).take q := by
          rw [hdecomp]
        _ = word b.dropLast ++
            (returnWord (b.getLast hbne).val).take
              (q - (word b.dropLast).length) := by
          rw [List.take_append, List.take_of_length_le hprev_le]
        _ = word b.dropLast := by
          rw [hcut]
          simp
    have hphase : phaseRun e q = 0 := by
      rw [heq, hdecomp, prefixRight_append, ← hcut]
      exact phaseRun_complete_word b.dropLast _
    have hword : word b = (word b).take q ++ returnWord (b.getLast hbne).val := by
      rw [htake]
      exact hdecomp
    have hlength : (word b).length = q + (b.getLast hbne).val + 1 := by
      rw [hdecomp, List.length_append, hcut, returnWord_length]
      omega
    refine ⟨(b.getLast hbne).val, hword, ?_, hlength⟩
    rw [hphase]
    simpa using (b.getLast hbne).isLt
  · have hprev_lt : (word b.dropLast).length < q := by omega
    have hqpos : 0 < q := by omega
    have hstopq : StopsAt q b := by
      refine ⟨by omega, ?_, fun _ => hprev_lt⟩
      constructor
      · intro hnil
        exact (hbne hnil).elim
      · intro hzero
        omega
    let n : ℕ := (word b).length - (q + 1)
    have hrem : (word b).length - q = n + 1 := by
      dsimp [n]
      omega
    obtain ⟨hword, hallowed, _, _, _⟩ :=
      stopsAt_complete_clock hstopq hqpos e tail he heq
    have hword' : word b = (word b).take q ++ returnWord n := by
      rw [hrem, completion_of_pos (by omega)] at hword
      simpa using hword
    have hbound : n + (phaseRun e q).val < 4 := by
      rw [hrem] at hallowed
      rcases hallowed with ⟨_, hzero⟩ | ⟨_, _, hguard⟩
      · omega
      · omega
    have hlength : (word b).length = q + n + 1 := by
      dsimp [n]
      omega
    exact ⟨n, hword', hbound, hlength⟩

private theorem stopping_label_eq_of_whole_eq
    (q : ℕ) (b a : OriginalStopping.Blocks)
    (hb : StopsAt q b) (ha : StopsAt q a)
    (hwhole : planeCell b = planeCell a) : b = a := by
  by_contra hne
  obtain ⟨x, hx⟩ := (planeCell_interior_isPathConnected b).nonempty
  have hxb : x ∈ planeCell b := interior_subset hx
  have hxa : x ∈ planeCell a := hwhole ▸ hxb
  exact Set.disjoint_left.mp
    (stopping_layer_non_invasion q b a
      ((mem_stoppingWords q b).mpr hb) ((mem_stoppingWords q a).mpr ha) hne)
    hx hxa

/-- Every supplied actual infinite address pair is read into the GI row.
The output retains its exact prefix, boundary, order and phase, and identifies
the ENTIRE right cell. No finite history or finite membership is a premise. -/
theorem actual_child_address_pair_has_ordered_endpoint
    (p : OriginalStopping.Blocks) (c : Coloured.Colour)
    (b : OriginalStopping.Blocks)
    (hb : StopsAt ((word p).length + 1) b)
    (d e td te : Digits) (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode d = originalCode e)
    (hdword : d = prefixRight (word (p ++ [c])) td)
    (heword : e = prefixRight (word b) te) :
    ∃ t ∈ actualOrderedRow p, ∃ n : ℕ,
      n + (rightPhaseAt t.equalityId).val < 4 ∧
      ActualEndpointCompleteCell p t n b ∧
      ActualAddressEndpointReadback p t n b d e := by
  classical
  let q : ℕ := (word p).length
  let w : PairWord := pairPrefixAt d e 0 q
  have hdPrefix : d = prefixRight (word p) (prefixRight (returnWord c.val) td) := by
    rw [hdword, word_with_new_return, prefixRight_append]
  have hleftWord : leftWord w = word p := by
    dsimp only [w]
    rw [leftWord_pairPrefix_swap, hdPrefix]
    have h := rightWord_actual_prefix_eq_take (word p) (word_diagonal p)
      e (prefixRight (returnWord c.val) td) q le_rfl
    simpa only [q, List.take_length] using h
  have hleft : w.map Prod.fst = (word p).map Prod.fst := by
    have h := congrArg (fun u : PairWord => u.map Prod.fst) hleftWord
    simpa only [leftWord, List.map_map, Function.comp_def] using h
  have hrightWord : rightWord w = (word b).take q := by
    dsimp only [w]
    rw [heword]
    exact rightWord_actual_prefix_eq_take (word b) (word_diagonal b)
      d te q (by have h := hb.length_lower; dsimp [q]; omega)
  obtain ⟨j, htj, hstate⟩ := actual_equal_prefix_trace hd he hcode q
  let node : R148OrderedHistorySemantics.OrderedContextNode :=
    ⟨j, R148BoundaryObserver.leftRun (w.map Prod.snd),
      R148OrderedHistorySemantics.orderTagRead
        R148OrderedHistorySemantics.orderEqual w⟩
  have hactual : node ∈ R148OrderedHistorySemantics.orderedActualContext
      ((word p).map Prod.fst) := by
    apply (R148OrderedHistorySemantics.mem_orderedActualContext_iff _ _).mpr
    exact ⟨w, hleft, htj, rfl, rfl⟩
  have hfinite : node ∈ R148OrderedContextStep.orderedContextSet
      (((word p).map Prod.fst).foldl
        R148GIOrderedHistoryData.orderedContextNext
        R148GIOrderedHistoryData.orderedInitialContextId) := by
    rw [R148OrderedContextStep.ordered_rows_bind_all_histories]
    exact hactual
  obtain ⟨t, ht, hnode⟩ := hfinite
  have hj : t.equalityId = j := by
    simpa only [R148OrderedContextStep.orderedNodeOf, node] using
      congrArg R148OrderedHistorySemantics.OrderedContextNode.state hnode
  have hB : R148BoundaryObserver.leftRun (w.map Prod.snd) =
      R148BoundarySubsetData.boundarySubset t.boundaryId := by
    simpa only [R148OrderedContextStep.orderedNodeOf, node] using
      (congrArg R148OrderedHistorySemantics.OrderedContextNode.boundary hnode).symm
  have horder : R148OrderedHistorySemantics.orderTagRead
      R148OrderedHistorySemantics.orderEqual w = t.orderTag := by
    simpa only [R148OrderedContextStep.orderedNodeOf, node] using
      (congrArg R148OrderedHistorySemantics.OrderedContextNode.comparison hnode).symm
  have htrace : Trace zeroStateId w t.equalityId := by
    rw [hj]
    exact htj
  have hphase : rightPhaseAt t.equalityId = phaseRun e q := by
    rw [hj]
    have h := congrArg NativeState.rightPhase hstate
    exact h
  obtain ⟨n, hword, hn, hlen⟩ :=
    stopsAt_succ_return_form q b hb e te he heword
  have hlegal : n + (rightPhaseAt t.equalityId).val < 4 := by
    rw [hphase]
    exact hn
  have hword' : word b = rightWord w ++ returnWord n := by
    rw [hrightWord]
    exact hword
  have ht' : t ∈ actualOrderedRow p := ht
  obtain ⟨a, ha, _⟩ := ordered_endpoint_complete_cell_existsUnique p t ht' n hlegal
  obtain ⟨wa, hlefta, htracea, _, _, hworda⟩ := ha.witness
  have hsameCarry : wordCarry (toNative (carryAt zeroStateId)) w =
      wordCarry (toNative (carryAt zeroStateId)) wa :=
    (trace_native_carry htrace).trans (trace_native_carry htracea).symm
  have hsameLeft : w.map Prod.fst = wa.map Prod.fst := hleft.trans hlefta.symm
  have hwhole : planeCell b = planeCell a :=
    planeCell_eq_of_sameCarry_completion (toNative (carryAt zeroStateId))
      w wa (returnWord n) b a hsameLeft hsameCarry hword' hworda
  have heq : b = a := stopping_label_eq_of_whole_eq
    ((word p).length + 1) b a hb ha.complete hwhole
  subst a
  exact ⟨t, ht', n, hlegal, ha,
    ⟨hleft, htrace, hB, horder, hphase, hword'⟩⟩

/-- All actual complete cells and all contact points. The address theorem
above applies separately to every alias, while this entry point only asks
for actual whole contact and derives the entire finite census witness. -/
theorem actual_child_whole_contact_has_ordered_endpoint
    (p : OriginalStopping.Blocks) (c : Coloured.Colour)
    (b : OriginalStopping.Blocks)
    (hb : StopsAt ((word p).length + 1) b)
    (hcontact : (planeCell (p ++ [c]) ∩ planeCell b).Nonempty) :
    ∃ t ∈ actualOrderedRow p, ∃ n : ℕ,
      n + (rightPhaseAt t.equalityId).val < 4 ∧
      ActualEndpointCompleteCell p t n b := by
  obtain ⟨x, hxNew, hxOld⟩ := hcontact
  change (x : R4) ∈ cylinder (p ++ [c]) at hxNew
  change (x : R4) ∈ cylinder b at hxOld
  obtain ⟨td, hd, hxd⟩ := hxNew
  obtain ⟨te, he, hxe⟩ := hxOld
  obtain ⟨t, ht, n, hn, cert, _⟩ :=
    actual_child_address_pair_has_ordered_endpoint p c b hb
      (prefixRight (word (p ++ [c])) td) (prefixRight (word b) te) td te
      hd he (hxd.trans hxe.symm) rfl rfl
  exact ⟨t, ht, n, hn, cert⟩

/-- One actual homeomorphism identifies the WHOLE ordinary attachment with
its finite endpoint/tail atlas. The global predecessor domain stays intact
on the left; only its intersection with the actual new whole cell is reduced.
This holds for every complete parent and colour, with no finite table input. -/
theorem actual_ordinary_predecessor_attachment_eq_cut_atlas
    (p : OriginalStopping.Blocks) (c : Coloured.Colour) :
    planeCell (p ++ [c]) ∩ actualOrdinaryPredecessorUnion p c =
      wordHomeomorph (word p) '' (planeCell [c] ∩ finiteCutOrdinaryAtlas p c) := by
  classical
  have hnew : planeCell (p ++ [c]) = wordHomeomorph (word p) '' planeCell [c] :=
    R148ActualRecursivePortAffine.planeCell_append p [c]
  ext x
  constructor
  · rintro ⟨hxNew, hxOld⟩
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hxOld
    change actualOrdinaryPredecessor p c b at hb
    obtain ⟨t, ht, n, hn, cert⟩ := actual_child_whole_contact_has_ordered_endpoint
      p c b hb.1 ⟨x, hxNew, hxb⟩
    obtain ⟨y, hyNew, hxy⟩ := hnew ▸ hxNew
    obtain ⟨z, hzCarrier, hxz⟩ := cert.whole ▸ hxb
    have hzy : z = y := (wordHomeomorph (word p)).injective (hxz.trans hxy.symm)
    have hn4 : n < 4 := by omega
    have hyAtlas : y ∈ finiteCutOrdinaryAtlas p c := by
      refine ⟨t, ht, ⟨n, hn4⟩, hn, (cert.predecessor c).mp hb, ?_⟩
      simpa only [hzy] using hzCarrier
    exact ⟨y, ⟨hyNew, hyAtlas⟩, hxy⟩
  · rintro ⟨y, ⟨hyNew, hyAtlas⟩, rfl⟩
    obtain ⟨t, ht, n, hn, hpred, hyCarrier⟩ := hyAtlas
    obtain ⟨b, cert, _⟩ :=
      ordered_endpoint_complete_cell_existsUnique p t ht n.val hn
    refine ⟨?_, Set.mem_iUnion₂.mpr ⟨b, (cert.predecessor c).mpr hpred, ?_⟩⟩
    · rw [hnew]
      exact ⟨y, hyNew, rfl⟩
    · rw [cert.whole]
      exact ⟨y, hyCarrier, rfl⟩

/-- Every actual primitive new cell at every threshold obtains its own
complete parent cut chart. The predecessor union on the left is the full
ordinary domain at the supplied q, including every actual source seed and
every earlier safe complete cell; no cut representation is assumed. -/
theorem all_q_actual_primitive_new_attachment_eq_cut_atlas
    (q : ℕ) (a : OriginalStopping.Blocks)
    (hnew : primitiveNew (interior (planeTranslate 0)) q a) :
    ∃ p : OriginalStopping.Blocks, ∃ c : Coloured.Colour,
      (word p).length = q ∧ a = p ++ [c] ∧
      planeCell a ∩ actualOrdinaryPredecessorUnionAt q a =
        wordHomeomorph (word p) ''
          (planeCell [c] ∩ finiteCutOrdinaryAtlas p c) := by
  obtain ⟨p, c, ha, hp, _, _⟩ :=
    (primitiveNew_iff_explicit_prefix
      (interior (planeTranslate 0)) q hnew.1).mp hnew
  refine ⟨p, c, hp, ha, ?_⟩
  rw [ha, ← hp]
  exact actual_ordinary_predecessor_attachment_eq_cut_atlas p c

end RauzyN4.R148ActualAllQPredecessorCutAtlas
