import RauzyN4.R148CompleteStoppingClock
import RauzyN4.R148GoodRouteCertificate
import RauzyN4.R148RelativeBeliefPortals

/-!
  Consume a normalized forced-completion/Good route on arbitrary actual
  histories.  The finite certificate contains no representative history.

  Its forced word contains both complete stopping tails literally, with
  separate remainders for the two clocks.  Its boundary component starts
  at the actual right-history belief of the left member.  The Good suffix
  then reaches the empty boundary state.  Equality, legality, the complete
  member decompositions, and original-interior membership are all retained
  by the resulting geometric portal.
-/
noncomputable section
open Set
namespace RauzyN4.R148ContextGoodPortals
open R148AllHistoryContextSemantics R148CompleteStoppingClock
open R148GoodRouteCertificate R148EqualityTailRealization R148EqualityTailData
open R148BoundarySubsetData R148BoundarySubsetSemantics R148BoundaryObserver
open R148RelativeHistoryPortals R148RelativeBeliefPortals
open OriginalStopping OriginalContextCandidateGeometry
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The product route retains its actual equality trace. -/
theorem productTrace_equalityTrace
    {p q : ProductState} {w : PairWord} (ht : ProductTrace p w q) :
    Trace p.eqState w q.eqState := by
  induction ht with
  | nil => exact Trace.nil _
  | cons he ht ih => exact Trace.cons he.1 ih

theorem equalityTrace_append
    {i j k : Fin 128} {u v : PairWord}
    (hu : Trace i u j) (hv : Trace j v k) : Trace i (u ++ v) k := by
  induction hu with
  | nil => exact hv
  | cons he ht ih => exact Trace.cons he (ih hv)

/-- The finite boundary index denotes the exact observer subset after the
left tape of a relative word, for every initial subset-table row. -/
theorem boundaryFold_subset (b : BoundaryId) (w : PairWord) :
    boundarySubset (boundaryFold b w) =
      boundaryRead (boundarySubset b) (w.map Prod.fst) := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    change boundarySubset (boundaryFold (boundaryTransition b a.1) w) =
      boundaryRead (leftPost (boundarySubset b) a.1) (w.map Prod.fst)
    rw [boundarySubset_step]
    exact ih (boundaryTransition b a.1)

theorem productTrace_boundaryRead
    {p q : ProductState} {w : PairWord} (ht : ProductTrace p w q) :
    boundaryRead (boundarySubset p.boundaryId) (w.map Prod.fst) =
      boundarySubset q.boundaryId := by
  calc
    boundaryRead (boundarySubset p.boundaryId) (w.map Prod.fst) =
        boundarySubset (boundaryFold p.boundaryId w) :=
      (boundaryFold_subset p.boundaryId w).symm
    _ = boundarySubset q.boundaryId :=
      congrArg boundarySubset (productTrace_boundaryFold ht)

theorem leftWord_append (u v : PairWord) :
    leftWord (u ++ v) = leftWord u ++ leftWord v := by
  simp only [leftWord, List.map_append]

theorem rightWord_append (u v : PairWord) :
    rightWord (u ++ v) = rightWord u ++ rightWord v := by
  simp only [rightWord, List.map_append]

/-- A finite relative edge certificate.  The two completion indices are
their real lengths.  A shorter completion has its own remainder; it is not
padded to the longer stopping clock.

The lookup certificate is supplied to the consumer, so the presence of a
row alone never asserts that its Good route is sound. -/
structure ForcedGoodRoute (lookup : ℕ → Option GoodRow)
    (ip iq : Fin 128) (b : BoundaryId) (i j : Fin 4) where
  relativeState : Fin 128
  carry_eq : carryAt relativeState = carryAt iq - carryAt ip
  phase_left : leftPhaseAt relativeState = rightPhaseAt ip
  phase_right : rightPhaseAt relativeState = rightPhaseAt iq
  forcedWord : PairWord
  goodStart : ProductState
  forced_trace : Trace relativeState forcedWord goodStart.eqState
  forced_boundary : boundaryFold b forcedWord = goodStart.boundaryId
  leftRest : PairWord
  rightRest : PairWord
  forced_left : leftWord forcedWord = completion i.val ++ leftRest
  forced_right : rightWord forcedWord = completion j.val ++ rightRest
  goodRow : GoodRow
  lookup_eq : lookup (productNode goodStart) = some goodRow

/-- The finite route provides a genuine equality suffix, an empty read from
its supplied boundary subset, and both literal stopping decompositions. -/
theorem ForcedGoodRoute.realizes_suffix
    {lookup : ℕ → Option GoodRow} (hlookup : GoodLookupCertificate lookup)
    {ip iq : Fin 128} {b : BoundaryId} {i j : Fin 4}
    (route : ForcedGoodRoute lookup ip iq b i j) :
    ∃ (suffix : PairWord) (endpoint : Fin 128)
        (leftRest rightRest : PairWord),
      Trace route.relativeState suffix endpoint ∧
      boundaryRead (boundarySubset b) (suffix.map Prod.fst) =
        (∅ : BoundaryBelief) ∧
      leftWord suffix = completion i.val ++ leftRest ∧
      rightWord suffix = completion j.val ++ rightRest := by
  obtain ⟨w, endpoint, hempty, hproduct⟩ :=
    goodLookup_productTrace_to_empty lookup hlookup
      route.goodStart route.goodRow route.lookup_eq
  refine ⟨route.forcedWord ++ w, endpoint.eqState,
    route.leftRest ++ leftWord w, route.rightRest ++ rightWord w, ?_, ?_, ?_, ?_⟩
  · exact equalityTrace_append route.forced_trace
      (productTrace_equalityTrace hproduct)
  · have hforced :
        boundaryRead (boundarySubset b) (route.forcedWord.map Prod.fst) =
          boundarySubset route.goodStart.boundaryId := by
      rw [← boundaryFold_subset, route.forced_boundary]
    rw [List.map_append, boundaryRead_append, hforced,
      productTrace_boundaryRead hproduct, hempty, empty_subset_eq_empty]
  · rw [leftWord_append, route.forced_left, List.append_assoc]
  · rw [rightWord_append, route.forced_right, List.append_assoc]

/-- Main finite-edge consumer.  Both histories are arbitrary zero-start
equality traces with the same actual left tape.  The supplied boundary row
must denote the actual right-history belief of `p`.  The two Blocks are
the entire complete members, not unfinished prefix cylinders. -/
theorem forcedGoodRoute_realInteriorPortal
    {lookup : ℕ → Option GoodRow} (hlookup : GoodLookupCertificate lookup)
    {ip iq : Fin 128} {boundary : BoundaryId} {i j : Fin 4}
    (route : ForcedGoodRoute lookup ip iq boundary i j)
    {p q : PairWord}
    (hp : Trace zeroStateId p ip) (hq : Trace zeroStateId q iq)
    (hleft : p.map Prod.fst = q.map Prod.fst)
    (hbelief : boundarySubset boundary = leftRun (p.map Prod.snd))
    (a b : Blocks)
    (ha : word a = rightWord p ++ completion i.val)
    (hb : word b = rightWord q ++ completion j.val) :
    realInteriorPortal a b := by
  obtain ⟨suffix, endpoint, leftRest, rightRest, htrace, hempty, hL, hR⟩ :=
    ForcedGoodRoute.realizes_suffix hlookup route
  have hfullLeft : leftHistoryWord p suffix = word a ++ leftRest := by
    calc
      leftHistoryWord p suffix =
          rightWord p ++ (completion i.val ++ leftRest) := by
        rw [leftHistoryWord, hL]
      _ = (rightWord p ++ completion i.val) ++ leftRest :=
        (List.append_assoc _ _ _).symm
      _ = word a ++ leftRest := by rw [ha]
  have hfullRight : rightHistoryWord q suffix = word b ++ rightRest := by
    calc
      rightHistoryWord q suffix =
          rightWord q ++ (completion j.val ++ rightRest) := by
        rw [rightHistoryWord, hR]
      _ = (rightWord q ++ completion j.val) ++ rightRest :=
        (List.append_assoc _ _ _).symm
      _ = word b ++ rightRest := by rw [hb]
  apply relative_history_trace_realInteriorPortal_of_empty_belief
    hp hq hleft htrace route.carry_eq route.phase_left route.phase_right
    a b leftRest rightRest hfullLeft hfullRight
  simpa only [hbelief] using hempty

/-- Every allowed pair of completion indices has actual first-stopping
members at the same original cut.  The finite route joins those complete
members through an original-interior point. -/
theorem forcedGoodRoute_stopping_members
    {lookup : ℕ → Option GoodRow} (hlookup : GoodLookupCertificate lookup)
    {ip iq : Fin 128} {boundary : BoundaryId} {i j : Fin 4}
    (route : ForcedGoodRoute lookup ip iq boundary i j)
    {p q : PairWord}
    (hp : Trace zeroStateId p ip) (hq : Trace zeroStateId q iq)
    (hleft : p.map Prod.fst = q.map Prod.fst)
    (hbelief : boundarySubset boundary = leftRun (p.map Prod.snd))
    (hn : 0 < p.length)
    (hi : Allowed (rightPhaseAt ip) i.val)
    (hj : Allowed (rightPhaseAt iq) j.val) :
    ∃ a b : Blocks,
      StopsAt p.length a ∧ StopsAt p.length b ∧
      word a = rightWord p ++ completion i.val ∧
      word b = rightWord q ++ completion j.val ∧
      (word a).length = p.length + i.val ∧
      (word b).length = p.length + j.val ∧
      realInteriorPortal a b := by
  have hlength : p.length = q.length := by
    simpa only [List.length_map] using congrArg List.length hleft
  have hnq : 0 < q.length := by omega
  obtain ⟨a, hsa, ha, hla⟩ := trace_completion_realized hp hn i.val hi
  obtain ⟨b, hsb, hb, hlb⟩ := trace_completion_realized hq hnq j.val hj
  refine ⟨a, b, hsa, ?_, ha, hb, hla, ?_, ?_⟩
  · simpa only [hlength] using hsb
  · simpa only [hlength] using hlb
  · exact forcedGoodRoute_realInteriorPortal hlookup route
      hp hq hleft hbelief a b ha hb

/-- Normalized equal-carry aliases have equal entire completed cells at the
same actual left history.  This is the existing whole-fiber geometric
theorem specialized to trace endpoints; no representative is substituted. -/
theorem same_carry_completion_cells_eq
    {ip iq : Fin 128} {p q : PairWord}
    (hp : Trace zeroStateId p ip) (hq : Trace zeroStateId q iq)
    (hleft : p.map Prod.fst = q.map Prod.fst)
    (hcarry : carryAt ip = carryAt iq)
    (completionWord : PairWord) (a b : Blocks)
    (ha : word a = rightWord p ++ completionWord)
    (hb : word b = rightWord q ++ completionWord) :
    planeCell a = planeCell b := by
  apply planeCell_eq_of_sameCarry_completion
    (R148CarryCoordinates.toNative (carryAt zeroStateId))
    p q completionWord a b hleft _ ha hb
  rw [trace_native_carry hp, trace_native_carry hq, hcarry]

/-- Transfer an already constructed geometric portal along equal whole
cells.  This is the final all-alias step after finite state normalization. -/
theorem realInteriorPortal_of_cells_eq
    {a b a' b' : Blocks} (hportal : realInteriorPortal a b)
    (ha : planeCell a' = planeCell a) (hb : planeCell b' = planeCell b) :
    realInteriorPortal a' b' := by
  simpa only [realInteriorPortal, ha, hb] using hportal

end RauzyN4.R148ContextGoodPortals
