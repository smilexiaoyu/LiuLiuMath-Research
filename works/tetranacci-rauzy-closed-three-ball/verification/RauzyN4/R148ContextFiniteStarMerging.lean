import RauzyN4.R148ContextTableStep
import RauzyN4.R148ContextGoodPortals
import RauzyN4.OriginalStoppingPortalMerging

/-!
  A finite normalized context certificate lifted to all original source
  members.  The certificate contains only table nodes, completion indices,
  equal-carry fibers, and checked relative Good routes.  Histories, complete
  cells, and geometric portals are constructed in the proof.

  The routing family includes every literal hit-star alias.  Its enclosure
  is obtained from actual legal PREFIX intersections and the radius-two
  lemma; candidate complete cells need not meet the reference complete cell.
-/
noncomputable section
open Set Filter Topology Relation
open scoped Classical
namespace RauzyN4.R148ContextFiniteStarMerging
open R148AllHistoryContextSemantics R148ContextTableData R148ContextTableStep
open R148CompleteStoppingClock R148ContextGoodPortals R148GoodRouteCertificate
open R148EqualityTailRealization R148EqualityTailData
open R148BoundarySubsetData R148BoundaryObserver R148RelativeHistoryPortals
open OriginalStopping OriginalContextCandidateGeometry
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def rowAfter (left : List Bool) : ContextId :=
  left.foldl contextNext initialContextId

def leftDigits (d : Digits) (n : ℕ) : List Bool :=
  List.ofFn (fun k : Fin n => d k.val)

@[simp] theorem leftDigits_length (d : Digits) (n : ℕ) :
    (leftDigits d n).length = n := by simp [leftDigits]

/-- A selected finite vertex retains the actual boundary row as well as
the equality state and its true completion length. -/
structure CandidateVertex where
  node : RowNode
  clock : Fin 4
deriving DecidableEq

/-- Every alternative is a finite symbolic certificate.  No geometric
portal or source history is an input to this edge relation. -/
def FiniteEdge (lookup : ℕ → Option GoodRow) (u v : CandidateVertex) : Prop :=
  (carryAt u.node.eqState = carryAt v.node.eqState ∧ u.clock = v.clock) ∨
  Nonempty (ForcedGoodRoute lookup u.node.eqState v.node.eqState
    u.node.boundaryId u.clock v.clock) ∨
  Nonempty (ForcedGoodRoute lookup v.node.eqState u.node.eqState
    v.node.boundaryId v.clock u.clock)

/-- The exact finite obligations for one row.  Coverage ranges over EVERY
row node and EVERY allowed completion, including all equal-carry aliases.
Connectivity is solely a route of the finite edge certificates above. -/
structure NormalizedRowCertificate (lookup : ℕ → Option GoodRow)
    (row : ContextId) where
  vertices : Finset CandidateVertex
  valid : ∀ v ∈ vertices,
    v.node ∈ contextRowFinset row ∧
      Allowed (rightPhaseAt v.node.eqState) v.clock.val
  covers : ∀ node ∈ contextRowFinset row, ∀ i : Fin 4,
    Allowed (rightPhaseAt node.eqState) i.val →
      ∃ v : {v : CandidateVertex // v ∈ vertices},
        carryAt node.eqState = carryAt v.val.node.eqState ∧ i = v.val.clock
  connected : ∀ u v : {v : CandidateVertex // v ∈ vertices},
    Relation.ReflTransGen
      (fun u v : {v : CandidateVertex // v ∈ vertices} =>
        FiniteEdge lookup u.val v.val) u v

/-- A geometric realization is DERIVED from exact context semantics and
the complete stopping clock; it is not part of the finite certificate. -/
structure Realization (left : List Bool) (v : CandidateVertex) where
  history : PairWord
  left_eq : history.map Prod.fst = left
  trace : Trace zeroStateId history v.node.eqState
  belief_eq : boundarySubset v.node.boundaryId = leftRun (history.map Prod.snd)
  blocks : Blocks
  complete : StopsAt left.length blocks
  word_eq : word blocks = rightWord history ++ completion v.clock.val

theorem Realization.history_length
    {left : List Bool} {v : CandidateVertex} (r : Realization left v) :
    r.history.length = left.length := by
  simpa only [List.length_map] using congrArg List.length r.left_eq

theorem realization_exists
    (left : List Bool) (hn : 0 < left.length) (v : CandidateVertex)
    (hnode : v.node ∈ contextRowFinset (rowAfter left))
    (hallowed : Allowed (rightPhaseAt v.node.eqState) v.clock.val) :
    Nonempty (Realization left v) := by
  have hcontext : nodeOf v.node ∈ actualContext left := by
    rw [← context_rows_bind_all_histories]
    exact ⟨v.node, hnode, rfl⟩
  obtain ⟨p, hleft, htrace, hbelief⟩ :=
    (mem_actualContext_iff left v.node.eqState
      (boundarySubset v.node.boundaryId)).mp hcontext
  have hlength : p.length = left.length := by
    simpa only [List.length_map] using congrArg List.length hleft
  have hpos : 0 < p.length := by omega
  obtain ⟨blocks, hstop, hword, _⟩ :=
    trace_completion_realized htrace hpos v.clock.val hallowed
  exact ⟨⟨p, hleft, htrace, hbelief.symm, blocks,
    by simpa only [hlength] using hstop, hword⟩⟩

def chosenRealizations
    {lookup : ℕ → Option GoodRow} (left : List Bool) (hn : 0 < left.length)
    (cert : NormalizedRowCertificate lookup (rowAfter left))
    (v : {v : CandidateVertex // v ∈ cert.vertices}) : Realization left v.val :=
  Classical.choice (realization_exists left hn v.val
    (cert.valid v.val v.property).1 (cert.valid v.val v.property).2)

/-- Each finite edge acts on arbitrary realizing histories in the same
actual row.  In particular a shortest representative is never substituted. -/
theorem finiteEdge_realInteriorPortal
    {lookup : ℕ → Option GoodRow} (hlookup : GoodLookupCertificate lookup)
    {left : List Bool} {u v : CandidateVertex}
    (ru : Realization left u) (rv : Realization left v)
    (hedge : FiniteEdge lookup u v) :
    realInteriorPortal ru.blocks rv.blocks := by
  have hleft : ru.history.map Prod.fst = rv.history.map Prod.fst :=
    ru.left_eq.trans rv.left_eq.symm
  rcases hedge with ⟨hcarry, hclock⟩ | ⟨route⟩ | ⟨route⟩
  · apply planeCell_eq_has_interior_portal
    apply same_carry_completion_cells_eq ru.trace rv.trace hleft hcarry
      (completion u.clock.val) ru.blocks rv.blocks ru.word_eq
    simpa only [hclock] using rv.word_eq
  · obtain ⟨route⟩ := route
    exact forcedGoodRoute_realInteriorPortal hlookup route
      ru.trace rv.trace hleft ru.belief_eq ru.blocks rv.blocks
      ru.word_eq rv.word_eq
  · obtain ⟨route⟩ := route
    exact realInteriorPortal_symm
      (forcedGoodRoute_realInteriorPortal hlookup route
        rv.trace ru.trace hleft.symm rv.belief_eq rv.blocks ru.blocks
        rv.word_eq ru.word_eq)

def diagonalBits (left : List Bool) : PairWord :=
  left.map (fun b => (b,b))

@[simp] theorem diagonalBits_length (left : List Bool) :
    (diagonalBits left).length = left.length := by simp [diagonalBits]

theorem prefixRight_diagonalBits (left : List Bool) (d : Digits) :
    prefixRight (diagonalBits left) d = left.foldr cons d := by
  rw [prefixRight_foldr]
  simp [diagonalBits, List.map_map, Function.comp_def]

/-- Literal reconstruction of an arbitrary actual finite address segment. -/
theorem prefixRight_pairPrefixAt (d e : Digits) (m n : ℕ) :
    prefixRight (pairPrefixAt d e m n) (drop (m+n) e) = drop m e := by
  induction n generalizing m with
  | zero => simp [pairPrefixAt, prefixRight]
  | succ n ih =>
    rw [pairPrefixAt_succ]
    change cons (e m)
      (prefixRight (pairPrefixAt d e (m+1) n) (drop (m+(n+1)) e)) = drop m e
    rw [show m+(n+1) = (m+1)+n by omega, ih]
    funext k
    cases k with
    | zero => simp [cons, drop]
    | succ k =>
      change e ((m+1)+k) = e (m+(k+1))
      congr 1
      omega

theorem prefixRight_actual_diagonal (d : Digits) (n : ℕ) :
    prefixRight (diagonalBits (leftDigits d n)) (drop n d) = d := by
  have hword : diagonalBits (leftDigits d n) =
      rightWord (pairPrefixAt d d 0 n) := by
    simp [diagonalBits, leftDigits, rightWord, pairPrefixAt,
      List.map_ofFn, Function.comp_def]
  rw [hword, prefixRight_rightWord]
  have hdrop : RauzyN4.drop 0 d = d := by
    funext k
    exact congrArg d (Nat.zero_add k)
  simpa only [Nat.zero_add, hdrop] using prefixRight_pairPrefixAt d d 0 n

theorem actual_point_mem_prefix
    (d : Digits) (hd : Admissible d) (n : ℕ)
    (x : stablePlane) (hx : originalCode d = (x : R4)) :
    x ∈ planePrefixCylinder (diagonalBits (leftDigits d n)) := by
  refine ⟨drop n d, ?_, ?_⟩
  · simpa only [prefixRight_actual_diagonal] using hd
  · simpa only [prefixRight_actual_diagonal] using hx

/-- A realization gives an actual intersection of the two unfinished
legal prefix sets.  Neither whole completed cell is asserted to meet the
other; the shared point is the trace's genuine coded equality witness. -/
theorem Realization.prefix_overlap
    {left : List Bool} {v : CandidateVertex} (r : Realization left v) :
    (planePrefixCylinder (diagonalBits left) ∩
      planePrefixCylinder r.history).Nonempty := by
  obtain ⟨hL, hR, hcode⟩ := zero_initial_trace_realizes_same_point r.trace
  have hprefix : prefixRight (diagonalBits left) (tailDigitL v.node.eqState) =
      prefixLeft r.history (tailDigitL v.node.eqState) := by
    rw [prefixRight_diagonalBits, prefixLeft_foldr, r.left_eq]
  let z : stablePlane := planeCode (prefixLeft r.history (tailDigitL v.node.eqState))
  refine ⟨z, ?_, ?_⟩
  · refine ⟨tailDigitL v.node.eqState, ?_, ?_⟩
    · simpa only [hprefix] using hL
    · simpa [z, planeCode, hprefix]
  · refine ⟨tailDigitR v.node.eqState, hR, ?_⟩
    simpa [z, planeCode] using hcode

theorem Realization.cell_subset_closedBall
    {n : ℕ} {d : Digits} {v : CandidateVertex}
    (r : Realization (leftDigits d n) v)
    (x : stablePlane) (hd : Admissible d) (hx : originalCode d = (x : R4))
    (m : ℕ) (hm : 16*m ≤ n) :
    planeCell r.blocks ⊆ Metric.closedBall x (2*((1/9 : ℝ)^m*18)) := by
  apply candidate_completion_subset_closedBall m
    (diagonalBits (leftDigits d n)) r.history
    (completion v.clock.val) r.blocks
  · simpa using hm
  · have hlen : r.history.length = n := by simpa using r.history_length
    omega
  · exact r.word_eq
  · exact actual_point_mem_prefix d hd n x hx
  · exact r.prefix_overlap

/-- Every literal hit-star source is an equal WHOLE cell in a covered
selected fiber.  The actual paired history is recovered independently of
the chosen realization.  Equality of native carries is enough, so no
uniqueness of indexed states or of history representatives is assumed. -/
theorem hitStar_cell_eq_selected
    {lookup : ℕ → Option GoodRow}
    (n : ℕ) (hn : 0 < n) (x : stablePlane)
    (d : Digits) (hd : Admissible d) (hx : originalCode d = (x : R4))
    (cert : NormalizedRowCertificate lookup (rowAfter (leftDigits d n)))
    (R : ∀ v : {v : CandidateVertex // v ∈ cert.vertices},
      Realization (leftDigits d n) v.val)
    (a : Blocks) (ha : a ∈ hitStar n x) :
    ∃ v : {v : CandidateVertex // v ∈ cert.vertices},
      planeCell a = planeCell (R v).blocks := by
  obtain ⟨e, j, i, he, hecode, hj, hstate, hallowed, hword, _, _⟩ :=
    hitStar_source_context_completion n hn x d hd hx a ha
  obtain ⟨jt, ht, hstate'⟩ :=
    actual_equal_prefix_trace hd he (hx.trans hecode.symm) n
  have hcarryjtj : carryAt jt = carryAt j := by
    apply R148CarryCoordinates.toNative_injective
    exact congrArg NativeState.carry (hstate'.trans hstate.symm)
  have hjrow :
      (j, leftRun (leftDigits e n)) ∈
        contextRowSet (rowAfter (leftDigits d n)) := by
    rw [show contextRowSet (rowAfter (leftDigits d n)) =
        actualContext (leftDigits d n) from
      context_rows_bind_all_histories (leftDigits d n)]
    exact hj
  obtain ⟨node, hnode, hnodeeq⟩ := hjrow
  have hnodej : node.eqState = j := congrArg Prod.fst hnodeeq
  have hallowedNode : Allowed (rightPhaseAt node.eqState) i.val := by
    simpa only [hnodej] using hallowed
  obtain ⟨v, hcarry, hclock⟩ := cert.covers node hnode i hallowedNode
  have hleft : (pairPrefixAt d e 0 n).map Prod.fst =
      (R v).history.map Prod.fst := by
    rw [(R v).left_eq]
    simp [pairPrefixAt, leftDigits, List.map_ofFn, Function.comp_def]
  have hcarry' : carryAt jt = carryAt v.val.node.eqState :=
    hcarryjtj.trans ((congrArg carryAt hnodej).symm.trans hcarry)
  have hword' : word a = rightWord (pairPrefixAt d e 0 n) ++
      completion v.val.clock.val := by
    simpa only [hclock] using hword
  refine ⟨v, ?_⟩
  exact same_carry_completion_cells_eq ht (R v).trace hleft hcarry'
    (completion v.val.clock.val) a (R v).blocks hword' (R v).word_eq

def selectedCells
    {lookup : ℕ → Option GoodRow} {left : List Bool}
    (cert : NormalizedRowCertificate lookup (rowAfter left))
    (R : ∀ v : {v : CandidateVertex // v ∈ cert.vertices},
      Realization left v.val) : Finset Blocks :=
  cert.vertices.attach.image (fun v => (R v).blocks)

theorem mem_selectedCells
    {lookup : ℕ → Option GoodRow} {left : List Bool}
    (cert : NormalizedRowCertificate lookup (rowAfter left))
    (R : ∀ v : {v : CandidateVertex // v ∈ cert.vertices},
      Realization left v.val)
    (v : {v : CandidateVertex // v ∈ cert.vertices}) :
    (R v).blocks ∈ selectedCells cert R :=
  Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩

theorem selected_cells_portal_route
    {lookup : ℕ → Option GoodRow} (hlookup : GoodLookupCertificate lookup)
    {left : List Bool}
    (cert : NormalizedRowCertificate lookup (rowAfter left))
    (R : ∀ v : {v : CandidateVertex // v ∈ cert.vertices},
      Realization left v.val)
    (C : Finset Blocks)
    (hmem : ∀ v : {v : CandidateVertex // v ∈ cert.vertices},
      (R v).blocks ∈ C)
    (u v : {v : CandidateVertex // v ∈ cert.vertices}) :
    Relation.ReflTransGen (portalRelation C) (R u).blocks (R v).blocks := by
  apply Relation.ReflTransGen.lift (fun w => (R w).blocks) ?_
    u v (cert.connected u v)
  intro a b hedge
  exact ⟨hmem a, hmem b,
    finiteEdge_realInteriorPortal hlookup (R a) (R b) hedge⟩

/-- The complete finite-to-geometric lift.  The only graph input is the
finite normalized row certificate.  All hit-star aliases are included in C,
all members have the same stopping threshold, and every route edge is a
real portal.  The enclosure holds at every available block scale. -/
theorem normalized_row_lifts_all_hitStar
    {lookup : ℕ → Option GoodRow} (hlookup : GoodLookupCertificate lookup)
    (n : ℕ) (hn : 0 < n) (x : stablePlane)
    (d : Digits) (hd : Admissible d) (hx : originalCode d = (x : R4))
    (cert : NormalizedRowCertificate lookup (rowAfter (leftDigits d n))) :
    ∃ C : Finset Blocks,
      (∀ a, a ∈ hitStar n x → a ∈ C) ∧
      (∀ c, c ∈ C → StopsAt n c) ∧
      (∀ a, a ∈ C → ∀ b, b ∈ C →
        Relation.ReflTransGen (portalRelation C) a b) ∧
      (∀ m : ℕ, 16*m ≤ n → ∀ c, c ∈ C →
        planeCell c ⊆ Metric.closedBall x (2*((1/9 : ℝ)^m*18))) := by
  let R : ∀ v : {v : CandidateVertex // v ∈ cert.vertices},
      Realization (leftDigits d n) v.val :=
    chosenRealizations (leftDigits d n) (by simpa using hn) cert
  let C : Finset Blocks := hitStar n x ∪ selectedCells cert R
  have hselected : ∀ v : {v : CandidateVertex // v ∈ cert.vertices},
      (R v).blocks ∈ C := by
    intro v
    exact Finset.mem_union_right _ (mem_selectedCells cert R v)
  have hattach : ∀ a, a ∈ C →
      ∃ v : {v : CandidateVertex // v ∈ cert.vertices},
        planeCell a = planeCell (R v).blocks := by
    intro a ha
    rcases Finset.mem_union.mp ha with hstar | hselected
    · exact hitStar_cell_eq_selected n hn x d hd hx cert R a hstar
    · obtain ⟨v, _, hva⟩ := Finset.mem_image.mp hselected
      exact ⟨v, congrArg planeCell hva.symm⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact Finset.mem_union_left _ ha
  · intro c hc
    rcases Finset.mem_union.mp hc with hstar | hselected
    · exact hitStar_mem_stopsAt n x hstar
    · obtain ⟨v, _, hvc⟩ := Finset.mem_image.mp hselected
      subst c
      simpa only [leftDigits_length] using (R v).complete
  · intro a ha b hb
    obtain ⟨u, hau⟩ := hattach a ha
    obtain ⟨v, hbv⟩ := hattach b hb
    have hfirst : portalRelation C a (R u).blocks :=
      ⟨ha, hselected u, planeCell_eq_has_interior_portal a (R u).blocks hau⟩
    have hlast : portalRelation C (R v).blocks b :=
      ⟨hselected v, hb, planeCell_eq_has_interior_portal (R v).blocks b hbv.symm⟩
    exact (Relation.ReflTransGen.single hfirst).trans
      ((selected_cells_portal_route hlookup cert R C hselected u v).trans
        (Relation.ReflTransGen.single hlast))
  · intro m hm c hc
    obtain ⟨v, hcv⟩ := hattach c hc
    rw [hcv]
    exact (R v).cell_subset_closedBall x hd hx m hm

theorem normalized_row_hitStar_portal_certificate
    {lookup : ℕ → Option GoodRow} (hlookup : GoodLookupCertificate lookup)
    (m : ℕ) (hm : 0 < m) (x : stablePlane)
    (d : Digits) (hd : Admissible d) (hx : originalCode d = (x : R4))
    (ε : ℝ) (hε : 2*((1/9 : ℝ)^m*18) < ε)
    (cert : NormalizedRowCertificate lookup
      (rowAfter (leftDigits d (16*m)))) :
    ∃ C : Finset Blocks, HitStarPortalCertificate x ε m C := by
  obtain ⟨C, hcontains, hcomplete, hroute, hball⟩ :=
    normalized_row_lifts_all_hitStar hlookup (16*m) (by omega) x d hd hx cert
  refine ⟨C, ⟨hcontains, hcomplete, ?_, hroute⟩⟩
  intro c hc
  exact (hball m le_rfl c hc).trans (Metric.closedBall_subset_ball hε)

/-- Once the finite row certificates and the complete Good lookup have
been kernel bound, the actual original-interior M0 statement follows.  The
remaining premise quantifies only over the 2,579 finite rows. -/
theorem originalInteriorM0_of_normalized_rows
    (lookup : ℕ → Option GoodRow) (hlookup : GoodLookupCertificate lookup)
    (hrows : ∀ row : ContextId,
      Nonempty (NormalizedRowCertificate lookup row)) :
    originalInteriorM0 := by
  apply originalInteriorM0_of_hitStar_portal_certificates
  intro x hx ε hε
  have htile : (x : R4) ∈ originalTile := by
    simpa only [planeTranslate, translatedTile_zero, Set.mem_setOf_eq] using hx
  obtain ⟨d, hd, hcode⟩ := htile
  have hlim : Tendsto (fun m : ℕ => 2*((1/9 : ℝ)^m*18)) atTop (𝓝 (0 : ℝ)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by norm_num : |(1/9 : ℝ)| < 1)
    have h18 : Tendsto (fun m : ℕ => (1/9 : ℝ)^m*18) atTop (𝓝 (0 : ℝ)) := by
      simpa using hp.mul_const (18 : ℝ)
    simpa using h18.const_mul (2 : ℝ)
  have hevent : ∀ᶠ m : ℕ in atTop,
      0 < m ∧ 2*((1/9 : ℝ)^m*18) < ε :=
    (eventually_gt_atTop 0).and (hlim.eventually (Iio_mem_nhds hε))
  obtain ⟨m, hm, hsmall⟩ := hevent.exists
  let cert : NormalizedRowCertificate lookup
      (rowAfter (leftDigits d (16*m))) :=
    Classical.choice (hrows (rowAfter (leftDigits d (16*m))))
  obtain ⟨C, hC⟩ := normalized_row_hitStar_portal_certificate
    hlookup m hm x d hd hcode ε hsmall cert
  exact ⟨m, C, hC⟩

/- Remaining finite bindings:
* selected (row node, completion) labels are in the exact row and Allowed;
* every row node/Allowed completion is covered by an equal-carry,
  equal-completion selected vertex;
* the finite spanning routes use only equal-fiber edges or ForcedGoodRoute
  certificates, including the actual boundary id and both forced tails;
* every Good lookup row satisfies GoodLookupCertificate.
The counts of classes or routes, and their representative strings, are not
substitutes for these finite propositions. -/

end RauzyN4.R148ContextFiniteStarMerging
