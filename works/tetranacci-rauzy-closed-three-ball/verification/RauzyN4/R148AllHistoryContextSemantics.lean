import RauzyN4.R148EqualityTailRealization
import RauzyN4.OriginalContextCandidateGeometry
import RauzyN4.R148BoundaryObserver

/-! All-history equality semantics for the normalized R148 contexts.

The initial geometric obligation is the inverse direction: every actual
pair of admissible equal addresses must remain in the 128-state table at
every cut.  Tail realizations alone do not prove this assertion.  We use
the existing global 37-carry bound and the actual no-1111 phase paths.
No shortest representative prefix occurs in these statements. -/
noncomputable section
open Set
namespace RauzyN4.R148AllHistoryContextSemantics
open R148CarryCoordinates R148EqualityTailData R148EqualityTailRealization
open BinaryRuns OriginalStopping OriginalContextCandidateGeometry
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

@[ext]
structure NativeState where
  carry : Z4
  leftPhase : Fin 4
  rightPhase : Fin 4
deriving DecidableEq

def nativeState (i : Fin 128) : NativeState :=
  ⟨toNative (carryAt i), leftPhaseAt i, rightPhaseAt i⟩

def stateImage : Set NativeState := Set.range nativeState

instance (s : NativeState) : Decidable (s ∈ stateImage) := by
  change Decidable (∃ i : Fin 128, nativeState i = s)
  infer_instance

def phaseNext (r : Fin 4) (a : Bool) : Fin 4 :=
  if a then r+1 else 0

def legalNext (s : NativeState) (a b : Bool) : Prop :=
  (a = false ∨ s.leftPhase.val < 3) ∧
    (b = false ∨ s.rightPhase.val < 3)

instance (s : NativeState) (a b : Bool) : Decidable (legalNext s a b) := by
  unfold legalNext
  infer_instance

def nativeNext (s : NativeState) (a b : Bool) : NativeState :=
  ⟨carryNext s.carry a b, phaseNext s.leftPhase a, phaseNext s.rightPhase b⟩

theorem phase_step_exact :
    ∀ r t : Fin 4, ∀ a : Bool, Step r t a →
      t = phaseNext r a ∧ (a = false ∨ r.val < 3) := by
  unfold Step
  decide +kernel

/-- Having a finite future inside the proved native binary carry bound.
The current carry is checked even at horizon zero. -/
def Survives : ℕ → NativeState → Prop
  | 0, s => s.carry ∈ binaryCarries
  | k+1, s => s.carry ∈ binaryCarries ∧
      ∃ a b : Bool, legalNext s a b ∧ Survives k (nativeNext s a b)

instance survivesDecidable (k : ℕ) (s : NativeState) : Decidable (Survives k s) := by
  induction k generalizing s with
  | zero =>
    change Decidable (s.carry ∈ binaryCarries)
    infer_instance
  | succ k ih =>
    letI : ∀ t : NativeState, Decidable (Survives k t) := ih
    change Decidable (s.carry ∈ binaryCarries ∧
      ∃ a b : Bool, legalNext s a b ∧ Survives k (nativeNext s a b))
    infer_instance

/-- The entire actual carry/run state, with the original address phase at
time n, rather than a reconstructed shortest history. -/
def actualState (d e : Digits) (n : ℕ) : NativeState :=
  ⟨intCarry 0 d e n, phaseRun d n, phaseRun e n⟩

theorem actual_carry_mem_binary
    {d e : Digits} (hcode : originalCode d = originalCode e) (n : ℕ) :
    (actualState d e n).carry ∈ binaryCarries := by
  have hzero : (0 : Z4) ∈ binaryCarries := by decide +kernel
  have hdiff : originalCode e-originalCode d = P (latticeVec (0 : Z4)) := by
    rw [hcode]
    simp
  exact OriginalEqualityContinuation.intCarry_run_mem_binary hzero hdiff n

theorem actual_legal_next
    {d e : Digits} (hd : Admissible d) (he : Admissible e) (n : ℕ) :
    legalNext (actualState d e n) (d n) (e n) :=
  ⟨(phase_step_exact _ _ _ (phaseRun_step_of_no1111 d n hd)).2,
    (phase_step_exact _ _ _ (phaseRun_step_of_no1111 e n he)).2⟩

theorem actual_state_next
    {d e : Digits} (hd : Admissible d) (he : Admissible e) (n : ℕ) :
    actualState d e (n+1) = nativeNext (actualState d e n) (d n) (e n) := by
  have hl := (phase_step_exact _ _ _ (phaseRun_step_of_no1111 d n hd)).1
  have hr := (phase_step_exact _ _ _ (phaseRun_step_of_no1111 e n he)).1
  simp only [actualState, nativeNext, intCarry, hl, hr]

/-- Every actual equal-address path survives every finite horizon.  This is
the universal semantic input to the finite dead-state elimination check. -/
theorem actual_survives
    {d e : Digits} (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode d = originalCode e) (k n : ℕ) :
    Survives k (actualState d e n) := by
  induction k generalizing n with
  | zero => exact actual_carry_mem_binary hcode n
  | succ k ih =>
    refine ⟨actual_carry_mem_binary hcode n, d n, e n,
      actual_legal_next hd he n, ?_⟩
    rw [← actual_state_next hd he n]
    exact ih (n+1)

/-- A deterministic 128 x 2 x 2 finite check.  A successor which has even
one further legal step inside the native 37-carry bound is back in the
table.  `Survives 1` expands only four next-digit branches, not 592 targets. -/
def successorSafeAt (i : Fin 128) : Prop :=
  ∀ a b : Bool, legalNext (nativeState i) a b →
    Survives 1 (nativeNext (nativeState i) a b) →
    nativeNext (nativeState i) a b ∈ stateImage

instance (i : Fin 128) : Decidable (successorSafeAt i) := by
  unfold successorSafeAt
  infer_instance

theorem successor_safe_checked : ∀ i : Fin 128, successorSafeAt i := by
  intro i
  fin_cases i <;> decide +kernel

theorem native_zero_checked : nativeState zeroStateId = ⟨0, 0, 0⟩ := by
  apply NativeState.ext
  · ext i
    fin_cases i <;> rfl
  · rfl
  · rfl

/-- Inverse physical completeness of the 128-state table, at EVERY cut of
EVERY pair of actual legal equal addresses.  The only finite horizon is
used to exclude a dead successor; the histories themselves are unbounded. -/
theorem actual_state_mem_image
    {d e : Digits} (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode d = originalCode e) (n : ℕ) :
    actualState d e n ∈ stateImage := by
  induction n with
  | zero =>
    refine ⟨zeroStateId, ?_⟩
    rw [native_zero_checked]
    simp [actualState, intCarry, phaseRun]
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih
    have hlegal : legalNext (nativeState i) (d n) (e n) := by
      rw [hi]
      exact actual_legal_next hd he n
    have hsurvives : Survives 1 (nativeNext (nativeState i) (d n) (e n)) := by
      rw [hi, ← actual_state_next hd he n]
      exact actual_survives hd he hcode 1 (n+1)
    have h := successor_safe_checked i (d n) (e n) hlegal hsurvives
    rwa [hi, ← actual_state_next hd he n] at h

def nativeEdge (s t : NativeState) (a b : Bool) : Prop :=
  t.carry = carryNext s.carry a b ∧
    Step s.leftPhase t.leftPhase a ∧ Step s.rightPhase t.rightPhase b

theorem actual_native_edge
    {d e : Digits} (hd : Admissible d) (he : Admissible e) (n : ℕ) :
    nativeEdge (actualState d e n) (actualState d e (n+1)) (d n) (e n) :=
  ⟨rfl, phaseRun_step_of_no1111 d n hd, phaseRun_step_of_no1111 e n he⟩

theorem edge_of_nativeEdge {i j : Fin 128} {a b : Bool}
    (h : nativeEdge (nativeState i) (nativeState j) a b) :
    Edge i j (a,b) := by
  obtain ⟨hc, hl, hr⟩ := h
  refine ⟨?_, hl, hr⟩
  apply toNative_injective
  rw [step_toNative]
  exact hc.symm

/-- One coherent indexed path, with the exact actual native carry and both
actual run counters at every time.  Its initial index is fixed explicitly. -/
theorem actual_equality_indexed_path
    {d e : Digits} (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode d = originalCode e) :
    ∃ s : ℕ → Fin 128,
      s 0 = zeroStateId ∧
      (∀ n, nativeState (s n) = actualState d e n) ∧
      (∀ n, Edge (s n) (s (n+1)) (d n, e n)) := by
  have hidx : ∀ n, ∃ i : Fin 128, nativeState i = actualState d e n := by
    intro n
    obtain ⟨i, hi⟩ := actual_state_mem_image hd he hcode n
    exact ⟨i, hi⟩
  choose t ht using hidx
  let s : ℕ → Fin 128
    | 0 => zeroStateId
    | n+1 => t (n+1)
  have hs : ∀ n, nativeState (s n) = actualState d e n := by
    intro n
    cases n with
    | zero =>
      change nativeState zeroStateId = actualState d e 0
      rw [native_zero_checked]
      simp [actualState, intCarry, phaseRun]
    | succ n => exact ht (n+1)
  refine ⟨s, rfl, hs, ?_⟩
  intro n
  apply edge_of_nativeEdge
  rw [hs n, hs (n+1)]
  exact actual_native_edge hd he n

/-- An actual pair segment.  Both tapes are read at the same original
binary clock; no short representative is substituted. -/
def pairPrefixAt (d e : Digits) (m n : ℕ) : PairWord :=
  List.ofFn (fun i : Fin n => (d (m+i.val), e (m+i.val)))

theorem pairPrefixAt_succ (d e : Digits) (m n : ℕ) :
    pairPrefixAt d e m (n+1) =
      (d m, e m) :: pairPrefixAt d e (m+1) n := by
  rw [pairPrefixAt, List.ofFn_succ]
  change (d m, e m) ::
      List.ofFn (fun i : Fin n => (d (m+(i.val+1)), e (m+(i.val+1)))) = _
  congr 1
  unfold pairPrefixAt
  apply congrArg List.ofFn
  funext i
  apply congrArg (fun k : ℕ => (d k, e k))
  omega

/-- The exact finite trace extracted from any indexed infinite equality
path.  This is the structural induction consumed by a context reader. -/
theorem trace_of_indexed_path
    (s : ℕ → Fin 128) (d e : Digits)
    (hstep : ∀ n, Edge (s n) (s (n+1)) (d n, e n)) (m n : ℕ) :
    Trace (s m) (pairPrefixAt d e m n) (s (m+n)) := by
  induction n generalizing m with
  | zero =>
    simpa [pairPrefixAt] using Trace.nil (s m)
  | succ n ih =>
    rw [pairPrefixAt_succ]
    have ht : Trace (s (m+1)) (pairPrefixAt d e (m+1) n) (s (m+(n+1))) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (m+1)
    exact Trace.cons (hstep m) ht

theorem actual_equal_prefix_trace
    {d e : Digits} (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode d = originalCode e) (n : ℕ) :
    ∃ j : Fin 128,
      Trace zeroStateId (pairPrefixAt d e 0 n) j ∧
        nativeState j = actualState d e n := by
  obtain ⟨s, hs0, hs, hstep⟩ := actual_equality_indexed_path hd he hcode
  refine ⟨s n, ?_, hs n⟩
  simpa only [hs0, Nat.zero_add] using trace_of_indexed_path s d e hstep 0 n

/-- The relative query reads the two right histories, at their common cut. -/
def relativeWord (p q : PairWord) : PairWord :=
  (p.map Prod.snd).zip (q.map Prod.snd)

theorem carryNext_common_left (u v : Z4) (a b c : Bool) :
    carryNext v a c - carryNext u a b = carryNext (v-u) b c := by
  ext i
  fin_cases i <;> simp [carryNext] <;> ring

/-- Exact integer transport between two arbitrary histories with the same
left tape.  The equality is in the native lattice, before projection. -/
theorem wordCarry_relative
    (p q : PairWord) (hleft : p.map Prod.fst = q.map Prod.fst)
    (u v : Z4) :
    wordCarry (v-u) (relativeWord p q) = wordCarry v q - wordCarry u p := by
  induction p generalizing q u v with
  | nil =>
    cases q with
    | nil => simp [relativeWord, wordCarry]
    | cons b q => simp at hleft
  | cons a p ih =>
    cases q with
    | nil => simp at hleft
    | cons b q =>
      simp only [List.map_cons, List.cons.injEq] at hleft
      obtain ⟨hhead, htail⟩ := hleft
      change wordCarry (carryNext (v-u) a.2 b.2) (relativeWord p q) =
        wordCarry (carryNext v b.1 b.2) q - wordCarry (carryNext u a.1 a.2) p
      have hstep : carryNext (v-u) a.2 b.2 =
          carryNext v b.1 b.2 - carryNext u a.1 a.2 := by
        rw [← hhead]
        exact (carryNext_common_left u v a.1 a.2 b.2).symm
      rw [hstep]
      exact ih (q := q) (u := carryNext u a.1 a.2)
        (v := carryNext v b.1 b.2) htail

theorem wordCarry_zero_relative
    (p q : PairWord) (hleft : p.map Prod.fst = q.map Prod.fst) :
    wordCarry 0 (relativeWord p q) = wordCarry 0 q-wordCarry 0 p := by
  simpa only [sub_self] using wordCarry_relative p q hleft 0 0

theorem prefixLeft_relativeWord
    (p q : PairWord) (hlen : p.length = q.length) (d : Digits) :
    prefixLeft (relativeWord p q) d = prefixRight p d := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q => simp at hlen
  | cons a p ih =>
    cases q with
    | nil => simp at hlen
    | cons b q =>
      have ht : p.length = q.length := by simpa using hlen
      change cons a.2 (prefixLeft (relativeWord p q) d) = cons a.2 (prefixRight p d)
      rw [ih q ht]

theorem prefixRight_relativeWord
    (p q : PairWord) (hlen : p.length = q.length) (e : Digits) :
    prefixRight (relativeWord p q) e = prefixRight q e := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q => simp at hlen
  | cons a p ih =>
    cases q with
    | nil => simp at hlen
    | cons b q =>
      have ht : p.length = q.length := by simpa using hlen
      change cons b.2 (prefixRight (relativeWord p q) e) = cons b.2 (prefixRight q e)
      rw [ih q ht]

/-- Transport a relative terminal displacement through the two actual
histories.  This is an equality of original codes, not an affine change of
the ambient original interior. -/
theorem relative_code_history_transport
    (p q : PairWord) (hleft : p.map Prod.fst = q.map Prod.fst)
    (d e : Digits)
    (hcode : originalCode e-originalCode d =
      proj (wordCarry 0 q-wordCarry 0 p)) :
    originalCode (prefixRight q e) = originalCode (prefixRight p d) := by
  have hlen : p.length = q.length := by
    simpa only [List.length_map] using congrArg List.length hleft
  have htail : originalCode e-originalCode d =
      proj (wordCarry 0 (relativeWord p q)) := by
    rw [wordCarry_zero_relative p q hleft]
    exact hcode
  have h := prefix_difference 0 (relativeWord p q) d e htail
  rw [prefixLeft_relativeWord p q hlen,
    prefixRight_relativeWord p q hlen, proj_zero] at h
  exact sub_eq_zero.mp h

theorem phasePath_prepend_one
    {r t : Fin 4} {a : Bool} {d : Digits}
    (hstep : Step r t a) (htail : PhasePath t d) :
    PhasePath r (cons a d) := by
  obtain ⟨s, hs0, hss⟩ := htail
  let u : ℕ → Fin 4
    | 0 => r
    | n+1 => s n
  refine ⟨u, rfl, ?_⟩
  intro n
  cases n with
  | zero =>
    change Step r (s 0) a
    rwa [hs0]
  | succ n => exact hss n

/-- A trace can be followed by any tails with the matching terminal phases.
This supplies the seam legality needed to reuse a suffix under a new actual
history; admissibility of the suffix by itself would be insufficient. -/
theorem trace_prepend_phase_paths
    {i j : Fin 128} {w : PairWord} (ht : Trace i w j)
    {d e : Digits} (hd : PhasePath (leftPhaseAt j) d)
    (he : PhasePath (rightPhaseAt j) e) :
    PhasePath (leftPhaseAt i) (prefixLeft w d) ∧
      PhasePath (rightPhaseAt i) (prefixRight w e) := by
  induction ht with
  | nil => exact ⟨hd, he⟩
  | cons hstep ht ih =>
    exact ⟨phasePath_prepend_one hstep.2.1 (ih hd he).1,
      phasePath_prepend_one hstep.2.2 (ih hd he).2⟩

/-- The normalized relative suffix is valid below every actual history
with the matching carry and phases.  Both entire concatenated addresses
are legal, and their actual original codes agree.  Their left histories
are arbitrary and are never replaced by the shortest context history. -/
theorem relative_trace_all_history_addresses
    {ip iq ir j : Fin 128} {p q suffix : PairWord}
    (hp : Trace zeroStateId p ip) (hq : Trace zeroStateId q iq)
    (hleft : p.map Prod.fst = q.map Prod.fst)
    (hsuffix : Trace ir suffix j)
    (hcarry : carryAt ir = carryAt iq-carryAt ip)
    (hphaseL : leftPhaseAt ir = rightPhaseAt ip)
    (hphaseR : rightPhaseAt ir = rightPhaseAt iq) :
    Admissible (prefixRight p (prefixLeft suffix (tailDigitL j))) ∧
      Admissible (prefixRight q (prefixRight suffix (tailDigitR j))) ∧
      originalCode (prefixRight q (prefixRight suffix (tailDigitR j))) =
        originalCode (prefixRight p (prefixLeft suffix (tailDigitL j))) := by
  have hquery := trace_phase_paths hsuffix
  have hqueryL : PhasePath (rightPhaseAt ip) (prefixLeft suffix (tailDigitL j)) := by
    rw [← hphaseL]
    exact hquery.1
  have hqueryR : PhasePath (rightPhaseAt iq) (prefixRight suffix (tailDigitR j)) := by
    rw [← hphaseR]
    exact hquery.2
  have hlegalL :=
    (trace_prepend_phase_paths hp (tail_left_phasePath ip) hqueryL).2
  have hlegalR :=
    (trace_prepend_phase_paths hq (tail_left_phasePath iq) hqueryR).2
  refine ⟨phasePath_admissible hlegalL, phasePath_admissible hlegalR, ?_⟩
  have hzero : toNative (carryAt zeroStateId) = 0 := by decide +kernel
  have hpcarry : wordCarry 0 p = toNative (carryAt ip) := by
    simpa only [hzero] using trace_native_carry hp
  have hqcarry : wordCarry 0 q = toNative (carryAt iq) := by
    simpa only [hzero] using trace_native_carry hq
  have hrel : toNative (carryAt ir) = wordCarry 0 q-wordCarry 0 p := by
    rw [hcarry, toNative_sub, hpcarry, hqcarry]
  apply relative_code_history_transport p q hleft
  have h := (trace_realizes_full_addresses hsuffix).2.2
  rwa [hrel] at h

/-- A genuine common point for those two arbitrary actual prefix sets. -/
theorem relative_trace_all_history_prefix_intersection
    {ip iq ir j : Fin 128} {p q suffix : PairWord}
    (hp : Trace zeroStateId p ip) (hq : Trace zeroStateId q iq)
    (hleft : p.map Prod.fst = q.map Prod.fst)
    (hsuffix : Trace ir suffix j)
    (hcarry : carryAt ir = carryAt iq-carryAt ip)
    (hphaseL : leftPhaseAt ir = rightPhaseAt ip)
    (hphaseR : rightPhaseAt ir = rightPhaseAt iq) :
    (planePrefixCylinder p ∩ planePrefixCylinder q).Nonempty := by
  obtain ⟨hL, hR, hcode⟩ := relative_trace_all_history_addresses
    hp hq hleft hsuffix hcarry hphaseL hphaseR
  let x : stablePlane :=
    ⟨originalCode (prefixRight p (prefixLeft suffix (tailDigitL j))),
      originalCode_mem_plane _⟩
  refine ⟨x, ?_, ?_⟩
  · exact ⟨prefixLeft suffix (tailDigitL j), hL, rfl⟩
  · exact ⟨prefixRight suffix (tailDigitR j), hR, hcode⟩

/- The context object is a relation, not a partial function from equality
states.  Every literal history is retained in its existential semantics.
Single-valued compression can be checked later on the concrete finite rows. -/
abbrev BoundaryBelief := Finset R148BoundaryObserver.State
abbrev ContextNode := Fin 128 × BoundaryBelief

def boundaryRead (B : BoundaryBelief) (w : List Bool) : BoundaryBelief :=
  w.foldl R148BoundaryObserver.leftPost B

def relationStep (S : Set ContextNode) (a : Bool) : Set ContextNode :=
  {t | ∃ s ∈ S, ∃ b : Bool,
    Edge s.1 t.1 (a,b) ∧ R148BoundaryObserver.leftPost s.2 b = t.2}

def historyRelation (S : Set ContextNode) (a : List Bool) : Set ContextNode :=
  {t | ∃ s ∈ S, ∃ w : PairWord,
    w.map Prod.fst = a ∧ Trace s.1 w t.1 ∧
      boundaryRead s.2 (w.map Prod.snd) = t.2}

theorem trace_nil_iff (i j : Fin 128) : Trace i [] j ↔ i = j := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst j
    exact Trace.nil i

theorem trace_cons_iff {i j : Fin 128} {a : Bool × Bool} {w : PairWord} :
    Trace i (a::w) j ↔ ∃ k, Edge i k a ∧ Trace k w j := by
  constructor
  · intro h
    cases h with
    | cons he ht => exact ⟨_, he, ht⟩
  · rintro ⟨k, he, ht⟩
    exact Trace.cons he ht

theorem historyRelation_nil (S : Set ContextNode) : historyRelation S [] = S := by
  ext t
  constructor
  · rintro ⟨s, hs, w, hw, ht, hB⟩
    have hw0 : w = [] := List.map_eq_nil_iff.mp hw
    subst w
    have hfirst : s.1 = t.1 := (trace_nil_iff _ _).mp ht
    have hsecond : s.2 = t.2 := hB
    have hst : s = t := Prod.ext hfirst hsecond
    exact hst ▸ hs
  · intro ht
    exact ⟨t, ht, [], rfl, Trace.nil _, rfl⟩

/-- Exact one-digit semantics: the new retained left bit advances the
equality state; its existential right bit advances the original boundary
belief.  This identity quantifies over ALL paired histories. -/
theorem historyRelation_cons (S : Set ContextNode) (a : Bool) (w : List Bool) :
    historyRelation S (a::w) = historyRelation (relationStep S a) w := by
  ext t
  constructor
  · rintro ⟨s, hs, p, hp, ht, hB⟩
    cases p with
    | nil => simp at hp
    | cons b p =>
      simp only [List.map_cons, List.cons.injEq] at hp
      obtain ⟨hhead, htail⟩ := hp
      obtain ⟨k, hstep, hrest⟩ := trace_cons_iff.mp ht
      refine ⟨(k, R148BoundaryObserver.leftPost s.2 b.2), ?_, p, htail, hrest, ?_⟩
      · refine ⟨s, hs, b.2, ?_, rfl⟩
        simpa only [← hhead] using hstep
      · exact hB
  · rintro ⟨s', hs', p, hp, ht, hB⟩
    obtain ⟨s, hs, b, hstep, hBstep⟩ := hs'
    refine ⟨s, hs, (a,b)::p, ?_, Trace.cons hstep ht, ?_⟩
    · simpa only [List.map_cons, hp]
    · change boundaryRead (R148BoundaryObserver.leftPost s.2 b)
        (p.map Prod.snd) = t.2
      rw [hBstep]
      exact hB

theorem historyRelation_eq_foldl (S : Set ContextNode) (a : List Bool) :
    historyRelation S a = a.foldl relationStep S := by
  induction a generalizing S with
  | nil => exact historyRelation_nil S
  | cons b a ih =>
    rw [historyRelation_cons, ih]
    rfl

def initialNode : ContextNode :=
  (zeroStateId, R148BoundaryObserver.rootSubset)

def actualContext (a : List Bool) : Set ContextNode :=
  historyRelation {initialNode} a

theorem mem_actualContext_iff (a : List Bool) (q : Fin 128) (B : BoundaryBelief) :
    (q,B) ∈ actualContext a ↔
      ∃ w : PairWord, w.map Prod.fst = a ∧ Trace zeroStateId w q ∧
        R148BoundaryObserver.leftRun (w.map Prod.snd) = B := by
  constructor
  · rintro ⟨s, hs, w, hw, ht, hB⟩
    have hs0 : s = initialNode := hs
    subst s
    exact ⟨w, hw, ht, hB⟩
  · rintro ⟨w, hw, ht, hB⟩
    exact ⟨initialNode, rfl, w, hw, ht, hB⟩

theorem actualContext_append_digit (a : List Bool) (b : Bool) :
    actualContext (a ++ [b]) = relationStep (actualContext a) b := by
  change historyRelation {initialNode} (a ++ [b]) =
    relationStep (historyRelation {initialNode} a) b
  simp only [historyRelation_eq_foldl, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- A finite row table needs only exact initial and one-step bindings.
This induction lifts them to every word, independently of the representative
prefix displayed for a row.  The row type may be instantiated with Fin 2579. -/
theorem row_read_historyRelation
    {I : Type} (row : I → Set ContextNode) (next : I → Bool → I)
    (hstep : ∀ i b, row (next i b) = relationStep (row i) b)
    (i : I) (a : List Bool) :
    row (a.foldl next i) = historyRelation (row i) a := by
  induction a generalizing i with
  | nil => exact (historyRelation_nil (row i)).symm
  | cons b a ih =>
    rw [List.foldl_cons, ih, hstep, ← historyRelation_cons]

theorem finite_rows_bind_all_histories
    {I : Type} (row : I → Set ContextNode) (next : I → Bool → I) (initial : I)
    (hzero : row initial = {initialNode})
    (hstep : ∀ i b, row (next i b) = relationStep (row i) b)
    (a : List Bool) :
    row (a.foldl next initial) = actualContext a := by
  rw [row_read_historyRelation row next hstep, hzero]
  rfl

/-- Every actual right address of the same physical point contributes its
own exact boundary belief to the context of the chosen left address, at
every depth.  The left prefix here is independent of the right address. -/
theorem actual_equal_prefix_context
    {d e : Digits} (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode d = originalCode e) (n : ℕ) :
    ∃ j : Fin 128,
      (j, R148BoundaryObserver.leftRun (List.ofFn (fun i : Fin n => e i.val))) ∈
        actualContext (List.ofFn (fun i : Fin n => d i.val)) ∧
      nativeState j = actualState d e n := by
  obtain ⟨j, ht, hj⟩ := actual_equal_prefix_trace hd he hcode n
  refine ⟨j, ?_, hj⟩
  apply (mem_actualContext_iff _ _ _).mpr
  refine ⟨pairPrefixAt d e 0 n, ?_, ht, ?_⟩
  · simp [pairPrefixAt, List.map_ofFn, Function.comp_def]
  · simp [pairPrefixAt, List.map_ofFn, Function.comp_def]

/- Remaining concrete finite-to-geometric joins, not conclusions of this
file:

* Instantiate `finite_rows_bind_all_histories` by the complete 2579-row
  table.  Each boundary id must denote its actual 102-state subset; the
  row initial value and BOTH digit successors must equal `relationStep`.
  Representative strings and row counts do not discharge these equalities.
* Bind all first-zero stopping completions to each actual source history,
  retaining the same binary cut and all four possible stopping lengths.
  The prefix/cell radius-two theorem is already supplied by
  `OriginalContextCandidateGeometry`.
* A positive normalized edge supplies its relative suffix `Trace`, carry
  difference, both initial phase equalities, and both forced completion
  schedules.  `relative_trace_all_history_addresses` then applies to any
  two actual histories in that row.  Its boundary belief must still be the
  actual `leftRun` of the query's left history, and its empty-belief route
  must be joined to the actual boundary-exclusion theorem.  Common code by
  itself is not an interior-portal conclusion.
-/

end RauzyN4.R148AllHistoryContextSemantics
