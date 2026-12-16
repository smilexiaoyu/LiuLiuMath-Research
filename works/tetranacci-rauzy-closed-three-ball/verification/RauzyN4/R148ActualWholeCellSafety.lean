import RauzyN4.R148RelativeBeliefPortals
import Mathlib.Tactic

/-!
All-block actual whole-cell safety.

Every complete original closed cell is contained in the actual original
interior iff its full one-sided boundary history is empty.  The reverse
direction constructs a genuine boundary point from a nonempty history:
finite outer trace, serial continuation, finite-state native carry
realization, and the already proved whole-frontier contact decomposition.

No stopping threshold, chosen representative history, boundary collar,
sphere/tile-ball theorem, or local-core image-zero hypothesis is used.
All definitions and proofs in this candidate are new in this namespace;
the candidate does not edit or override any accepted source.
-/

noncomputable section
open Set

namespace RauzyN4.R148ActualWholeCellSafety

open R148BoundaryObserverData R148BoundaryObserver
open R148BoundarySubsetData R148BoundarySubsetSemantics
open R148CarryCoordinates BinaryRuns OriginalStopping
open R148BoundaryPortalSemantics R148RelativeHistoryPortals

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

private abbrev OuterId := Fin 102

/-! Every one of the existing 102 states has an existing outgoing row.
This is a finite check of the 164-row table, not a liveness assumption. -/
private theorem outerSource_surjective : Function.Surjective outerSource := by
  decide +kernel

private theorem phaseStep_guard :
    ∀ (p : Fin 4) (a : Bool),
      (a = false ∨ p.val < 3) → Step p (phaseStep p a) a := by
  decide +kernel

private theorem outerEdge_native_data {s t : OuterId} {a e : Bool}
    (he : outerEdge s t a e) :
    toNative (outerState t).carry =
        carryNext (toNative (outerState s).carry) a e ∧
      Step (outerState s).leftPhase (outerState t).leftPhase a ∧
      Step (outerState s).rightPhase (outerState t).rightPhase e := by
  obtain ⟨r, hs, ha, he', ht, hcheck⟩ := outerEdge_checked_explicit he
  have hc :
      outerStep (outerState s) a e = outerState t ∧
        (a = false ∨ (outerState s).leftPhase.val < 3) ∧
        (e = false ∨ (outerState s).rightPhase.val < 3) := by
    simpa only [edgeAt, hs, ha, he', ht] using hcheck
  have hcarry : R148CarryCoordinates.step (outerState s).carry a e =
      (outerState t).carry := congrArg R148BoundaryObserverData.OuterState.carry hc.1
  have hleft : phaseStep (outerState s).leftPhase a =
      (outerState t).leftPhase :=
        congrArg R148BoundaryObserverData.OuterState.leftPhase hc.1
  have hright : phaseStep (outerState s).rightPhase e =
      (outerState t).rightPhase :=
        congrArg R148BoundaryObserverData.OuterState.rightPhase hc.1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [step_toNative] using congrArg toNative hcarry.symm
  · rw [← hleft]
    exact phaseStep_guard _ _ hc.2.1
  · rw [← hright]
    exact phaseStep_guard _ _ hc.2.2

/-! Finite paths retain the actual paired word, not merely the end state. -/
private inductive OuterTrace : OuterId → PairWord → OuterId → Prop
  | nil (i : OuterId) : OuterTrace i [] i
  | cons {i k j : OuterId} {a : Bool × Bool} {w : PairWord} :
      outerEdge i k a.1 a.2 → OuterTrace k w j → OuterTrace i (a :: w) j

private theorem mem_leftPost_path {S : Finset OuterId} {t : OuterId}
    {a : Bool} (ht : t ∈ leftPost S a) :
    ∃ s ∈ S, ∃ e : Bool, outerEdge s t a e := by
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp ht
  by_cases hguard : outerSource r ∈ S ∧ outerLeft r = a
  · have htarget : t = outerTarget r := by
      simpa only [if_pos hguard, Finset.mem_singleton] using hr
    refine ⟨outerSource r, hguard.1, outerRight r, ?_⟩
    exact ⟨r, rfl, hguard.2, rfl, htarget.symm⟩
  · simp only [if_neg hguard, Finset.notMem_empty] at hr

private theorem mem_leftRead_path (u : List Bool) (S : Finset OuterId)
    (t : OuterId) (ht : t ∈ u.foldl leftPost S) :
    ∃ s ∈ S, ∃ w : PairWord, w.map Prod.fst = u ∧ OuterTrace s w t := by
  induction u generalizing S t with
  | nil => exact ⟨t, ht, [], rfl, OuterTrace.nil t⟩
  | cons a u ih =>
      obtain ⟨k, hk, w, hw, htrace⟩ :=
        ih (S := leftPost S a) (t := t) ht
      obtain ⟨s, hs, e, hedge⟩ := mem_leftPost_path hk
      refine ⟨s, hs, (a, e) :: w, ?_, OuterTrace.cons hedge htrace⟩
      simpa only [List.map_cons, hw]

/-! Serial continuation, starting at every state of the original graph. -/
private def nextRow (s : OuterId) : Fin 164 :=
  Classical.choose (outerSource_surjective s)

private theorem nextRow_source (s : OuterId) : outerSource (nextRow s) = s :=
  Classical.choose_spec (outerSource_surjective s)

private def continuationState (s : OuterId) : ℕ → OuterId
  | 0 => s
  | n + 1 => outerTarget (nextRow (continuationState s n))

private def continuationLeft (s : OuterId) : Digits :=
  fun n => outerLeft (nextRow (continuationState s n))

private def continuationRight (s : OuterId) : Digits :=
  fun n => outerRight (nextRow (continuationState s n))

private theorem continuation_edge (s : OuterId) (n : ℕ) :
    outerEdge (continuationState s n) (continuationState s (n + 1))
      (continuationLeft s n) (continuationRight s n) := by
  exact ⟨nextRow (continuationState s n), nextRow_source _, rfl, rfl, rfl⟩

private theorem continuation_left_phasePath (s : OuterId) :
    PhasePath (outerState s).leftPhase (continuationLeft s) := by
  refine ⟨fun n => (outerState (continuationState s n)).leftPhase, rfl, ?_⟩
  intro n
  exact (outerEdge_native_data (continuation_edge s n)).2.1

private theorem continuation_right_phasePath (s : OuterId) :
    PhasePath (outerState s).rightPhase (continuationRight s) := by
  refine ⟨fun n => (outerState (continuationState s n)).rightPhase, rfl, ?_⟩
  intro n
  exact (outerEdge_native_data (continuation_edge s n)).2.2

private theorem continuation_code_difference (s : OuterId) :
    originalCode (continuationRight s) - originalCode (continuationLeft s) =
      proj (toNative (outerState s).carry) := by
  exact OriginalEqualityContinuation.infinite_carry_code_difference_of_finite_state
    (fun i : OuterId => toNative (outerState i).carry) (continuationState s)
    (continuationLeft s) (continuationRight s)
    (fun n => toNative (outerState (continuationState s n)).carry)
    (fun _ => rfl) (fun n => (outerEdge_native_data (continuation_edge s n)).1)

private theorem phasePath_prepend {r0 r1 : Fin 4} {a : Bool} {d : Digits}
    (hstep : Step r0 r1 a) (hd : PhasePath r1 d) :
    PhasePath r0 (cons a d) := by
  obtain ⟨r, hr0, hr⟩ := hd
  let p : ℕ → Fin 4
    | 0 => r0
    | n + 1 => r n
  refine ⟨p, rfl, ?_⟩
  intro n
  cases n with
  | zero =>
      change Step r0 (r 0) a
      rwa [hr0]
  | succ n => exact hr n

private theorem outerTrace_phase_paths {i j : OuterId} {w : PairWord}
    (ht : OuterTrace i w j) :
    PhasePath (outerState i).leftPhase (prefixLeft w (continuationLeft j)) ∧
      PhasePath (outerState i).rightPhase (prefixRight w (continuationRight j)) := by
  induction ht with
  | nil => exact ⟨continuation_left_phasePath _, continuation_right_phasePath _⟩
  | cons he ht ih =>
      have hphase := outerEdge_native_data he
      exact ⟨phasePath_prepend hphase.2.1 ih.1,
        phasePath_prepend hphase.2.2 ih.2⟩

private theorem outerTrace_native_carry {i j : OuterId} {w : PairWord}
    (ht : OuterTrace i w j) :
    wordCarry (toNative (outerState i).carry) w = toNative (outerState j).carry := by
  induction ht with
  | nil => rfl
  | cons he ht ih =>
      have hcarry := (outerEdge_native_data he).1
      rw [wordCarry, ← hcarry]
      exact ih

private theorem outerTrace_realizes_full_addresses {i j : OuterId} {w : PairWord}
    (ht : OuterTrace i w j) :
    Admissible (prefixLeft w (continuationLeft j)) ∧
      Admissible (prefixRight w (continuationRight j)) ∧
      originalCode (prefixRight w (continuationRight j)) -
          originalCode (prefixLeft w (continuationLeft j)) =
        proj (toNative (outerState i).carry) := by
  obtain ⟨hl, hr⟩ := outerTrace_phase_paths ht
  refine ⟨phasePath_admissible hl, phasePath_admissible hr, ?_⟩
  apply prefix_difference
  rw [outerTrace_native_carry ht]
  exact continuation_code_difference j

/-! A nonempty FULL history produces a genuine point on the original
frontier in the WHOLE closed cell, including all coloured/free tails. -/
theorem nonempty_boundary_history_actual_contact (b : Blocks)
    (h : (leftRun ((word b).map Prod.snd)).Nonempty) :
    ∃ x : stablePlane, x ∈ planeCell b ∧ x ∈ frontier (planeTranslate 0) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs, w, hw, htrace⟩ :=
    mem_leftRead_path ((word b).map Prod.snd) rootSubset t ht
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
  have hrootTrace : OuterTrace (outerRoot i) w t := by
    rw [hi]
    exact htrace
  have hreal := outerTrace_realizes_full_addresses hrootTrace
  have hprefix : prefixRight (word b) (continuationLeft t) =
      prefixLeft w (continuationLeft t) := by
    rw [prefixRight_foldr, prefixLeft_foldr, hw]
  let x : stablePlane := planeCode (prefixLeft w (continuationLeft t))
  have hcell : x ∈ planeCell b := by
    change originalCode (prefixLeft w (continuationLeft t)) ∈ cylinder b
    refine ⟨continuationLeft t, ?_, ?_⟩
    · rw [hprefix]
      exact hreal.1
    · rw [hprefix]
  let r : Z4 := toNative (archiveRoot i)
  have hr : r ∈ eighteenShifts := archiveRoot_native_mem i
  have hproj : proj r = latticeVec r :=
    P_eq_self (latticeVec_mem (eighteen_a3_ne_zero hr).1)
  have hrootProj : proj (toNative (outerState (outerRoot i)).carry) =
      -latticeVec r := by
    rw [root_carry_checked i, toNative_neg]
    change proj (-r) = -latticeVec r
    have hneg : proj (-r) = -proj r := by
      simpa using (proj_sub (0 : Z4) r)
    rw [hneg, hproj]
  have hdifference :
      originalCode (prefixRight w (continuationRight t)) -
          originalCode (prefixLeft w (continuationLeft t)) = -latticeVec r :=
    hreal.2.2.trans hrootProj
  have htranslated :
      originalCode (prefixLeft w (continuationLeft t)) - latticeVec r =
        originalCode (prefixRight w (continuationRight t)) := by
    calc
      _ = originalCode (prefixLeft w (continuationLeft t)) +
          (originalCode (prefixRight w (continuationRight t)) -
            originalCode (prefixLeft w (continuationLeft t))) := by
        rw [hdifference]
        abel
      _ = _ := by abel
  refine ⟨x, hcell, ?_⟩
  rw [original_frontier_eq_eighteen_contacts]
  apply Set.mem_iUnion₂.mpr
  refine ⟨r, hr, ?_, ?_⟩
  · change originalCode (prefixLeft w (continuationLeft t)) ∈ translatedTile 0
    rw [translatedTile_zero]
    exact ⟨prefixLeft w (continuationLeft t), hreal.1, rfl⟩
  · change originalCode (prefixLeft w (continuationLeft t)) - latticeVec r ∈ originalTile
    rw [htranslated]
    exact ⟨prefixRight w (continuationRight t), hreal.2.1, rfl⟩

private theorem dfaRunAt_prefixRight (w : PairWord) (tail : Digits) :
    dfaRunAt (prefixRight w tail) w.length = dfaRun (w.map Prod.snd) := by
  rw [prefixRight_foldr]
  simpa only [List.length_map] using dfaRunAt_foldr (w.map Prod.snd) tail

/-- Exact actual safety of EVERY complete closed original cell. -/
theorem whole_planeCell_safe_iff_empty_boundary_history (b : Blocks) :
    planeCell b ⊆ interior (planeTranslate 0) ↔
      leftRun ((word b).map Prod.snd) = ∅ := by
  constructor
  · intro hsafe
    by_contra hnonempty
    obtain ⟨x, hcell, hfront⟩ := nonempty_boundary_history_actual_contact b
      (Finset.nonempty_iff_ne_empty.mpr hnonempty)
    exact hfront.2 (hsafe hcell)
  · intro hempty x hx
    have hdfa : dfaRun ((word b).map Prod.snd) = emptyBoundaryId := by
      apply (R148RelativeBeliefPortals.boundarySubset_empty_iff _).mp
      rw [dfaRun_leftRun]
      exact hempty
    change (x : R4) ∈ cylinder b at hx
    obtain ⟨tail, hlegal, hcode⟩ := hx
    have hread : dfaRunAt (prefixRight (word b) tail) (word b).length =
        emptyBoundaryId := by
      rw [dfaRunAt_prefixRight]
      exact hdfa
    have hinterior := actual_dfaRunAt_empty_planeCode_interior hlegal hread
    have hpoint : planeCode (prefixRight (word b) tail) = x := Subtype.ext hcode
    simpa only [hpoint] using hinterior

/-- Same exact safety predicate at the existing 236-state DFA id. -/
theorem whole_planeCell_safe_iff_empty_boundary_dfa (b : Blocks) :
    planeCell b ⊆ interior (planeTranslate 0) ↔
      dfaRun ((word b).map Prod.snd) = emptyBoundaryId := by
  rw [whole_planeCell_safe_iff_empty_boundary_history, ← dfaRun_leftRun]
  exact R148RelativeBeliefPortals.boundarySubset_empty_iff _

/-- Nonempty history is precisely actual whole-cell boundary contact. -/
theorem whole_planeCell_boundary_contact_iff_history_nonempty (b : Blocks) :
    (planeCell b ∩ frontier (planeTranslate 0)).Nonempty ↔
      (leftRun ((word b).map Prod.snd)).Nonempty := by
  constructor
  · rintro ⟨x, hcell, hfront⟩
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    have hsafe := (whole_planeCell_safe_iff_empty_boundary_history b).mpr hempty
    exact hfront.2 (hsafe hcell)
  · intro h
    obtain ⟨x, hcell, hfront⟩ := nonempty_boundary_history_actual_contact b h
    exact ⟨x, hcell, hfront⟩

end RauzyN4.R148ActualWholeCellSafety
