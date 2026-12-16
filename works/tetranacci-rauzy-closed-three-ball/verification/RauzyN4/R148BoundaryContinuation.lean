import RauzyN4.R148BoundaryObserver
import RauzyN4.OriginalBinaryRuns
import RauzyN4.Boundary

/-! # R148: from an actual carry path to the 102-state outer graph

The 102 frozen states are not obtained by replacing the native carry set by
twentyEightCarries alone.  The latter, crossed with the two run phases, has
many more live states.  The finite post computation below records the exact
fact needed here: from an outer state, a target which is still in the native
28-carry box is either another outer state or one of two balanced phase
exceptions.  Those two exceptions are ruled out for an actual pair of
admissible addresses by the balanced-carry transition and the phase-3 guard.

This is the soundness bridge for R148BoundaryObserver.BoundaryOuterContinuation.
It does not use observe, and it does not identify the 236 left powerset with
the 102 product graph.
-/

noncomputable section
open Set
namespace RauzyN4.R148BoundaryContinuation
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

open RauzyN4.R148BoundaryObserver
open RauzyN4.R148BoundaryObserverData

abbrev State := Fin 102

@[ext]
structure PhaseState where
  carry : Z4
  leftPhase : Fin 4
  rightPhase : Fin 4
deriving DecidableEq

def phaseEdge (s t : PhaseState) (a e : Bool) : Prop :=
  t.carry = carryNext s.carry a e ∧
  RauzyN4.BinaryRuns.Step s.leftPhase t.leftPhase a ∧
  RauzyN4.BinaryRuns.Step s.rightPhase t.rightPhase e

instance phaseEdge_decidable (s t : PhaseState) (a e : Bool) :
    Decidable (phaseEdge s t a e) := by
  unfold phaseEdge RauzyN4.BinaryRuns.Step
  infer_instance

/- All native carries in this graph are explicitly restricted to the already
proved 28-carry finite set. -/
def phaseStates : Finset PhaseState :=
  ((twentyEightCarries.product (Finset.univ : Finset (Fin 4))).product
      (Finset.univ : Finset (Fin 4))).image
    (fun p =>
      { carry := p.1.1
        leftPhase := p.1.2
        rightPhase := p.2 })

def outerPhaseState (i : State) : PhaseState :=
  { carry := R148CarryCoordinates.toNative (outerState i).carry
    leftPhase := (outerState i).leftPhase
    rightPhase := (outerState i).rightPhase }

def outerImage : Finset PhaseState :=
  Finset.univ.image outerPhaseState

def rootNativeState (i : Fin 18) : PhaseState :=
  { carry := R148CarryCoordinates.toNative
      (-R148CarryCoordinates.archiveRoot i)
    leftPhase := 0
    rightPhase := 0 }

theorem outer_root_phase_eq (i : Fin 18) :
    outerPhaseState (outerRoot i) = rootNativeState i := by
  fin_cases i <;> decide +kernel

/- The only two targets in the native 28-carry phase box which are reachable
from the 102-state outer image by a legal pair edge but are not themselves in
that image. -/
def badLeftState : PhaseState :=
  { carry := ![-1,1,1,-1], leftPhase := 3, rightPhase := 2 }

def badRightState : PhaseState :=
  { carry := ![1,-1,-1,1], leftPhase := 2, rightPhase := 3 }

def badStates : Finset PhaseState := {badLeftState, badRightState}

def phasePost (S : Finset PhaseState) (a e : Bool) : Finset PhaseState :=
  S.biUnion (fun s => phaseStates.filter (fun t => phaseEdge s t a e))

def fastLegal (s : PhaseState) (a e : Bool) : Prop :=
  (a = false ∨ s.leftPhase.val < 3) ∧
    (e = false ∨ s.rightPhase.val < 3)

instance fastLegal_decidable (s : PhaseState) (a e : Bool) :
    Decidable (fastLegal s a e) := by
  unfold fastLegal
  infer_instance

def fastTarget (s : PhaseState) (a e : Bool) : PhaseState :=
  { carry := carryNext s.carry a e
    leftPhase := phaseStep s.leftPhase a
    rightPhase := phaseStep s.rightPhase e }

/- This is the only phase computation used by the optimized certificate.
It is the same 4×4×2 finite fact used by the all-history semantics. -/
instance (r t : Fin 4) (b : Bool) : Decidable (RauzyN4.BinaryRuns.Step r t b) := by
  unfold RauzyN4.BinaryRuns.Step
  infer_instance

theorem binary_step_exact :
    ∀ r t : Fin 4, ∀ b : Bool,
      RauzyN4.BinaryRuns.Step r t b →
        t = phaseStep r b ∧ (b = false ∨ r.val < 3) := by
  decide +kernel

theorem phaseEdge_fast_exact {s t : PhaseState} {a e : Bool}
    (h : phaseEdge s t a e) :
    t = fastTarget s a e ∧ fastLegal s a e := by
  rcases h with ⟨hc, hl, hr⟩
  have hl' := binary_step_exact s.leftPhase t.leftPhase a hl
  have hr' := binary_step_exact s.rightPhase t.rightPhase e hr
  have htarget : t = fastTarget s a e := by
    cases s with
    | mk sc sl sr =>
        cases t with
        | mk tc tl tr =>
            simp only [fastTarget] at ⊢
            cases hc
            cases hl'.1
            cases hr'.1
            rfl
  exact ⟨htarget, ⟨hl'.2, hr'.2⟩⟩

/- The sole literal computation: at most 102 × 4 source/digit cases.
Unlike `phasePost_outer_subset`, no target `t : PhaseState` is quantified. -/
theorem fastTarget_outer_subset :
    ∀ i : State, ∀ a e : Bool,
      fastLegal (outerPhaseState i) a e →
        (fastTarget (outerPhaseState i) a e).carry ∈ twentyEightCarries →
        fastTarget (outerPhaseState i) a e ∈ outerImage ∪ badStates := by
  decide +kernel

/- Reconstruction of the original post statement from deterministic phase
semantics.  The `phaseStates` membership witness is retained only because it
is part of the original definition; it is not searched by the certificate. -/
theorem phasePost_outer_subset (a e : Bool) :
    phasePost outerImage a e ⊆ outerImage ∪ badStates := by
  intro t ht
  rcases Finset.mem_biUnion.mp ht with ⟨s, hs, ht⟩
  rcases Finset.mem_filter.mp ht with ⟨htstate, hedge⟩
  rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
  have hexact := phaseEdge_fast_exact hedge
  have hcarry : t.carry ∈ twentyEightCarries := by
    rcases Finset.mem_image.mp htstate with ⟨u, hu, hut⟩
    rw [← hut]
    exact (Finset.mem_product.mp (Finset.mem_product.mp hu).1).1
  rw [hexact.1] at hcarry ⊢
  exact fastTarget_outer_subset i a e hexact.2 hcarry


/- The reverse finite lookup turns an edge between two table images back into
the generated 164-row relation used by the left observer. -/
theorem phaseEdge_index_to_outerEdge :
    ∀ i j : State, ∀ a e : Bool,
      phaseEdge (outerPhaseState i) (outerPhaseState j) a e →
        outerEdge i j a e := by
  decide

theorem phaseState_mem_of_carry_mem {q : Z4} (hq : q ∈ twentyEightCarries)
    (l r : Fin 4) :
    ({ carry := q, leftPhase := l, rightPhase := r } : PhaseState) ∈
      phaseStates := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨((q, l), r), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    exact Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩
  · rfl

/- Central symmetry of the exact 18 contact vectors, needed only to orient a
contact vector as the negative of the frozen root identity. -/
theorem neg_mem_eighteenShifts {q : Z4} (hq : q ∈ eighteenShifts) :
    -q ∈ eighteenShifts := by
  simp only [eighteenShifts, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
  rcases hq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

/- The two residual states are balanced, but their legal successors do not
have equal digits.  These are the exact one-sided finite facts needed below;
they are deliberately stated at the concrete carries rather than as the
false symmetric assertion `a = e` for every balanced carry. -/
theorem bad_left_successor_left_true {a e : Bool}
    (hs : carryNext ![-1,1,1,-1] a e ∈ twentyEightCarries) :
    a = true := by
  revert a e
  decide

theorem bad_right_successor_right_true {a e : Bool}
    (hs : carryNext ![1,-1,-1,1] a e ∈ twentyEightCarries) :
    e = true := by
  revert a e
  decide

/- An actual carry path cannot visit either of the two residual phase states.
The proof uses only the proved actual_carry_mem theorem and the no-1111 phase
path equations, not an assumed correspondence with the frozen table. -/
theorem actual_not_bad
    {q : Z4} {d e : Digits}
    (hq : q ∈ eighteenShifts)
    (hcode : originalCode e - originalCode d = P (latticeVec q))
    {rL rR : ℕ → Fin 4}
    (hL : ∀ n, RauzyN4.BinaryRuns.Step (rL n) (rL (n + 1)) (d n))
    (hR : ∀ n, RauzyN4.BinaryRuns.Step (rR n) (rR (n + 1)) (e n))
    {n : ℕ}
    (hbad :
      ({ carry := intCarry q d e n, leftPhase := rL n,
          rightPhase := rR n } : PhaseState) = badLeftState ∨
      ({ carry := intCarry q d e n, leftPhase := rL n,
          rightPhase := rR n } : PhaseState) = badRightState) :
    False := by
  have hnext :
      intCarry q d e (n + 1) ∈ twentyEightCarries :=
    actual_carry_mem hq hcode (n + 1)
  have hnext' :
      carryNext (intCarry q d e n) (d n) (e n) ∈ twentyEightCarries := by
    simpa [intCarry] using hnext
  rcases hbad with hbad | hbad
  · have hqeq : intCarry q d e n = ![-1,1,1,-1] := by
      simpa [badLeftState] using congrArg PhaseState.carry hbad
    have hdigit : d n = true := by
      apply bad_left_successor_left_true
      simpa [hqeq] using hnext'
    have hphase : rL n = (3 : Fin 4) := by
      simpa [badLeftState] using congrArg PhaseState.leftPhase hbad
    have hs := hL n
    have heq : (rL (n + 1)).val = (rL n).val + 1 := by
      simpa [RauzyN4.BinaryRuns.Step, hdigit] using hs
    have hlt := (rL (n + 1)).isLt
    rw [hphase] at heq
    omega
  · have hqeq : intCarry q d e n = ![1,-1,-1,1] := by
      simpa [badRightState] using congrArg PhaseState.carry hbad
    have edigit : e n = true := by
      apply bad_right_successor_right_true
      simpa [hqeq] using hnext'
    have hphase : rR n = (3 : Fin 4) := by
      simpa [badRightState] using congrArg PhaseState.rightPhase hbad
    have hs := hR n
    have heq : (rR (n + 1)).val = (rR n).val + 1 := by
      simpa [RauzyN4.BinaryRuns.Step, edigit] using hs
    have hlt := (rR (n + 1)).isLt
    rw [hphase] at heq
    omega

def actualPhaseState (q : Z4) (d e : Digits)
    (rL rR : ℕ → Fin 4) (n : ℕ) : PhaseState :=
  { carry := intCarry q d e n
    leftPhase := rL n
    rightPhase := rR n }

theorem actual_phase_state_mem
    {q : Z4} {d e : Digits} (hq : q ∈ eighteenShifts)
    (hcode : originalCode e - originalCode d = P (latticeVec q))
    (rL rR : ℕ → Fin 4) (n : ℕ) :
    actualPhaseState q d e rL rR n ∈ phaseStates := by
  exact phaseState_mem_of_carry_mem
    (actual_carry_mem hq hcode n) (rL n) (rR n)

theorem actual_phase_edge
    {q : Z4} {d e : Digits} (rL rR : ℕ → Fin 4)
    (hL : ∀ n, RauzyN4.BinaryRuns.Step (rL n) (rL (n + 1)) (d n))
    (hR : ∀ n, RauzyN4.BinaryRuns.Step (rR n) (rR (n + 1)) (e n))
    (n : ℕ) :
    phaseEdge (actualPhaseState q d e rL rR n)
      (actualPhaseState q d e rL rR (n + 1)) (d n) (e n) := by
  refine ⟨?_, hL n, hR n⟩
  simp [actualPhaseState, intCarry, intCarry]

theorem actual_phase_state_outer
    (i : Fin 18) {d e : Digits}
    (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode e - originalCode d =
      P (latticeVec
        (R148CarryCoordinates.toNative
          (-R148CarryCoordinates.archiveRoot i)))) :
    ∃ (rL rR : ℕ → Fin 4),
      rL 0 = 0 ∧ rR 0 = 0 ∧
      (∀ n, RauzyN4.BinaryRuns.Step (rL n) (rL (n + 1)) (d n)) ∧
      (∀ n, RauzyN4.BinaryRuns.Step (rR n) (rR (n + 1)) (e n)) ∧
      (∀ n, actualPhaseState
          (R148CarryCoordinates.toNative
            (-R148CarryCoordinates.archiveRoot i)) d e rL rR n ∈
          outerImage) := by
  obtain ⟨rL, hrL0, hL⟩ := RauzyN4.BinaryRuns.admissible_phasePath hd
  obtain ⟨rR, hrR0, hR⟩ := RauzyN4.BinaryRuns.admissible_phasePath he
  let q := R148CarryCoordinates.toNative
    (-R148CarryCoordinates.archiveRoot i)
  have hq : q ∈ eighteenShifts := by
    dsimp [q]
    rw [R148CarryCoordinates.toNative_neg]
    exact neg_mem_eighteenShifts
      (R148CarryCoordinates.archiveRoot_native_mem i)
  have hstate : ∀ n, actualPhaseState q d e rL rR n ∈ outerImage := by
    intro n
    induction n with
    | zero =>
        have hroot :
            actualPhaseState q d e rL rR 0 =
              rootNativeState i := by
          ext <;> simp [actualPhaseState, intCarry, q, rootNativeState, hrL0, hrR0]
        rw [hroot, ← outer_root_phase_eq i]
        exact Finset.mem_image.mpr ⟨outerRoot i, Finset.mem_univ _, rfl⟩
    | succ n ih =>
        have ht :
            actualPhaseState q d e rL rR (n + 1) ∈ phaseStates :=
          actual_phase_state_mem hq hcode rL rR (n + 1)
        have hp :
            actualPhaseState q d e rL rR (n + 1) ∈
              phasePost outerImage (d n) (e n) := by
          apply Finset.mem_biUnion.mpr
          refine ⟨actualPhaseState q d e rL rR n, ih, ?_⟩
          exact Finset.mem_filter.mpr ⟨ht, actual_phase_edge rL rR hL hR n⟩
        have hpost := phasePost_outer_subset (d n) (e n) hp
        rcases Finset.mem_union.mp hpost with hout | hbad
        · exact hout
        · simp only [badStates, Finset.mem_insert, Finset.mem_singleton] at hbad
          rcases hbad with hbad | hbad
          · exact (actual_not_bad hq hcode hL hR (n := n + 1) (Or.inl hbad)).elim
          · exact (actual_not_bad hq hcode hL hR (n := n + 1) (Or.inr hbad)).elim
  exact ⟨rL, rR, hrL0, hrR0, hL, hR, hstate⟩

/- The unconditional product-path theorem consumed by the left observer. -/
theorem actual_outer_path_for_root
    (i : Fin 18) {d e : Digits}
    (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode e - originalCode d =
      P (latticeVec
        (R148CarryCoordinates.toNative
          (-R148CarryCoordinates.archiveRoot i)))) :
    RauzyN4.R148BoundaryObserver.OuterPath i d e := by
  obtain ⟨rL, rR, hrL0, hrR0, hL, hR, hstate⟩ :=
    actual_phase_state_outer i hd he hcode
  have hidx : ∀ n, ∃ j : State,
      outerPhaseState j =
        actualPhaseState
          (R148CarryCoordinates.toNative
            (-R148CarryCoordinates.archiveRoot i)) d e rL rR n := by
    intro n
    rcases Finset.mem_image.mp (hstate n) with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let s : ℕ → State
    | 0 => outerRoot i
    | n+1 => Classical.choose (hidx (n+1))
  have hs : ∀ n, outerPhaseState (s n) =
      actualPhaseState (R148CarryCoordinates.toNative
        (-R148CarryCoordinates.archiveRoot i)) d e rL rR n := by
    intro n
    cases n with
    | zero =>
      change outerPhaseState (outerRoot i) = _
      rw [outer_root_phase_eq]
      ext <;> simp [actualPhaseState, intCarry, rootNativeState, hrL0, hrR0]
    | succ n => exact Classical.choose_spec (hidx (n+1))
  have hs0 : s 0 = outerRoot i := rfl
  have hsstep : ∀ n, outerEdge (s n) (s (n + 1)) (d n) (e n) := by
    intro n
    apply phaseEdge_index_to_outerEdge
    rw [hs n, hs (n + 1)]
    exact actual_phase_edge rL rR hL hR n
  exact ⟨s, hs0, hsstep⟩

/- This is the version that starts with an arbitrary physical contact vector.
The parent can obtain hq from original_frontier_eq_eighteen_contacts and
then feed the returned root and path to BoundaryOuterContinuation. -/
theorem actual_outer_path_of_contact
    {q : Z4} (hq : q ∈ eighteenShifts)
    {d e : Digits} (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode e - originalCode d = proj q) :
    ∃ i : Fin 18,
      R148CarryCoordinates.toNative
          (-R148CarryCoordinates.archiveRoot i) = q ∧
      RauzyN4.R148BoundaryObserver.OuterPath i d e := by
  have hneg : -q ∈ eighteenShifts := neg_mem_eighteenShifts hq
  have himage : -q ∈
      Finset.univ.image (fun i : Fin 18 =>
        R148CarryCoordinates.toNative
          (R148CarryCoordinates.archiveRoot i)) := by
    rw [R148CarryCoordinates.archiveRoot_native_range]
    exact hneg
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himage
  have hroot :
      R148CarryCoordinates.toNative
          (-R148CarryCoordinates.archiveRoot i) = q := by
    rw [R148CarryCoordinates.toNative_neg, hi]
    simp
  have hrootcode : originalCode e - originalCode d =
      P (latticeVec
        (R148CarryCoordinates.toNative
          (-R148CarryCoordinates.archiveRoot i))) := by
    simpa [proj, hroot] using hcode
  exact ⟨i, hroot, actual_outer_path_for_root i hd he hrootcode⟩

/- The geometric entry point: the proved whole-frontier contact decomposition
supplies an actual right address for every boundary point.  The sign is fixed
by `translatedTile q = {x | x - latticeVec q ∈ originalTile}`: if `d` codes
the point in tile zero and `e` codes the point in tile `q`, then
`originalCode e - originalCode d = proj (-q)`. -/
theorem actual_boundary_outer_continuation :
    BoundaryOuterContinuation := by
  intro x hx d hd hxd
  rw [original_frontier_eq_eighteen_contacts] at hx
  obtain ⟨q, hq, hx0, hxq⟩ := mem_iUnion₂.mp hx
  have htq : (x : R4) - latticeVec q ∈ originalTile := by
    change (x : R4) - latticeVec q ∈ originalTile at hxq
    exact hxq
  obtain ⟨e, he, heq⟩ := htq
  have hqplane : latticeVec q ∈ stablePlane :=
    latticeVec_mem (eighteen_a3_ne_zero hq).1
  have hcode : originalCode e - originalCode d = proj (-q) := by
    calc
      originalCode e - originalCode d =
          ((x : R4) - latticeVec q) - (x : R4) := by
            rw [heq, hxd]
      _ = -latticeVec q := by abel
      _ = -proj q := by
        rw [proj, P_eq_self hqplane]
      _ = proj (-q) := by
        symm
        simpa using (proj_sub (0 : Z4) q)
  obtain ⟨i, hroot, hpath⟩ :=
    actual_outer_path_of_contact (q := -q)
      (neg_mem_eighteenShifts hq) hd he hcode
  refine ⟨i, e, he, ?_, hpath⟩
  simpa [hroot] using hcode

end RauzyN4.R148BoundaryContinuation
