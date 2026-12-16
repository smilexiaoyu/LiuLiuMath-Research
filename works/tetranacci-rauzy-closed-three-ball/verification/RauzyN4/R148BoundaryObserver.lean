import RauzyN4.R148BoundaryObserverData

/-! # R148: the frozen one-sided boundary observer

This file keeps the finite observer separate from the geometric part of the
boundary argument.  `outerEdge` is the *two-sided* frozen graph edge and
`leftPost` existentially forgets the right digit.  In particular this is not
`observe` and does not identify a left-prefix state with a pair observer.

The generated graph is only the 102-state outer graph from the pinned frozen
certificate.  The theorem `boundary_outer_continuation` is the exact bridge
which a geometric/finite-carry proof must provide: every actual boundary
contact must admit a right address whose carry path remains in this graph.
Keeping that bridge as a named hypothesis prevents the 35-carry/28-carry
distinction, and the dead successors of the 102-state graph, from being
silently discarded.
-/

noncomputable section
open Set
namespace RauzyN4.R148BoundaryObserver
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

open RauzyN4.R148BoundaryObserverData

abbrev State := Fin 102
abbrev OuterState := RauzyN4.R148BoundaryObserverData.OuterState

/-! The phase update is intentionally total.  The edge checker below also
checks that a true digit is only used at phase 0, 1, or 2, so the wrapped
`Fin 4` value at phase 3 is never accepted as a legal edge. -/
def phaseStep (p : Fin 4) (a : Bool) : Fin 4 :=
  if a then p + 1 else 0

def outerStep (s : OuterState) (a e : Bool) : OuterState :=
  { carry := R148CarryCoordinates.step s.carry a e
    leftPhase := phaseStep s.leftPhase a
    rightPhase := phaseStep s.rightPhase e }

def edgeAt (i : Fin 164) : Prop :=
  outerStep (outerState (outerSource i)) (outerLeft i) (outerRight i) =
      outerState (outerTarget i) ∧
    (outerLeft i = false ∨ (outerState (outerSource i)).leftPhase.val < 3) ∧
    (outerRight i = false ∨ (outerState (outerSource i)).rightPhase.val < 3)

instance edgeAt_decidable (i : Fin 164) : Decidable (edgeAt i) := by
  unfold edgeAt
  infer_instance

/-! This is a closed finite computation over all 164 generated rows. -/
theorem edge_checked : ∀ i : Fin 164, edgeAt i := by
  decide

def rootSubset : Finset State := Finset.univ.image outerRoot

theorem root_carry_checked (i : Fin 18) :
    (outerState (outerRoot i)).carry =
      -R148CarryCoordinates.archiveRoot i := by
  fin_cases i <;> decide

theorem root_card : rootSubset.card = 18 := by
  decide

/-! A row of the frozen graph.  The right bit remains explicit here; only
`leftPost` below performs existential right-bit elimination. -/
def outerEdge (s t : State) (a e : Bool) : Prop :=
  ∃ i : Fin 164,
    outerSource i = s ∧ outerLeft i = a ∧ outerRight i = e ∧
      outerTarget i = t

instance outerEdge_decidable (s t : State) (a e : Bool) :
    Decidable (outerEdge s t a e) := by
  unfold outerEdge
  infer_instance

theorem outerEdge_checked {s t : State} {a e : Bool}
    (h : outerEdge s t a e) :
    edgeAt (Classical.choose h) := by
  exact edge_checked (Classical.choose h)

/-! The preceding theorem is useful for consumers that need the chosen row,
whereas this version exposes the equalities needed to rewrite the table. -/
theorem outerEdge_checked_explicit {s t : State} {a e : Bool}
    (h : outerEdge s t a e) :
    ∃ i : Fin 164,
      outerSource i = s ∧ outerLeft i = a ∧ outerRight i = e ∧
        outerTarget i = t ∧ edgeAt i := by
  rcases h with ⟨i, hsource, hleft, hright, htarget⟩
  exact ⟨i, hsource, hleft, hright, htarget, edge_checked i⟩

/-! One left digit advances a finite set by allowing either right digit. -/
def leftPost (S : Finset State) (a : Bool) : Finset State :=
  Finset.univ.biUnion (fun i : Fin 164 =>
    if outerSource i ∈ S ∧ outerLeft i = a then {outerTarget i} else ∅)

def leftRunAt (d : Digits) : ℕ → Finset State
  | 0 => rootSubset
  | n + 1 => leftPost (leftRunAt d n) (d n)

def leftRun (w : List Bool) : Finset State :=
  w.foldl (fun S a => leftPost S a) rootSubset

theorem outerEdge_mem_leftPost {S : Finset State} {s t : State}
    {a e : Bool} (hs : s ∈ S) (he : outerEdge s t a e) :
    t ∈ leftPost S a := by
  obtain ⟨i,hsource,hleft,hright,htarget⟩ := he
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  simp only [hsource,hleft,hs,and_self,if_true,Finset.mem_singleton]
  exact htarget.symm

/-! An actual two-sided frozen path projects to every one-sided run set. -/
def OuterPath (i : Fin 18) (d e : Digits) : Prop :=
  ∃ s : ℕ → State,
    s 0 = outerRoot i ∧
      ∀ n, outerEdge (s n) (s (n + 1)) (d n) (e n)

theorem path_state_mem_leftRunAt {i : Fin 18} {d e : Digits}
    {s : ℕ → State} (hs0 : s 0 = outerRoot i)
    (hstep : ∀ n, outerEdge (s n) (s (n + 1)) (d n) (e n)) :
    ∀ n, s n ∈ leftRunAt d n := by
  intro n
  induction n with
  | zero =>
      change s 0 ∈ rootSubset
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ _, hs0.symm⟩
  | succ n ih =>
      change s (n + 1) ∈ leftPost (leftRunAt d n) (d n)
      exact outerEdge_mem_leftPost ih (hstep n)

theorem path_mem_leftRunAt {i : Fin 18} {d e : Digits}
    (hpath : OuterPath i d e) (n : ℕ) :
    (leftRunAt d n).Nonempty := by
  rcases hpath with ⟨s, hs0, hstep⟩
  exact ⟨s n, path_state_mem_leftRunAt hs0 hstep n⟩

/-! The finite witness used by the actual boundary theorem.  The code
equation deliberately contains `toNative (-archiveRoot i)`: the frozen roots
are the negative of the carry difference for the chosen left address. -/
def BoundaryOuterContinuation : Prop :=
  ∀ {x : stablePlane}, x ∈ frontier (planeTranslate 0) →
    ∀ (d : Digits), Admissible d → originalCode d = (x : R4) →
      ∃ (i : Fin 18) (e : Digits),
        Admissible e ∧
        originalCode e - originalCode d =
          proj (R148CarryCoordinates.toNative
            (-R148CarryCoordinates.archiveRoot i)) ∧
        OuterPath i d e

/-! Every actual boundary left address therefore leaves a live finite state
at every prefix.  This conclusion uses the continuation bridge above, and
does not claim that arbitrary binary-carry paths stay in the frozen outer
graph. -/
theorem boundary_leftRunAt_nonempty
    (hcont : BoundaryOuterContinuation)
    {x : stablePlane} (hx : x ∈ frontier (planeTranslate 0))
    {d : Digits} (hd : Admissible d)
    (hxd : originalCode d = (x : R4)) (n : ℕ) :
    (leftRunAt d n).Nonempty := by
  obtain ⟨i, e, he, hcode, hpath⟩ := hcont hx d hd hxd
  exact path_mem_leftRunAt hpath n

/-! The requested soundness form: an empty frozen subset after a legal left
prefix excludes every original boundary point represented by that prefix. -/
theorem empty_leftRunAt_excludes_boundary
    (hcont : BoundaryOuterContinuation)
    {x : stablePlane} (hx : x ∈ frontier (planeTranslate 0))
    {d : Digits} (hd : Admissible d)
    (hxd : originalCode d = (x : R4))
    {n : ℕ} (hempty : leftRunAt d n = ∅) : False := by
  have hn := boundary_leftRunAt_nonempty hcont hx hd hxd n
  rw [hempty] at hn
  simpa using hn

/-! The frozen certificate's seven-zero computation, retained as a direct
kernel-checkable fact.  This is a computation about the left observer only;
it does not by itself prove that every actual boundary address has seven
initial zeros. -/
def zeroDigits : Digits := fun _ => false

def zeroPrefix : List Bool := List.replicate 7 false

theorem zero_leftRunAt_empty : leftRunAt zeroDigits 7 = ∅ := by
  decide

theorem zero_leftRun_empty : leftRun zeroPrefix = ∅ := by
  decide

end RauzyN4.R148BoundaryObserver
