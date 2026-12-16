import RauzyN4.R148EqualityTailData
import RauzyN4.OriginalBinaryRuns
import RauzyN4.OriginalEqualityContinuation

/-! Every one of the 128 actual finite equality states now has a genuine
infinite pair of legal original addresses with the required displacement.
Finite exact carry/phase traces can be prepended to these addresses.  Neither
an empty-boundary conclusion nor an interior portal is assumed or asserted. -/
noncomputable section
open Set
namespace RauzyN4.R148EqualityTailRealization
open R148EqualityTailData R148CarryCoordinates BinaryRuns
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem tail_left_phasePath (i : Fin 128) :
    PhasePath (leftPhaseAt i) (tailDigitL i) := by
  refine ⟨fun n => leftPhaseAt (tailState i n), rfl, ?_⟩
  intro n
  exact (phase_transition_checked (tailState i n)).1

theorem tail_right_phasePath (i : Fin 128) :
    PhasePath (rightPhaseAt i) (tailDigitR i) := by
  refine ⟨fun n => rightPhaseAt (tailState i n), rfl, ?_⟩
  intro n
  exact (phase_transition_checked (tailState i n)).2

theorem tail_left_admissible (i : Fin 128) : Admissible (tailDigitL i) :=
  phasePath_admissible (tail_left_phasePath i)

theorem tail_right_admissible (i : Fin 128) : Admissible (tailDigitR i) :=
  phasePath_admissible (tail_right_phasePath i)

theorem tail_code_difference (i : Fin 128) :
    originalCode (tailDigitR i)-originalCode (tailDigitL i)=
      proj (toNative (carryAt i)) := by
  exact OriginalEqualityContinuation.infinite_carry_code_difference_of_finite_state
    (fun j : Fin 128 => toNative (carryAt j)) (tailState i)
    (tailDigitL i) (tailDigitR i)
    (fun n => toNative (carryAt (tailState i n)))
    (fun _ => rfl) (fun n => (tailNative_step i n).symm)

theorem every_equality_state_realized (i : Fin 128) :
    ∃ d e : Digits, Admissible d ∧ Admissible e ∧
      PhasePath (leftPhaseAt i) d ∧ PhasePath (rightPhaseAt i) e ∧
      originalCode e-originalCode d=proj (toNative (carryAt i)) :=
  ⟨tailDigitL i,tailDigitR i,tail_left_admissible i,tail_right_admissible i,
    tail_left_phasePath i,tail_right_phasePath i,tail_code_difference i⟩

theorem every_equality_state_actual_tile_pair (i : Fin 128) :
    ∃ x ∈ originalTile, ∃ y ∈ originalTile,
      y-x=proj (toNative (carryAt i)) := by
  refine ⟨originalCode (tailDigitL i),?_,originalCode (tailDigitR i),?_,
    tail_code_difference i⟩
  · exact ⟨tailDigitL i,tail_left_admissible i,rfl⟩
  · exact ⟨tailDigitR i,tail_right_admissible i,rfl⟩

def Edge (i j : Fin 128) (a : Bool × Bool) : Prop :=
  step (carryAt i) a.1 a.2=carryAt j ∧
    Step (leftPhaseAt i) (leftPhaseAt j) a.1 ∧
    Step (rightPhaseAt i) (rightPhaseAt j) a.2

instance (i j : Fin 128) (a : Bool × Bool) : Decidable (Edge i j a) := by
  unfold Edge Step
  infer_instance

inductive Trace : Fin 128 → PairWord → Fin 128 → Prop
  | nil (i : Fin 128) : Trace i [] i
  | cons {i k j : Fin 128} {a : Bool × Bool} {w : PairWord} :
      Edge i k a → Trace k w j → Trace i (a::w) j

theorem trace_native_carry {i j : Fin 128} {w : PairWord} (ht : Trace i w j) :
    wordCarry (toNative (carryAt i)) w=toNative (carryAt j) := by
  induction ht with
  | nil => rfl
  | cons he ht ih =>
    rw [wordCarry, ← step_toNative, he.1]
    exact ih

private theorem phasePath_cons {r0 r1 : Fin 4} {a : Bool} {d : Digits}
    (hstep : Step r0 r1 a) (hd : PhasePath r1 d) :
    PhasePath r0 (cons a d) := by
  obtain ⟨r,hr0,hr⟩ := hd
  let p : ℕ → Fin 4
    | 0 => r0
    | n+1 => r n
  refine ⟨p,rfl,?_⟩
  intro n
  cases n with
  | zero =>
    change Step r0 (r 0) a
    rwa [hr0]
  | succ n => exact hr n

theorem trace_phase_paths {i j : Fin 128} {w : PairWord} (ht : Trace i w j) :
    PhasePath (leftPhaseAt i) (prefixLeft w (tailDigitL j)) ∧
      PhasePath (rightPhaseAt i) (prefixRight w (tailDigitR j)) := by
  induction ht with
  | nil => exact ⟨tail_left_phasePath _,tail_right_phasePath _⟩
  | cons he ht ih =>
    exact ⟨phasePath_cons he.2.1 ih.1,phasePath_cons he.2.2 ih.2⟩

theorem trace_realizes_full_addresses {i j : Fin 128} {w : PairWord}
    (ht : Trace i w j) :
    Admissible (prefixLeft w (tailDigitL j)) ∧
      Admissible (prefixRight w (tailDigitR j)) ∧
      originalCode (prefixRight w (tailDigitR j))-
        originalCode (prefixLeft w (tailDigitL j))=proj (toNative (carryAt i)) := by
  obtain ⟨hl,hr⟩ := trace_phase_paths ht
  refine ⟨phasePath_admissible hl,phasePath_admissible hr,?_⟩
  apply prefix_difference
  rw [trace_native_carry ht]
  exact tail_code_difference j

theorem zero_initial_trace_realizes_same_point {j : Fin 128} {w : PairWord}
    (ht : Trace zeroStateId w j) :
    Admissible (prefixLeft w (tailDigitL j)) ∧
      Admissible (prefixRight w (tailDigitR j)) ∧
      originalCode (prefixRight w (tailDigitR j))=
        originalCode (prefixLeft w (tailDigitL j)) := by
  obtain ⟨hl,hr,he⟩ := trace_realizes_full_addresses ht
  have hz : toNative (carryAt zeroStateId)=0 := by decide +kernel
  rw [hz] at he
  have hp : proj (0 : Z4)=0 := by simp [proj]
  rw [hp] at he
  exact ⟨hl,hr,sub_eq_zero.mp he⟩

end RauzyN4.R148EqualityTailRealization
