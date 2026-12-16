import RauzyN4.R148CarryCoordinates

/-!
Deterministic equality tails reconstructed from the frozen R148
checker.  State ids are the checker `state_key` lexicographic order
on its 128 zero-reachable live equality states.  For every state the
stored edge is the first legal `zeroOut` edge under the checker order
(left digit, right digit, target state label).  The table is finite
input; it does not by itself assert admissibility of the iterated
infinite digit pair or the physical R4 portal semantics.

Frozen checker SHA256: 01844df142889a19f4ca108fb591d1e315d03fc8c0178be87cb35bd76648993c
Frozen boundary source SHA256: 4c8ecada0dbe1fb47dd640a5bf9f89bf81f28084dd05e5b0a233ca5ad2264811
Frozen zero source SHA256: 6b2e9755fecd5150ef25417b1d57dfad7a9a02ac8c09cfdf0c878cbef9dad94a
State digest: 0e296787ec44e66ac31c5ff81e0713547ebf2dd24a5cf164c02e0a961a395e93
Selected successor digest: adee2065f07df7750291fafbbe80771b0e44eea65d71ca54af6679be468d6f00
-/
noncomputable section
open Set
namespace RauzyN4.R148EqualityTailData
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure ArchiveEqualityState where
  carry : Z4
  leftPhase : Fin 4
  rightPhase : Fin 4
deriving DecidableEq

def stateTable : Fin 128 → ArchiveEqualityState :=
![
  ⟨![-1,-1,-1,0],0,0⟩,
  ⟨![-1,-1,-1,0],0,1⟩,
  ⟨![-1,-1,-1,0],0,2⟩,
  ⟨![-1,-1,-1,0],0,3⟩,
  ⟨![-1,-1,0,-1],0,1⟩,
  ⟨![-1,-1,0,-1],0,2⟩,
  ⟨![-1,-1,0,-1],0,3⟩,
  ⟨![-1,-1,0,0],0,0⟩,
  ⟨![-1,-1,0,0],0,1⟩,
  ⟨![-1,-1,0,0],1,1⟩,
  ⟨![-1,-1,0,0],1,2⟩,
  ⟨![-1,-1,0,0],1,3⟩,
  ⟨![-1,-2,-1,0],0,1⟩,
  ⟨![-1,-2,-1,0],0,2⟩,
  ⟨![-1,-2,-1,0],0,3⟩,
  ⟨![-1,0,-1,-1],0,2⟩,
  ⟨![-1,0,-1,-1],0,3⟩,
  ⟨![-1,0,-1,0],0,0⟩,
  ⟨![-1,0,-1,0],0,1⟩,
  ⟨![-1,0,-1,0],0,2⟩,
  ⟨![-1,0,-1,0],1,2⟩,
  ⟨![-1,0,-1,0],1,3⟩,
  ⟨![-1,0,0,-1],0,1⟩,
  ⟨![-1,0,0,-1],0,2⟩,
  ⟨![-1,0,0,-1],0,3⟩,
  ⟨![-1,0,0,0],0,0⟩,
  ⟨![-1,0,0,0],0,1⟩,
  ⟨![-1,0,0,0],1,1⟩,
  ⟨![-1,0,0,0],1,2⟩,
  ⟨![-1,0,0,0],2,2⟩,
  ⟨![-1,0,0,0],2,3⟩,
  ⟨![-1,0,1,0],0,0⟩,
  ⟨![-1,0,1,0],1,0⟩,
  ⟨![-1,0,1,0],1,1⟩,
  ⟨![-1,0,1,0],2,1⟩,
  ⟨![0,-1,-1,-1],0,3⟩,
  ⟨![0,-1,-1,0],0,0⟩,
  ⟨![0,-1,-1,0],0,1⟩,
  ⟨![0,-1,-1,0],0,2⟩,
  ⟨![0,-1,-1,0],1,3⟩,
  ⟨![0,-1,0,-1],0,1⟩,
  ⟨![0,-1,0,-1],0,2⟩,
  ⟨![0,-1,0,-1],0,3⟩,
  ⟨![0,-1,0,0],0,0⟩,
  ⟨![0,-1,0,0],0,1⟩,
  ⟨![0,-1,0,0],1,1⟩,
  ⟨![0,-1,0,0],1,2⟩,
  ⟨![0,-1,0,0],2,3⟩,
  ⟨![0,-1,0,1],0,0⟩,
  ⟨![0,-1,0,1],1,0⟩,
  ⟨![0,-1,0,1],2,0⟩,
  ⟨![0,-1,0,1],2,1⟩,
  ⟨![0,-1,0,1],3,1⟩,
  ⟨![0,0,-1,-1],0,2⟩,
  ⟨![0,0,-1,-1],0,3⟩,
  ⟨![0,0,-1,0],0,0⟩,
  ⟨![0,0,-1,0],0,1⟩,
  ⟨![0,0,-1,0],1,2⟩,
  ⟨![0,0,-1,0],1,3⟩,
  ⟨![0,0,0,-1],0,1⟩,
  ⟨![0,0,0,-1],0,2⟩,
  ⟨![0,0,0,-1],0,3⟩,
  ⟨![0,0,0,0],0,0⟩,
  ⟨![0,0,0,0],1,1⟩,
  ⟨![0,0,0,0],2,2⟩,
  ⟨![0,0,0,0],3,3⟩,
  ⟨![0,0,0,1],1,0⟩,
  ⟨![0,0,0,1],2,0⟩,
  ⟨![0,0,0,1],3,0⟩,
  ⟨![0,0,1,0],0,0⟩,
  ⟨![0,0,1,0],1,0⟩,
  ⟨![0,0,1,0],2,1⟩,
  ⟨![0,0,1,0],3,1⟩,
  ⟨![0,0,1,1],2,0⟩,
  ⟨![0,0,1,1],3,0⟩,
  ⟨![0,1,0,-1],0,0⟩,
  ⟨![0,1,0,-1],0,1⟩,
  ⟨![0,1,0,-1],0,2⟩,
  ⟨![0,1,0,-1],1,2⟩,
  ⟨![0,1,0,-1],1,3⟩,
  ⟨![0,1,0,0],0,0⟩,
  ⟨![0,1,0,0],1,0⟩,
  ⟨![0,1,0,0],1,1⟩,
  ⟨![0,1,0,0],2,1⟩,
  ⟨![0,1,0,0],3,2⟩,
  ⟨![0,1,0,1],1,0⟩,
  ⟨![0,1,0,1],2,0⟩,
  ⟨![0,1,0,1],3,0⟩,
  ⟨![0,1,1,0],0,0⟩,
  ⟨![0,1,1,0],1,0⟩,
  ⟨![0,1,1,0],2,0⟩,
  ⟨![0,1,1,0],3,1⟩,
  ⟨![0,1,1,1],3,0⟩,
  ⟨![1,0,-1,0],0,0⟩,
  ⟨![1,0,-1,0],0,1⟩,
  ⟨![1,0,-1,0],1,1⟩,
  ⟨![1,0,-1,0],1,2⟩,
  ⟨![1,0,0,0],0,0⟩,
  ⟨![1,0,0,0],1,0⟩,
  ⟨![1,0,0,0],1,1⟩,
  ⟨![1,0,0,0],2,1⟩,
  ⟨![1,0,0,0],2,2⟩,
  ⟨![1,0,0,0],3,2⟩,
  ⟨![1,0,0,1],1,0⟩,
  ⟨![1,0,0,1],2,0⟩,
  ⟨![1,0,0,1],3,0⟩,
  ⟨![1,0,1,0],0,0⟩,
  ⟨![1,0,1,0],1,0⟩,
  ⟨![1,0,1,0],2,0⟩,
  ⟨![1,0,1,0],2,1⟩,
  ⟨![1,0,1,0],3,1⟩,
  ⟨![1,0,1,1],2,0⟩,
  ⟨![1,0,1,1],3,0⟩,
  ⟨![1,1,0,0],0,0⟩,
  ⟨![1,1,0,0],1,0⟩,
  ⟨![1,1,0,0],1,1⟩,
  ⟨![1,1,0,0],2,1⟩,
  ⟨![1,1,0,0],3,1⟩,
  ⟨![1,1,0,1],1,0⟩,
  ⟨![1,1,0,1],2,0⟩,
  ⟨![1,1,0,1],3,0⟩,
  ⟨![1,1,1,0],0,0⟩,
  ⟨![1,1,1,0],1,0⟩,
  ⟨![1,1,1,0],2,0⟩,
  ⟨![1,1,1,0],3,0⟩,
  ⟨![1,2,1,0],1,0⟩,
  ⟨![1,2,1,0],2,0⟩,
  ⟨![1,2,1,0],3,0⟩
]

def carryAt (i : Fin 128) : Z4 := (stateTable i).carry
def leftPhaseAt (i : Fin 128) : Fin 4 := (stateTable i).leftPhase
def rightPhaseAt (i : Fin 128) : Fin 4 := (stateTable i).rightPhase

def digitL : Fin 128 → Bool :=
![
  true,
  true,
  true,
  true,
  false,
  false,
  false,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false
]

def digitR : Fin 128 → Bool :=
![
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  true,
  false,
  false,
  false,
  true,
  true,
  true,
  true,
  true,
  true,
  true
]

def nextState : Fin 128 → Fin 128 :=
![
  70,
  70,
  70,
  70,
  75,
  75,
  75,
  89,
  89,
  90,
  90,
  90,
  32,
  32,
  32,
  98,
  98,
  107,
  107,
  107,
  108,
  108,
  114,
  114,
  114,
  122,
  122,
  123,
  123,
  124,
  124,
  125,
  126,
  126,
  127,
  0,
  7,
  7,
  7,
  7,
  17,
  17,
  17,
  25,
  25,
  25,
  25,
  25,
  31,
  31,
  31,
  31,
  31,
  36,
  36,
  43,
  43,
  43,
  43,
  55,
  55,
  55,
  62,
  62,
  62,
  62,
  69,
  69,
  69,
  80,
  80,
  80,
  80,
  88,
  88,
  93,
  93,
  93,
  93,
  93,
  97,
  97,
  97,
  97,
  97,
  106,
  106,
  106,
  113,
  113,
  113,
  113,
  121,
  12,
  13,
  13,
  14,
  1,
  1,
  2,
  2,
  3,
  3,
  8,
  8,
  8,
  18,
  18,
  18,
  19,
  19,
  26,
  26,
  37,
  37,
  38,
  38,
  38,
  48,
  48,
  48,
  56,
  56,
  56,
  56,
  94,
  94,
  94
]

def next : Fin 128 → Fin 128 := nextState
def zeroStateId : Fin 128 := 62

theorem zeroStateId_checked :
    stateTable zeroStateId = ⟨![0,0,0,0],0,0⟩ := by
  decide +kernel

/-- The phase update as a natural number.  The separate bounded
    conjunct in `phaseTransitionAt` makes this exactly the frozen
    0..3 convention used by the later `BinaryRuns.Step` bridge. -/
def phaseStepValue (p : Fin 4) (b : Bool) : ℕ :=
  if b then p.val + 1 else 0

def phaseStepBounded (r t : Fin 4) (b : Bool) : Prop :=
  t.val = phaseStepValue r b

def edgeLegalAt (i : Fin 128) : Prop :=
  (digitL i = false ∨ (leftPhaseAt i).val < 3) ∧
  (digitR i = false ∨ (rightPhaseAt i).val < 3)

def carryTransitionAt (i : Fin 128) : Prop :=
  R148CarryCoordinates.step (carryAt i) (digitL i) (digitR i) =
    carryAt (nextState i)

def phaseTransitionAt (i : Fin 128) : Prop :=
  phaseStepBounded (leftPhaseAt i) (leftPhaseAt (nextState i)) (digitL i) ∧
  phaseStepBounded (rightPhaseAt i) (rightPhaseAt (nextState i)) (digitR i)

instance edgeLegalAt_decidable (i : Fin 128) : Decidable (edgeLegalAt i) := by
  unfold edgeLegalAt
  infer_instance

instance carryTransitionAt_decidable (i : Fin 128) : Decidable (carryTransitionAt i) := by
  unfold carryTransitionAt
  infer_instance

instance phaseTransitionAt_decidable (i : Fin 128) : Decidable (phaseTransitionAt i) := by
  unfold phaseTransitionAt
  unfold phaseStepBounded
  infer_instance

theorem edge_legal_checked_00 :
edgeLegalAt 0 ∧ edgeLegalAt 1 ∧ edgeLegalAt 2 ∧ edgeLegalAt 3 ∧ edgeLegalAt 4 ∧ edgeLegalAt 5 ∧ edgeLegalAt 6 ∧ edgeLegalAt 7 ∧ edgeLegalAt 8 ∧ edgeLegalAt 9 ∧ edgeLegalAt 10 ∧ edgeLegalAt 11 ∧ edgeLegalAt 12 ∧ edgeLegalAt 13 ∧ edgeLegalAt 14 ∧ edgeLegalAt 15 := by decide +kernel

theorem edge_legal_checked_01 :
edgeLegalAt 16 ∧ edgeLegalAt 17 ∧ edgeLegalAt 18 ∧ edgeLegalAt 19 ∧ edgeLegalAt 20 ∧ edgeLegalAt 21 ∧ edgeLegalAt 22 ∧ edgeLegalAt 23 ∧ edgeLegalAt 24 ∧ edgeLegalAt 25 ∧ edgeLegalAt 26 ∧ edgeLegalAt 27 ∧ edgeLegalAt 28 ∧ edgeLegalAt 29 ∧ edgeLegalAt 30 ∧ edgeLegalAt 31 := by decide +kernel

theorem edge_legal_checked_02 :
edgeLegalAt 32 ∧ edgeLegalAt 33 ∧ edgeLegalAt 34 ∧ edgeLegalAt 35 ∧ edgeLegalAt 36 ∧ edgeLegalAt 37 ∧ edgeLegalAt 38 ∧ edgeLegalAt 39 ∧ edgeLegalAt 40 ∧ edgeLegalAt 41 ∧ edgeLegalAt 42 ∧ edgeLegalAt 43 ∧ edgeLegalAt 44 ∧ edgeLegalAt 45 ∧ edgeLegalAt 46 ∧ edgeLegalAt 47 := by decide +kernel

theorem edge_legal_checked_03 :
edgeLegalAt 48 ∧ edgeLegalAt 49 ∧ edgeLegalAt 50 ∧ edgeLegalAt 51 ∧ edgeLegalAt 52 ∧ edgeLegalAt 53 ∧ edgeLegalAt 54 ∧ edgeLegalAt 55 ∧ edgeLegalAt 56 ∧ edgeLegalAt 57 ∧ edgeLegalAt 58 ∧ edgeLegalAt 59 ∧ edgeLegalAt 60 ∧ edgeLegalAt 61 ∧ edgeLegalAt 62 ∧ edgeLegalAt 63 := by decide +kernel

theorem edge_legal_checked_04 :
edgeLegalAt 64 ∧ edgeLegalAt 65 ∧ edgeLegalAt 66 ∧ edgeLegalAt 67 ∧ edgeLegalAt 68 ∧ edgeLegalAt 69 ∧ edgeLegalAt 70 ∧ edgeLegalAt 71 ∧ edgeLegalAt 72 ∧ edgeLegalAt 73 ∧ edgeLegalAt 74 ∧ edgeLegalAt 75 ∧ edgeLegalAt 76 ∧ edgeLegalAt 77 ∧ edgeLegalAt 78 ∧ edgeLegalAt 79 := by decide +kernel

theorem edge_legal_checked_05 :
edgeLegalAt 80 ∧ edgeLegalAt 81 ∧ edgeLegalAt 82 ∧ edgeLegalAt 83 ∧ edgeLegalAt 84 ∧ edgeLegalAt 85 ∧ edgeLegalAt 86 ∧ edgeLegalAt 87 ∧ edgeLegalAt 88 ∧ edgeLegalAt 89 ∧ edgeLegalAt 90 ∧ edgeLegalAt 91 ∧ edgeLegalAt 92 ∧ edgeLegalAt 93 ∧ edgeLegalAt 94 ∧ edgeLegalAt 95 := by decide +kernel

theorem edge_legal_checked_06 :
edgeLegalAt 96 ∧ edgeLegalAt 97 ∧ edgeLegalAt 98 ∧ edgeLegalAt 99 ∧ edgeLegalAt 100 ∧ edgeLegalAt 101 ∧ edgeLegalAt 102 ∧ edgeLegalAt 103 ∧ edgeLegalAt 104 ∧ edgeLegalAt 105 ∧ edgeLegalAt 106 ∧ edgeLegalAt 107 ∧ edgeLegalAt 108 ∧ edgeLegalAt 109 ∧ edgeLegalAt 110 ∧ edgeLegalAt 111 := by decide +kernel

theorem edge_legal_checked_07 :
edgeLegalAt 112 ∧ edgeLegalAt 113 ∧ edgeLegalAt 114 ∧ edgeLegalAt 115 ∧ edgeLegalAt 116 ∧ edgeLegalAt 117 ∧ edgeLegalAt 118 ∧ edgeLegalAt 119 ∧ edgeLegalAt 120 ∧ edgeLegalAt 121 ∧ edgeLegalAt 122 ∧ edgeLegalAt 123 ∧ edgeLegalAt 124 ∧ edgeLegalAt 125 ∧ edgeLegalAt 126 ∧ edgeLegalAt 127 := by decide +kernel

theorem edge_legal_checked : ∀ i : Fin 128, edgeLegalAt i := by
  intro i
  fin_cases i <;> decide +kernel

theorem carry_transition_checked_00 :
carryTransitionAt 0 ∧ carryTransitionAt 1 ∧ carryTransitionAt 2 ∧ carryTransitionAt 3 ∧ carryTransitionAt 4 ∧ carryTransitionAt 5 ∧ carryTransitionAt 6 ∧ carryTransitionAt 7 ∧ carryTransitionAt 8 ∧ carryTransitionAt 9 ∧ carryTransitionAt 10 ∧ carryTransitionAt 11 ∧ carryTransitionAt 12 ∧ carryTransitionAt 13 ∧ carryTransitionAt 14 ∧ carryTransitionAt 15 := by decide +kernel

theorem carry_transition_checked_01 :
carryTransitionAt 16 ∧ carryTransitionAt 17 ∧ carryTransitionAt 18 ∧ carryTransitionAt 19 ∧ carryTransitionAt 20 ∧ carryTransitionAt 21 ∧ carryTransitionAt 22 ∧ carryTransitionAt 23 ∧ carryTransitionAt 24 ∧ carryTransitionAt 25 ∧ carryTransitionAt 26 ∧ carryTransitionAt 27 ∧ carryTransitionAt 28 ∧ carryTransitionAt 29 ∧ carryTransitionAt 30 ∧ carryTransitionAt 31 := by decide +kernel

theorem carry_transition_checked_02 :
carryTransitionAt 32 ∧ carryTransitionAt 33 ∧ carryTransitionAt 34 ∧ carryTransitionAt 35 ∧ carryTransitionAt 36 ∧ carryTransitionAt 37 ∧ carryTransitionAt 38 ∧ carryTransitionAt 39 ∧ carryTransitionAt 40 ∧ carryTransitionAt 41 ∧ carryTransitionAt 42 ∧ carryTransitionAt 43 ∧ carryTransitionAt 44 ∧ carryTransitionAt 45 ∧ carryTransitionAt 46 ∧ carryTransitionAt 47 := by decide +kernel

theorem carry_transition_checked_03 :
carryTransitionAt 48 ∧ carryTransitionAt 49 ∧ carryTransitionAt 50 ∧ carryTransitionAt 51 ∧ carryTransitionAt 52 ∧ carryTransitionAt 53 ∧ carryTransitionAt 54 ∧ carryTransitionAt 55 ∧ carryTransitionAt 56 ∧ carryTransitionAt 57 ∧ carryTransitionAt 58 ∧ carryTransitionAt 59 ∧ carryTransitionAt 60 ∧ carryTransitionAt 61 ∧ carryTransitionAt 62 ∧ carryTransitionAt 63 := by decide +kernel

theorem carry_transition_checked_04 :
carryTransitionAt 64 ∧ carryTransitionAt 65 ∧ carryTransitionAt 66 ∧ carryTransitionAt 67 ∧ carryTransitionAt 68 ∧ carryTransitionAt 69 ∧ carryTransitionAt 70 ∧ carryTransitionAt 71 ∧ carryTransitionAt 72 ∧ carryTransitionAt 73 ∧ carryTransitionAt 74 ∧ carryTransitionAt 75 ∧ carryTransitionAt 76 ∧ carryTransitionAt 77 ∧ carryTransitionAt 78 ∧ carryTransitionAt 79 := by decide +kernel

theorem carry_transition_checked_05 :
carryTransitionAt 80 ∧ carryTransitionAt 81 ∧ carryTransitionAt 82 ∧ carryTransitionAt 83 ∧ carryTransitionAt 84 ∧ carryTransitionAt 85 ∧ carryTransitionAt 86 ∧ carryTransitionAt 87 ∧ carryTransitionAt 88 ∧ carryTransitionAt 89 ∧ carryTransitionAt 90 ∧ carryTransitionAt 91 ∧ carryTransitionAt 92 ∧ carryTransitionAt 93 ∧ carryTransitionAt 94 ∧ carryTransitionAt 95 := by decide +kernel

theorem carry_transition_checked_06 :
carryTransitionAt 96 ∧ carryTransitionAt 97 ∧ carryTransitionAt 98 ∧ carryTransitionAt 99 ∧ carryTransitionAt 100 ∧ carryTransitionAt 101 ∧ carryTransitionAt 102 ∧ carryTransitionAt 103 ∧ carryTransitionAt 104 ∧ carryTransitionAt 105 ∧ carryTransitionAt 106 ∧ carryTransitionAt 107 ∧ carryTransitionAt 108 ∧ carryTransitionAt 109 ∧ carryTransitionAt 110 ∧ carryTransitionAt 111 := by decide +kernel

theorem carry_transition_checked_07 :
carryTransitionAt 112 ∧ carryTransitionAt 113 ∧ carryTransitionAt 114 ∧ carryTransitionAt 115 ∧ carryTransitionAt 116 ∧ carryTransitionAt 117 ∧ carryTransitionAt 118 ∧ carryTransitionAt 119 ∧ carryTransitionAt 120 ∧ carryTransitionAt 121 ∧ carryTransitionAt 122 ∧ carryTransitionAt 123 ∧ carryTransitionAt 124 ∧ carryTransitionAt 125 ∧ carryTransitionAt 126 ∧ carryTransitionAt 127 := by decide +kernel

theorem carry_transition_checked : ∀ i : Fin 128, carryTransitionAt i := by
  intro i
  fin_cases i <;> decide +kernel

theorem phase_transition_checked_00 :
phaseTransitionAt 0 ∧ phaseTransitionAt 1 ∧ phaseTransitionAt 2 ∧ phaseTransitionAt 3 ∧ phaseTransitionAt 4 ∧ phaseTransitionAt 5 ∧ phaseTransitionAt 6 ∧ phaseTransitionAt 7 ∧ phaseTransitionAt 8 ∧ phaseTransitionAt 9 ∧ phaseTransitionAt 10 ∧ phaseTransitionAt 11 ∧ phaseTransitionAt 12 ∧ phaseTransitionAt 13 ∧ phaseTransitionAt 14 ∧ phaseTransitionAt 15 := by decide +kernel

theorem phase_transition_checked_01 :
phaseTransitionAt 16 ∧ phaseTransitionAt 17 ∧ phaseTransitionAt 18 ∧ phaseTransitionAt 19 ∧ phaseTransitionAt 20 ∧ phaseTransitionAt 21 ∧ phaseTransitionAt 22 ∧ phaseTransitionAt 23 ∧ phaseTransitionAt 24 ∧ phaseTransitionAt 25 ∧ phaseTransitionAt 26 ∧ phaseTransitionAt 27 ∧ phaseTransitionAt 28 ∧ phaseTransitionAt 29 ∧ phaseTransitionAt 30 ∧ phaseTransitionAt 31 := by decide +kernel

theorem phase_transition_checked_02 :
phaseTransitionAt 32 ∧ phaseTransitionAt 33 ∧ phaseTransitionAt 34 ∧ phaseTransitionAt 35 ∧ phaseTransitionAt 36 ∧ phaseTransitionAt 37 ∧ phaseTransitionAt 38 ∧ phaseTransitionAt 39 ∧ phaseTransitionAt 40 ∧ phaseTransitionAt 41 ∧ phaseTransitionAt 42 ∧ phaseTransitionAt 43 ∧ phaseTransitionAt 44 ∧ phaseTransitionAt 45 ∧ phaseTransitionAt 46 ∧ phaseTransitionAt 47 := by decide +kernel

theorem phase_transition_checked_03 :
phaseTransitionAt 48 ∧ phaseTransitionAt 49 ∧ phaseTransitionAt 50 ∧ phaseTransitionAt 51 ∧ phaseTransitionAt 52 ∧ phaseTransitionAt 53 ∧ phaseTransitionAt 54 ∧ phaseTransitionAt 55 ∧ phaseTransitionAt 56 ∧ phaseTransitionAt 57 ∧ phaseTransitionAt 58 ∧ phaseTransitionAt 59 ∧ phaseTransitionAt 60 ∧ phaseTransitionAt 61 ∧ phaseTransitionAt 62 ∧ phaseTransitionAt 63 := by decide +kernel

theorem phase_transition_checked_04 :
phaseTransitionAt 64 ∧ phaseTransitionAt 65 ∧ phaseTransitionAt 66 ∧ phaseTransitionAt 67 ∧ phaseTransitionAt 68 ∧ phaseTransitionAt 69 ∧ phaseTransitionAt 70 ∧ phaseTransitionAt 71 ∧ phaseTransitionAt 72 ∧ phaseTransitionAt 73 ∧ phaseTransitionAt 74 ∧ phaseTransitionAt 75 ∧ phaseTransitionAt 76 ∧ phaseTransitionAt 77 ∧ phaseTransitionAt 78 ∧ phaseTransitionAt 79 := by decide +kernel

theorem phase_transition_checked_05 :
phaseTransitionAt 80 ∧ phaseTransitionAt 81 ∧ phaseTransitionAt 82 ∧ phaseTransitionAt 83 ∧ phaseTransitionAt 84 ∧ phaseTransitionAt 85 ∧ phaseTransitionAt 86 ∧ phaseTransitionAt 87 ∧ phaseTransitionAt 88 ∧ phaseTransitionAt 89 ∧ phaseTransitionAt 90 ∧ phaseTransitionAt 91 ∧ phaseTransitionAt 92 ∧ phaseTransitionAt 93 ∧ phaseTransitionAt 94 ∧ phaseTransitionAt 95 := by decide +kernel

theorem phase_transition_checked_06 :
phaseTransitionAt 96 ∧ phaseTransitionAt 97 ∧ phaseTransitionAt 98 ∧ phaseTransitionAt 99 ∧ phaseTransitionAt 100 ∧ phaseTransitionAt 101 ∧ phaseTransitionAt 102 ∧ phaseTransitionAt 103 ∧ phaseTransitionAt 104 ∧ phaseTransitionAt 105 ∧ phaseTransitionAt 106 ∧ phaseTransitionAt 107 ∧ phaseTransitionAt 108 ∧ phaseTransitionAt 109 ∧ phaseTransitionAt 110 ∧ phaseTransitionAt 111 := by decide +kernel

theorem phase_transition_checked_07 :
phaseTransitionAt 112 ∧ phaseTransitionAt 113 ∧ phaseTransitionAt 114 ∧ phaseTransitionAt 115 ∧ phaseTransitionAt 116 ∧ phaseTransitionAt 117 ∧ phaseTransitionAt 118 ∧ phaseTransitionAt 119 ∧ phaseTransitionAt 120 ∧ phaseTransitionAt 121 ∧ phaseTransitionAt 122 ∧ phaseTransitionAt 123 ∧ phaseTransitionAt 124 ∧ phaseTransitionAt 125 ∧ phaseTransitionAt 126 ∧ phaseTransitionAt 127 := by decide +kernel

theorem phase_transition_checked : ∀ i : Fin 128, phaseTransitionAt i := by
  intro i
  fin_cases i <;> decide +kernel

/-- Iteration of the finite successor table, available to the later
    native bounded-orbit/member-H0 bridge. -/
def tailState (i : Fin 128) : ℕ → Fin 128
  | 0 => i
  | n + 1 => nextState (tailState i n)

def tailDigitL (i : Fin 128) (n : ℕ) : Bool := digitL (tailState i n)
def tailDigitR (i : Fin 128) (n : ℕ) : Bool := digitR (tailState i n)

theorem tailState_succ (i : Fin 128) (n : ℕ) :
    tailState i (n + 1) = nextState (tailState i n) := by
  rfl

/-- The archive-coordinate successor table is already a native
    carryNext path after applying the proved coordinate adapter. -/
theorem tailNative_step (i : Fin 128) (n : ℕ) :
    carryNext (R148CarryCoordinates.toNative (carryAt (tailState i n)))
        (tailDigitL i n) (tailDigitR i n) =
      R148CarryCoordinates.toNative (carryAt (tailState i (n + 1))) := by
  calc
    carryNext (R148CarryCoordinates.toNative (carryAt (tailState i n)))
        (tailDigitL i n) (tailDigitR i n) =
        R148CarryCoordinates.toNative
          (R148CarryCoordinates.step (carryAt (tailState i n))
            (tailDigitL i n) (tailDigitR i n)) := by
              symm
              exact R148CarryCoordinates.step_toNative _ _ _
    _ = R148CarryCoordinates.toNative (carryAt (nextState (tailState i n))) := by
      exact congrArg R148CarryCoordinates.toNative
        (carry_transition_checked (tailState i n))
    _ = R148CarryCoordinates.toNative (carryAt (tailState i (n + 1))) := by
      rw [tailState_succ]

end RauzyN4.R148EqualityTailData
