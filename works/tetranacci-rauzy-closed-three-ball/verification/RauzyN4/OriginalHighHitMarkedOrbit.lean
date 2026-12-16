import RauzyN4.OriginalHighHitDeterministicSuccessor

/-! Coherent original-point high-hit normalization follows the checked
finite successor. The normalized marked carrier is four-periodic after
at most four steps. This is NOT a computation of its local H2. -/
noncomputable section
open Set CategoryTheory
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.ExactStrata
set_option autoImplicit false
set_option Elab.async false
attribute [local irreducible] nextIndex successorMask
set_option maxHeartbeats 12000000

variable {r : Fin 12} {n : ℕ} {x : rootContact r}

theorem deterministicAdvance_high (P : Position r n x)
    (h : 3 ≤ multiplicity r n x) : 3 ≤ multiplicity r (n+1) x := by
  have he := same_shift_card (deterministicAdvance P h).binding
  change (hits r (n+1) x).toFinset.card =
    (Table.row (nextIndex P.index)).members.toFinset.card at he
  change 3 ≤ (hits r (n+1) x).toFinset.card
  rw [he]
  exact (nextHigh (P.highHitIndex h)).property

structure HighPosition (r : Fin 12) (n : ℕ) (x : rootContact r) where
  position : Position r n x
  high : 3 ≤ multiplicity r n x

def advanceHigh (P : HighPosition r n x) : HighPosition r (n+1) x :=
  ⟨deterministicAdvance P.position P.high,deterministicAdvance_high P.position P.high⟩

def markedOrbit (P : HighPosition r n x) : (k : ℕ) → HighPosition r (n+k) x
  | 0 => P
  | k+1 => advanceHigh (markedOrbit P k)

theorem markedOrbit_index (P : HighPosition r n x) (k : ℕ) :
    (markedOrbit P k).position.index = (nextIndex^[k]) P.position.index := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change nextIndex (markedOrbit P k).position.index = _
    rw [Function.iterate_succ_apply',ih]

/-- This is a point-retaining periodic statement, not an unguarded SCC claim. -/
theorem markedOrbit_row_period (P : HighPosition r n x) (k : ℕ) :
    (markedOrbit P (k+8)).position.index = (markedOrbit P (k+4)).position.index := by
  rw [markedOrbit_index,markedOrbit_index]
  have hp := table_four_step_period P.position.index
    (P.position.highHitIndex P.high).property
  simpa only [Function.iterate_add_apply] using congrArg (nextIndex^[k]) hp

theorem highPosition_marker_value (Q : HighPosition r n x) :
    Q.position.normalizedPoint.val = contactPoint (Table.row Q.position.index).common := by
  have h := Q.position.normalizedPoint_eq_highHitPoint Q.high
  exact congrArg Subtype.val h

theorem markedOrbit_point_period (P : HighPosition r n x) (k : ℕ) :
    (markedOrbit P (k+8)).position.normalizedPoint.val =
      (markedOrbit P (k+4)).position.normalizedPoint.val :=
  (highPosition_marker_value (markedOrbit P (k+8))).trans
    ((congrArg (fun i : Fin 1220 => contactPoint (Table.row i).common)
      (markedOrbit_row_period P k)).trans
      (highPosition_marker_value (markedOrbit P (k+4))).symm)

/-- Every original high-hit point is locally modeled by a recurrent marked
row, with local-homology isomorphisms in every degree. No H2 values asserted. -/
theorem original_high_hit_recurrent_model (r : Fin 12) (x : rootContact r) (n : ℕ)
    (h : 3 ≤ (rootHitSet r n x).card) :
    ∃ i : HighHitIndex, (nextIndex^[4]) i.val = i.val ∧
      ∀ d : ℕ, Nonempty (OriginalIntegralHomology.rootLocalHomology r x d ≅
        integralLocalHomology d (highHitPoint i)) := by
  have hm : 3 ≤ multiplicity r n x := by rwa [multiplicity_eq_full_hit_card]
  let P : HighPosition r n x := ⟨trace r x n,hm⟩
  let Q := markedOrbit P 4
  let i := Q.position.highHitIndex Q.high
  refine ⟨i,?_,fun d => ⟨Q.position.highHitLocalHomologyIso Q.high d⟩⟩
  change (nextIndex^[4]) Q.position.index = Q.position.index
  have hp := markedOrbit_row_period P 0
  simp only [Nat.zero_add,markedOrbit_index] at hp
  change (nextIndex^[4]) ((nextIndex^[4]) P.position.index) =
    (nextIndex^[4]) P.position.index
  rw [← Function.iterate_add_apply]
  exact hp

end RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
