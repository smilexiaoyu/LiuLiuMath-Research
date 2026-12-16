import RauzyN4.OriginalCompleteHitNormalizedStep

/-! Complete original point hits follow the filtered finite table at EVERY
scale. The real point coordinate and exact-mask guard are retained, so this
is not a claim that every abstract graph path is geometrically realizable. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.CompleteHitTower
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata
open Coloured.Common.Cofaces.ExactStrata.Renormalization
set_option autoImplicit false
set_option maxHeartbeats 12000000

/-- Normalize the fine inverse point by exactly the next coarse translation. -/
def nextCoordinate (r : Fin 12) (n : ℕ) (x : rootContact r) (b : Z4) : R4 :=
  inversePoint r (n+1) x-proj (nextShift b)

theorem nextCoordinate_equation (r : Fin 12) (n : ℕ) (x : rootContact r) (b : Z4) :
    H (nextCoordinate r n x b) = inversePoint r n x-proj b := by
  rw [nextCoordinate,shifted_inverse_step,inversePoint_succ]

theorem nextCoordinate_plane (r : Fin 12) (n : ℕ) (x : rootContact r) (b : Z4) :
    nextCoordinate r n x b ∈ stablePlane :=
  sub_proj_plane _ (inversePoint_plane r (n+1) x) _

theorem nextCoordinate_parent_joint (r : Fin 12) (n : ℕ) (x : rootContact r)
    (i : Fin 1220) (b : Z4)
    (he : sameCells (hits r n x) (shiftCells b (Table.row i).members)) :
    H (nextCoordinate r n x b) ∈ joint (Table.row i).members := by
  rw [nextCoordinate_equation]
  apply joint_shift_point b (Table.row i).members
  rw [← joint_same he]
  exact (hits_exact r n x).1

/-- Exact local normalization of the ENTIRE fine family, including every
child of every coarse hit and excluding every non-hit coarse parent. -/
theorem next_hits_normalize (r : Fin 12) (n : ℕ) (x : rootContact r)
    (i : Fin 1220) (b : Z4)
    (he : sameCells (hits r n x) (shiftCells b (Table.row i).members)) :
    sameCells (hits r (n+1) x)
      (shiftCells (nextShift b)
        (hitFamily (Table.row i).expanded (nextCoordinate r n x b))) := by
  have hex : sameCells (children (hits r n x))
      (shiftCells (nextShift b) (Table.row i).expanded) := by
    have hc := same_children he
    rw [children_shift] at hc
    exact hc.trans (same_shift (Table.row i).expansion.symm (nextShift b))
  exact (next_hits_only_current_children r n x).trans
    ((hitFamily_same hex (inversePoint r (n+1) x)).trans
      (hitFamily_shift (nextShift b) (Table.row i).expanded (inversePoint r (n+1) x)))

/-- Every actual point admits an exact table step with full-origin coverage.
The coordinate update is equality in the SAME original stable plane. -/
theorem original_complete_hit_step (r : Fin 12) (n : ℕ) (x : rootContact r)
    (i : Fin 1220) (b : Z4)
    (he : sameCells (hits r n x) (shiftCells b (Table.row i).members)) :
    ∃ g ∈ parentCompleteGoods i,
      nextCoordinate r n x b ∈ exactStratum (Table.row i).expanded
        (select (Table.row i).expanded g.1) ∧
      sameCells (hits r (n+1) x)
        (shiftCells (nextShift b) (select (Table.row i).expanded g.1)) ∧
      sameCells (hits r (n+1) x)
        (shiftCells (nextShift b+g.2.2) (Table.row g.2.1.id).members) := by
  obtain ⟨g,hg,hmask,hex,hrow⟩ := actual_row_point_step i (nextCoordinate r n x b)
    (nextCoordinate_plane r n x b) (nextCoordinate_parent_joint r n x i b he)
  have hm := (next_hits_normalize r n x i b he).trans (same_shift hmask (nextShift b))
  refine ⟨g,hg,hex,hm,?_⟩
  have hs := hm.trans (same_shift hrow (nextShift b))
  rwa [shiftCells_add] at hs

/-- No unproved root-state normalization is needed by the public all-point
existence theorem. This includes all exceptional and multiply coded points. -/
theorem every_original_point_has_guarded_step (r : Fin 12) (n : ℕ) (x : rootContact r) :
    ∃ i : Fin 1220, ∃ b : Z4,
      sameCells (hits r n x) (shiftCells b (Table.row i).members) ∧
      ∃ g ∈ parentCompleteGoods i,
        nextCoordinate r n x b ∈ exactStratum (Table.row i).expanded
          (select (Table.row i).expanded g.1) ∧
        sameCells (hits r (n+1) x)
          (shiftCells (nextShift b) (select (Table.row i).expanded g.1)) ∧
        sameCells (hits r (n+1) x)
          (shiftCells (nextShift b+g.2.2) (Table.row g.2.1.id).members) := by
  obtain ⟨i,b,he⟩ := every_complete_hit_has_finite_row r n x
  exact ⟨i,b,he,original_complete_hit_step r n x i b he⟩


/-- A normalization certificate retains the exact original family. -/
structure Position (r : Fin 12) (n : ℕ) (x : rootContact r) where
  index : Fin 1220
  shift : Z4
  binding : sameCells (hits r n x) (shiftCells shift (Table.row index).members)

def initialPosition (r : Fin 12) (x : rootContact r) : Position r 0 x := by
  let e := every_complete_hit_has_finite_row r 0 x
  let i := Classical.choose e
  let b := Classical.choose (Classical.choose_spec e)
  exact ⟨i,b,Classical.choose_spec (Classical.choose_spec e)⟩

def stepEntry {r : Fin 12} {n : ℕ} {x : rootContact r} (P : Position r n x) : Good :=
  Classical.choose (original_complete_hit_step r n x P.index P.shift P.binding)

theorem stepEntry_spec {r : Fin 12} {n : ℕ} {x : rootContact r} (P : Position r n x) :
    stepEntry P ∈ parentCompleteGoods P.index ∧
      nextCoordinate r n x P.shift ∈ exactStratum (Table.row P.index).expanded
        (select (Table.row P.index).expanded (stepEntry P).1) ∧
      sameCells (hits r (n+1) x)
        (shiftCells (nextShift P.shift)
          (select (Table.row P.index).expanded (stepEntry P).1)) ∧
      sameCells (hits r (n+1) x)
        (shiftCells (nextShift P.shift+(stepEntry P).2.2)
          (Table.row (stepEntry P).2.1.id).members) :=
  Classical.choose_spec (original_complete_hit_step r n x P.index P.shift P.binding)

def advance {r : Fin 12} {n : ℕ} {x : rootContact r} (P : Position r n x) :
    Position r (n+1) x :=
  ⟨(stepEntry P).2.1.id,nextShift P.shift+(stepEntry P).2.2,(stepEntry_spec P).2.2.2⟩

def trace (r : Fin 12) (x : rootContact r) : (n : ℕ) → Position r n x
  | 0 => initialPosition r x
  | n+1 => advance (trace r x n)

/-- One COHERENT table trace for each original point, not separately chosen
incompatible normalizations at consecutive levels. Exact point guards remain. -/
theorem trace_step (r : Fin 12) (x : rootContact r) (n : ℕ) :
    stepEntry (trace r x n) ∈ parentCompleteGoods (trace r x n).index ∧
    (trace r x (n+1)).index = (stepEntry (trace r x n)).2.1.id ∧
    (trace r x (n+1)).shift =
      nextShift (trace r x n).shift+(stepEntry (trace r x n)).2.2 :=
  ⟨(stepEntry_spec (trace r x n)).1,rfl,rfl⟩

theorem trace_exact_guard (r : Fin 12) (x : rootContact r) (n : ℕ) :
    nextCoordinate r n x (trace r x n).shift ∈
      exactStratum (Table.row (trace r x n).index).expanded
        (select (Table.row (trace r x n).index).expanded (stepEntry (trace r x n)).1) :=
  (stepEntry_spec (trace r x n)).2.1

end RauzyN4.PunctureGeometry.CompleteHitTower
