/-
Authors: Chunqing Liu, Chuyu Liu.
Connect the displayed cellular matrices to the actual S3 prefix rule.
All group elements below are genuine permutations of Fin 3.
-/
import S3Rule
import FiniteData

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Pisot79.DataBridge

open Pisot79.Rule
open Pisot79.Rule.Letter
open scoped BigOperators

local instance rationalMatrixDecidable {m n : ℕ}
    (f g : Matrix (Fin m) (Fin n) ℚ) : Decidable (f = g) := by
  letI (i : Fin m) (j : Fin n) : Decidable (f i j = g i j) :=
    instDecidableEqRat _ _
  exact decidable_of_iff (∀ i j, f i j = g i j)
    ⟨Matrix.ext, fun h i j => congrArg (fun k : Matrix (Fin m) (Fin n) ℚ => k i j) h⟩

/-- Lexicographic order 123,132,213,231,312,321. -/
def permOfIndex : Fin 6 → G := ![1, b, a, a*b, b*a, a*b*a]

theorem permOfIndex_injective : Function.Injective permOfIndex := by
  decide +kernel

theorem permOfIndex_surjective : Function.Surjective permOfIndex := by
  decide +kernel

def letterOfIndex : Fin 2 → Letter := ![A, B]

def stateIndex (k : Fin 24) : Fin 6 :=
  ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩

def middleIndex (k : Fin 24) : Fin 2 :=
  ⟨(k.val / 6) % 2, Nat.mod_lt _ (by decide)⟩

def firstIndex (k : Fin 24) : Fin 2 :=
  ⟨(k.val / 12) % 2, Nat.mod_lt _ (by decide)⟩

def state (k : Fin 24) : G := permOfIndex (stateIndex k)
def edgeLetter (k : Fin 24) : Letter := letterOfIndex (middleIndex k)

def edgeTarget (k : Fin 24) : G :=
  if k.val < 12 then (colour (edgeLetter k))⁻¹ * state k
  else state k * colour (edgeLetter k)

def actualD1 (v : Fin 6) (e : Fin 24) : ℚ :=
  (if permOfIndex v = edgeTarget e then 1 else 0) -
  (if permOfIndex v = state e then 1 else 0)

def horizontalEdgeCoefficient (i : Letter) (g : G) (e : Fin 24) : ℚ :=
  if e.val < 12 ∧ edgeLetter e = i ∧ state e = g then 1 else 0

def verticalEdgeCoefficient (i : Letter) (g : G) (e : Fin 24) : ℚ :=
  if ¬ e.val < 12 ∧ edgeLetter e = i ∧ state e = g then 1 else 0

/-- Boundary of the oriented square (i,j,r), computed from actual group actions. -/
def actualD2 (e f : Fin 24) : ℚ :=
  let i := letterOfIndex (firstIndex f)
  let j := letterOfIndex (middleIndex f)
  let r := state f
  horizontalEdgeCoefficient i r e +
  verticalEdgeCoefficient j ((colour i)⁻¹ * r) e -
  horizontalEdgeCoefficient i (r * colour j) e -
  verticalEdgeCoefficient j r e

theorem displayedD1_is_actual : Pisot79.Finite.D1 = actualD1 := by
  exact @of_decide_eq_true _ (rationalMatrixDecidable _ _) (by decide +kernel)

theorem displayedD2_is_actual : Pisot79.Finite.D2 = actualD2 := by
  exact @of_decide_eq_true _ (rationalMatrixDecidable _ _) (by decide +kernel)

/-- Number of occurrences of child i with prefix group value g in the actual word. -/
def prefixCount (parent child : Fin 2) (g : Fin 6) : ℕ :=
  (liftedWord (letterOfIndex parent) 1).count
    (letterOfIndex child, permOfIndex g)

def prefixCountTable (parent child : Fin 2) (g : Fin 6) : ℕ :=
  let table : Fin 2 → Fin 2 → Fin 6 → ℕ :=
    ![ ![ ![3,2,2,2,2,2], ![2,2,1,1,1,1] ],
       ![ ![1,2,1,1,2,1], ![2,1,0,0,1,1] ] ]
  table parent child g

theorem prefixCount_table_is_actual : prefixCount = prefixCountTable := by
  decide +kernel

def coverState (k : Fin 12) : G :=
  permOfIndex ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩

def coverLetterIndex (k : Fin 12) : Fin 2 :=
  ⟨(k.val / 6) % 2, Nat.mod_lt _ (by decide)⟩

def actualM12 (row col : Fin 12) : ℚ :=
  ((∑ g : Fin 6,
    if coverState row = coverState col * permOfIndex g then
      prefixCount (coverLetterIndex col) (coverLetterIndex row) g
    else 0 : ℕ) : ℚ)

theorem displayedM12_is_actual : Pisot79.Finite.M12 = actualM12 := by
  unfold actualM12
  rw [prefixCount_table_is_actual]
  exact @of_decide_eq_true _ (rationalMatrixDecidable _ _) (by decide +kernel)

/-- Edge images counted by actual prefix-group multiplicities. -/
def actualF1 (row col : Fin 24) : ℚ :=
  if (row.val < 12) ↔ (col.val < 12) then
    ((∑ g : Fin 6,
      if state row =
        (if col.val < 12 then (permOfIndex g)⁻¹ * state col
         else state col * permOfIndex g)
      then prefixCount (middleIndex col) (middleIndex row) g
      else 0 : ℕ) : ℚ)
  else 0

/-- Cartesian subrectangles counted using the actual relative-prefix formula. -/
def actualF2 (row col : Fin 24) : ℚ :=
  ((∑ p : Fin 6, ∑ q : Fin 6,
    if state row = (permOfIndex p)⁻¹ * state col * permOfIndex q then
      prefixCount (firstIndex col) (firstIndex row) p *
      prefixCount (middleIndex col) (middleIndex row) q
    else 0 : ℕ) : ℚ)

theorem displayedF1_is_actual : Pisot79.Finite.F1 = actualF1 := by
  unfold actualF1
  rw [prefixCount_table_is_actual]
  exact @of_decide_eq_true _ (rationalMatrixDecidable _ _) (by decide +kernel)

theorem displayedF2_is_actual : Pisot79.Finite.F2 = actualF2 := by
  unfold actualF2
  rw [prefixCount_table_is_actual]
  exact @of_decide_eq_true _ (rationalMatrixDecidable _ _) (by decide +kernel)

#print axioms displayedD1_is_actual
#print axioms displayedD2_is_actual
#print axioms prefixCount_table_is_actual
#print axioms displayedM12_is_actual
#print axioms displayedF1_is_actual
#print axioms displayedF2_is_actual

end Pisot79.DataBridge
