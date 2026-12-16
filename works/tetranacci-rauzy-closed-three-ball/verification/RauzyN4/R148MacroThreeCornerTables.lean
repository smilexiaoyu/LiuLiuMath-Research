import RauzyN4.R148LiteralMacroVertexOracle

/-! Four literal macro-three vertex tables. The 96 possible grid positions support
constant-size membership tests for the original carry and family catalogues. -/

noncomputable section

namespace RauzyN4.R148MacroThreeCornerTables

open R148LiteralMacroVertexOracle

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

abbrev Grid := Fin 2 × Fin 3 × Fin 4 × Fin 4

def gridVec (g : Grid) : Z4 :=
  ![(g.1.val : ℤ), (g.2.1.val : ℤ), (g.2.2.1.val : ℤ) - 1, (g.2.2.2.val : ℤ) - 1]

def gridList : Fin 4 → List Grid := ![
  [(0,0,1,1), (0,0,1,2), (0,0,1,3), (0,0,2,0), (0,0,2,1), (0,0,2,2),
   (0,0,2,3), (0,0,3,0), (0,0,3,1), (0,0,3,2), (0,1,1,1), (0,1,1,2),
   (0,1,1,3), (0,1,2,0), (0,1,2,1), (0,1,2,2), (0,1,2,3), (0,1,3,0),
   (0,1,3,1), (0,1,3,2), (1,0,1,1), (1,0,1,2), (1,0,1,3), (1,0,2,0),
   (1,0,2,1), (1,0,2,2), (1,0,2,3), (1,0,3,0), (1,0,3,1), (1,0,3,2),
   (1,1,1,1), (1,1,1,2), (1,1,1,3), (1,1,2,0), (1,1,2,1), (1,1,3,0)],
  [(0,1,0,1), (0,1,0,2), (0,1,0,3), (0,1,1,1), (0,1,1,2), (0,1,1,3),
   (0,2,0,1), (0,2,0,2), (0,2,0,3), (0,2,1,1), (0,2,1,2), (0,2,1,3),
   (1,1,0,1), (1,1,0,2), (1,1,0,3), (1,1,1,1), (1,1,1,2), (1,1,1,3),
   (1,2,0,1), (1,2,0,2), (1,2,0,3), (1,2,1,1)],
  [(0,1,1,0), (0,1,1,1), (0,1,2,0), (0,1,2,1), (0,2,1,0), (0,2,1,1),
   (0,2,2,0), (0,2,2,1), (1,1,1,0), (1,1,1,1), (1,1,2,0), (1,1,2,1),
   (1,2,1,0), (1,2,1,1), (1,2,2,0)],
  [(0,1,1,1), (0,1,1,2), (0,1,2,1), (0,1,2,2), (0,2,1,1), (0,2,1,2),
   (0,2,2,1), (0,2,2,2)]
  ]

def tableVertices (i : Fin 4) : Finset Z4 := (gridList i).toFinset.image gridVec

/-- The only proof which expands the three original edge iterations. -/
theorem macro_three_vertices (i : Fin 4) : macroVertices (0,i) 3 = tableVertices i := by
  fin_cases i <;> decide

def gridMask : Fin 4 → ℕ := ![
  93866248211873944076256, 55614978027363507127582720,
  367528501706014920851587072, 7009493581824]

def gridFlag (i : Fin 4) (g : Grid) : Bool :=
  (gridMask i).testBit (((g.1.val * 3 + g.2.1.val) * 4 + g.2.2.1.val) * 4 + g.2.2.2.val)

theorem gridFlag_correct : ∀ (i : Fin 4) (g : Grid), gridFlag i g = true ↔ g ∈ gridList i := by
  decide

def pack? (z : Z4) : Option Grid :=
  if h : 0 ≤ z 0 ∧ z 0 < 2 ∧ 0 ≤ z 1 ∧ z 1 < 3 ∧
      -1 ≤ z 2 ∧ z 2 < 3 ∧ -1 ≤ z 3 ∧ z 3 < 3 then
    some (⟨(z 0).toNat, by omega⟩, ⟨(z 1).toNat, by omega⟩,
      ⟨(z 2 + 1).toNat, by omega⟩, ⟨(z 3 + 1).toNat, by omega⟩)
  else none

theorem pack_gridVec : ∀ g : Grid, pack? (gridVec g) = some g := by decide

theorem gridVec_of_pack {z : Z4} {g : Grid} (hg : pack? z = some g) : gridVec g = z := by
  unfold pack? at hg
  split at hg
  next h =>
    have eq := Option.some.inj hg
    subst g
    rcases h with ⟨a,b,c,d,e,f,g,j⟩
    funext k
    fin_cases k <;> simp [gridVec, Matrix.cons_val_two, Matrix.cons_val_three] <;> omega
  next => simp at hg

def fastMem (i : Fin 4) (z : Z4) : Bool :=
  match pack? z with
  | none => false
  | some g => gridFlag i g

theorem fastMem_iff (i : Fin 4) (z : Z4) : fastMem i z = true ↔ z ∈ tableVertices i := by
  cases hg : pack? z with
  | none =>
    constructor
    · simp [fastMem, hg]
    · intro hz
      obtain ⟨g, _, he⟩ := Finset.mem_image.mp hz
      have hw : pack? (gridVec g) = none := by rw [he, hg]
      rw [pack_gridVec] at hw
      contradiction
  | some g =>
    have gz := gridVec_of_pack hg
    simp only [fastMem, hg]
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨g, List.mem_toFinset.mpr ((gridFlag_correct i g).mp h), gz⟩
    · intro h
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp h
      have hw : pack? (gridVec v) = some g := by rw [he, hg]
      rw [pack_gridVec] at hw
      have eq := Option.some.inj hw
      subst v
      exact (gridFlag_correct i g).mpr (List.mem_toFinset.mp hv)

/-- Expanded third iterate of the original integral N. -/
def shift3 (q : Z4) : Z4 := ![q 3, q 0-q 1-q 2-q 3, 2*q 1-q 0, 2*q 2-q 1]

abbrev Family := List (Fin 4 × Z4)

def familyTest : Family → Bool
  | [] => false
  | (i,q)::tail => (gridList i).any fun g =>
      tail.all fun p => fastMem p.1 (shift3 q + gridVec g - shift3 p.2)

/-- A literal common lattice corner, including the shifts of all roots. -/
def RawFamily (F : Family) : Prop :=
  F ≠ [] ∧ ∃ w : Z4, ∀ p ∈ F, w - shift3 p.2 ∈ tableVertices p.1

theorem familyTest_iff_raw (F : Family) : familyTest F = true ↔ RawFamily F := by
  cases F with
  | nil => simp [familyTest, RawFamily]
  | cons a tail =>
    obtain ⟨i,q⟩ := a
    simp only [familyTest, List.any_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨g, hg, htail⟩
      refine ⟨by simp, shift3 q + gridVec g, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with e | hp
      · subst p
        change shift3 q + gridVec g - shift3 q ∈ tableVertices i
        have he : shift3 q + gridVec g - shift3 q = gridVec g := by abel
        rw [he]
        exact Finset.mem_image.mpr ⟨g, List.mem_toFinset.mpr hg, rfl⟩
      · exact (fastMem_iff _ _).mp (htail p hp)
    · rintro ⟨_, w, hw⟩
      have hfirst := hw (i,q) (by simp)
      obtain ⟨g, hg, he⟩ := Finset.mem_image.mp hfirst
      refine ⟨g, List.mem_toFinset.mp hg, ?_⟩
      intro p hp
      apply (fastMem_iff _ _).mpr
      change gridVec g = w - shift3 q at he
      have hsum : shift3 q + gridVec g = w := by rw [he]; abel
      rw [hsum]
      exact hw p (List.mem_cons_of_mem _ hp)

end RauzyN4.R148MacroThreeCornerTables
