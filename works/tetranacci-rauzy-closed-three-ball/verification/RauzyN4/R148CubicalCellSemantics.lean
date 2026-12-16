import RauzyN4.R148EqualDepthMacroTranslation
import RauzyN4.R148MacroThreeCornerTables

/-! Physical points of the macro-three bodies are decided on the unique
relatively open integer cubical cell containing the point. Its code is twice
its centre. This treats vertices, edges, squares, and facets uniformly. -/

noncomputable section

namespace RauzyN4.R148CubicalCellSemantics

open Set R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148EqualDepthMacroTranslation R148MacroThreeCornerTables

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev FacetAddress := R148LiteralMacroVertexOracle.Address

def axisAtom (x : ℝ) : ℤ := 2*⌊x⌋ + if x = (⌊x⌋ : ℝ) then 0 else 1

def atom (x : R4) : Z4 := fun k => axisAtom (x k)

theorem axisAtom_bounds (a b : ℤ) (x : ℝ) :
    (2*a ≤ axisAtom x ∧ axisAtom x ≤ 2*b) ↔ ((a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) := by
  by_cases hx : x = (⌊x⌋ : ℝ)
  · simp only [axisAtom,if_pos hx,add_zero]
    constructor
    · rintro ⟨hl,hu⟩
      have l : a ≤ ⌊x⌋ := by omega
      have u : ⌊x⌋ ≤ b := by omega
      rw [hx]
      exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩
    · rintro ⟨hl,hu⟩
      rw [hx] at hl hu
      have l : a ≤ ⌊x⌋ := by exact_mod_cast hl
      have u : ⌊x⌋ ≤ b := by exact_mod_cast hu
      omega
  · simp only [axisAtom,if_neg hx]
    have above : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (Ne.symm hx)
    have below : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    constructor
    · rintro ⟨hl,hu⟩
      have l : a ≤ ⌊x⌋ := by omega
      have u : ⌊x⌋ + 1 ≤ b := by omega
      have l' : (a : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast l
      have u' : (⌊x⌋ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast u
      exact ⟨l'.trans above.le,below.le.trans u'⟩
    · rintro ⟨hl,hu⟩
      have l : a ≤ ⌊x⌋ := Int.le_floor.mpr hl
      have u' : (⌊x⌋ : ℝ) < (b : ℝ) := above.trans_le hu
      have u : ⌊x⌋ < b := by exact_mod_cast u'
      omega

def cubeTop (s : FacetAddress) (k : Fin 4) : ℤ := s.1 k + if k = s.2 then 0 else 1

def InCube (s : FacetAddress) (d : Z4) : Prop :=
  ∀ k : Fin 4, 2*(s.1 k) ≤ d k ∧ d k ≤ 2*cubeTop s k

instance (s : FacetAddress) (d : Z4) : Decidable (InCube s d) := by unfold InCube; infer_instance

theorem facet_iff_atom (s : FacetAddress) (x : R4) : x ∈ facet s.1 s.2 ↔ InCube s (atom x) := by
  constructor
  · intro hx k
    apply (axisAtom_bounds _ _ _).mpr
    refine ⟨(hx.1 k).1,?_⟩
    by_cases h : k = s.2
    · subst k
      simp [cubeTop,hx.2]
    · simpa [cubeTop,h] using (hx.1 k).2
  · intro h
    have bounds (k : Fin 4) := (axisAtom_bounds _ _ _).mp (h k)
    constructor
    · intro k
      refine ⟨(bounds k).1,?_⟩
      have hu := (bounds k).2
      by_cases he : k = s.2
      · simp [cubeTop,he] at hu
        subst k
        linarith
      · simpa [cubeTop,he] using hu
    · have hu := (bounds s.2).2
      simp [cubeTop] at hu
      exact le_antisymm hu (bounds s.2).1

def subcell (d u : Z4) : Prop := ∀ k : Fin 4,
  2*(u k / 2) ≤ d k ∧ d k ≤ 2*((u k+1)/2)

instance (d u : Z4) : Decidable (subcell d u) := by unfold subcell; infer_instance

def closedCell (u : Z4) : Set R4 := {x | ∀ k : Fin 4,
  ((u k / 2 : ℤ) : ℝ) ≤ x k ∧ x k ≤ (((u k+1)/2 : ℤ) : ℝ)}

theorem mem_closedCell (x : R4) (u : Z4) : x ∈ closedCell u ↔ subcell (atom x) u := by
  exact ⟨fun h k => (axisAtom_bounds _ _ _).mpr (h k),
    fun h k => (axisAtom_bounds _ _ _).mp (h k)⟩

def cubeList : Fin 4 → List FacetAddress := ![
  [(![0,0,0,0],0), (![0,0,0,0],1), (![0,0,0,0],2), (![0,0,0,0],3), (![0,0,0,1],0), (![0,0,0,1],1), (![0,0,0,1],2), (![0,0,1,-1],0), (![0,0,1,-1],1), (![0,0,1,-1],2), (![0,0,1,-1],3), (![0,0,1,0],0), (![0,0,1,0],1)],
  [(![0,1,-1,0],0), (![0,1,-1,0],1), (![0,1,-1,0],2), (![0,1,-1,0],3), (![0,1,-1,1],0), (![0,1,-1,1],1), (![0,1,-1,1],2)],
  [(![0,1,0,-1],0), (![0,1,0,-1],1), (![0,1,0,-1],2), (![0,1,0,-1],3)],
  [(![0,1,0,0],0)]
  ]

theorem three_cube_list (i : Fin 4) : tiles (0,i) 3 = (cubeList i).toFinset := by
  fin_cases i <;> decide

def protoContains (i : Fin 4) (d : Z4) : Bool := (cubeList i).any fun s => decide (InCube s d)

def doubleVec (t : Z4) : Z4 := t+t

theorem inCube_translate (t : Z4) (s : FacetAddress) (d : Z4) :
    InCube (translateRoot t s) d ↔ InCube s (d-doubleVec t) := by
  constructor <;> intro h k <;> have hk := h k
  · by_cases he : k = s.2 <;>
      simp [translateRoot,cubeTop,doubleVec,he] at hk ⊢ <;> omega
  · by_cases he : k = s.2 <;>
      simp [translateRoot,cubeTop,doubleVec,he] at hk ⊢ <;> omega

theorem iter3 (q : Z4) : linearIter q 3 = shift3 q := by
  funext k
  fin_cases k <;> simp [linearIter,linearStep,shift3,carryNext,
    Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem three_tiles_translate (q : Z4) (i : Fin 4) :
    tiles (q,i) 3 = (cubeList i).toFinset.image (translateRoot (shift3 q)) := by
  have h := tiles_translate q ((0 : Z4),i) 3
  simpa only [translateRoot,add_zero,iter3,three_cube_list] using h

theorem macroCarrier_iff_atom (q : Z4) (i : Fin 4) (x : R4) :
    x ∈ macroCarrier (q,i) 3 ↔ protoContains i (atom x-doubleVec (shift3 q)) = true := by
  constructor
  · rintro ⟨s,hs,hx⟩
    rw [three_tiles_translate] at hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    apply List.any_eq_true.mpr
    refine ⟨a,List.mem_toFinset.mp ha,?_⟩
    exact decide_eq_true ((inCube_translate _ _ _).mp ((facet_iff_atom _ _).mp hx))
  · intro hh
    obtain ⟨a,ha,hh⟩ := List.any_eq_true.mp hh
    refine ⟨translateRoot (shift3 q) a,?_,(facet_iff_atom _ _).mpr
      ((inCube_translate _ _ _).mpr (of_decide_eq_true hh))⟩
    rw [three_tiles_translate]
    exact Finset.mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩

end RauzyN4.R148CubicalCellSemantics
