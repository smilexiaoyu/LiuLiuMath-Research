import RauzyN4.BingActualMacroFaceDisks

/-! Nine explicit closed cubical PL disks cover both macro-three and
macro-four face shapes. The four added models are constructed by affine
stretching, the three-face fan, and the seven-square disk theorem. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCubicalExtendedFaceModels

open BingActualCubicalCells BingCubicalCornerFans BingCubicalFaceModels
open BingSignedCubicalCellImages R148CubicalCellSemantics

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def stretchLast : CubeSpace →ₗ[ℝ] CubeSpace where
  toFun x := ![x 0, x 1, 2*x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

def stretchFirst : CubeSpace →ₗ[ℝ] CubeSpace where
  toFun x := ![2*x 0, x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

theorem stretchLast_injective : Function.Injective stretchLast := by
  intro x y h
  have h0 : x 0 = y 0 := congrFun h 0
  have h1 : x 1 = y 1 := congrFun h 1
  have h2 : 2*x 2 = 2*y 2 := congrFun h 2
  have h2' : x 2 = y 2 := by linarith
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2'

theorem stretchFirst_injective : Function.Injective stretchFirst := by
  intro x y h
  have h0 : 2*x 0 = 2*y 0 := congrFun h 0
  have h1 : x 1 = y 1 := congrFun h 1
  have h2 : x 2 = y 2 := congrFun h 2
  have h0' : x 0 = y 0 := by linarith
  funext i
  fin_cases i
  · exact h0'
  · exact h1
  · exact h2

theorem mem_image_stretchLast (S : Set CubeSpace) (x : CubeSpace) :
    x ∈ stretchLast '' S ↔ ![x 0, x 1, x 2/2] ∈ S := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have he : ![(stretchLast u) 0, (stretchLast u) 1, (stretchLast u) 2/2] = u := by
      ext i; fin_cases i <;> simp [stretchLast]
    exact he.symm ▸ hu
  · intro hx
    refine ⟨![x 0,x 1,x 2/2],hx,?_⟩
    ext i; fin_cases i <;> simp [stretchLast] <;> ring

theorem mem_image_stretchFirst (S : Set CubeSpace) (x : CubeSpace) :
    x ∈ stretchFirst '' S ↔ ![x 0/2, x 1, x 2] ∈ S := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have he : ![(stretchFirst u) 0/2, (stretchFirst u) 1, (stretchFirst u) 2] = u := by
      ext i; fin_cases i <;> simp [stretchFirst]
    exact he.symm ▸ hu
  · intro hx
    refine ⟨![x 0/2,x 1,x 2],hx,?_⟩
    ext i; fin_cases i <;> simp [stretchFirst] <;> ring

def extendedCodes : Fin 9 → Finset Z4 :=
  ![modelCodes 0, modelCodes 1, modelCodes 2, modelCodes 3, modelCodes 4,
    {![0,1,1,0], ![1,0,1,0], ![0,1,3,0], ![1,0,3,0]},
    {![0,1,1,0], ![1,0,1,0], ![1,1,0,0]},
    {![1,1,0,0], ![3,1,0,0], ![1,2,-1,0], ![3,2,-1,0], ![1,3,-2,0], ![3,3,-2,0]},
    {![1,1,0,0], ![1,3,-2,0], ![1,2,-1,0], ![3,-1,0,0], ![3,1,-2,0], ![3,0,-1,0], ![2,1,-1,0]}]

private theorem extendedCodes_five : extendedCodes 5 =
    {![0,1,1,0], ![1,0,1,0], ![0,1,3,0], ![1,0,3,0]} := rfl

private theorem extendedCodes_six : extendedCodes 6 =
    {![0,1,1,0], ![1,0,1,0], ![1,1,0,0]} := rfl

private theorem extendedCodes_seven : extendedCodes 7 =
    {![1,1,0,0], ![3,1,0,0], ![1,2,-1,0], ![3,2,-1,0], ![1,3,-2,0], ![3,3,-2,0]} := rfl

private theorem extendedCodes_eight : extendedCodes 8 =
    {![1,1,0,0], ![1,3,-2,0], ![1,2,-1,0], ![3,-1,0,0],
      ![3,1,-2,0], ![3,0,-1,0], ![2,1,-1,0]} := rfl

private theorem point_bounds (a t : ℝ) : (a ≤ t ∧ t ≤ a) ↔ t = a :=
  ⟨fun h => le_antisymm h.2 h.1, fun h => by rw [h]; exact ⟨le_rfl,le_rfl⟩⟩

private theorem split_bounds (t : ℝ) :
    ((0 ≤ t ∧ t ≤ 1) ∨ (1 ≤ t ∧ t ≤ 2)) ↔ (0 ≤ t ∧ t ≤ 2) := by
  constructor
  · rintro (⟨h0,h1⟩ | ⟨h0,h1⟩) <;> constructor <;> linarith
  · rintro ⟨h0,h2⟩
    by_cases h1 : t ≤ 1
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inr ⟨(lt_of_not_ge h1).le,h2⟩

private theorem cell_lift3 (a b c : ℤ) :
    R148CubicalCellSemantics.closedCell ![a,b,c,0] =
      lift3 '' Icc
        (![((a/2 : ℤ) : ℝ), ((b/2 : ℤ) : ℝ), ((c/2 : ℤ) : ℝ)] : CubeSpace)
        ![(((a+1)/2 : ℤ) : ℝ), (((b+1)/2 : ℤ) : ℝ), (((c+1)/2 : ℤ) : ℝ)] := by
  ext x
  rw [mem_image_lift3]
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      fin_cases i
      · exact (h 0).1
      · exact (h 1).1
      · exact (h 2).1
    · intro i
      fin_cases i
      · exact (h 0).2
      · exact (h 1).2
      · exact (h 2).2
    · exact le_antisymm (by simpa using (h 3).2) (by simpa using (h 3).1)
  · rintro ⟨⟨hl,hu⟩,h3⟩
    intro i
    fin_cases i
    · exact ⟨hl 0,hu 0⟩
    · exact ⟨hl 1,hu 1⟩
    · exact ⟨hl 2,hu 2⟩
    · norm_num
      change (0 : ℝ) ≤ x 3 ∧ x 3 ≤ 0
      exact ⟨h3.ge,h3.le⟩

private theorem pairFan_boxes :
    pairFan = Icc (![0,0,0] : CubeSpace) ![0,1,1] ∪
      Icc ![0,0,0] ![1,0,1] := by
  ext u
  constructor
  · rintro ⟨h,h0 | h1⟩
    · refine Or.inl ⟨?_,?_⟩
      · intro i
        fin_cases i
        · exact h.1 0
        · exact h.1 1
        · exact h.1 2
      · intro i
        fin_cases i
        · exact h0.le
        · exact h.2 1
        · exact h.2 2
    · refine Or.inr ⟨?_,?_⟩
      · intro i
        fin_cases i
        · exact h.1 0
        · exact h.1 1
        · exact h.1 2
      · intro i
        fin_cases i
        · exact h.2 0
        · exact h1.le
        · exact h.2 2
  · rintro (h | h)
    · refine ⟨⟨?_,?_⟩,Or.inl (le_antisymm (h.2 0) (h.1 0))⟩
      · intro i
        fin_cases i
        · exact h.1 0
        · exact h.1 1
        · exact h.1 2
      · intro i
        fin_cases i
        · exact (h.2 0).trans zero_le_one
        · exact h.2 1
        · exact h.2 2
    · refine ⟨⟨?_,?_⟩,Or.inr (le_antisymm (h.2 1) (h.1 1))⟩
      · intro i
        fin_cases i
        · exact h.1 0
        · exact h.1 1
        · exact h.1 2
      · intro i
        fin_cases i
        · exact h.2 0
        · exact (h.2 1).trans zero_le_one
        · exact h.2 2

private theorem stretchLast_box (a b : CubeSpace) :
    stretchLast '' Icc a b = Icc (stretchLast a) (stretchLast b) := by
  ext x
  rw [mem_image_stretchLast]
  constructor
  · intro h
    constructor
    · intro i
      fin_cases i
      · exact h.1 0
      · exact h.1 1
      · have hh := h.1 2
        change a 2 ≤ x 2 / 2 at hh
        change 2 * a 2 ≤ x 2
        linarith
    · intro i
      fin_cases i
      · exact h.2 0
      · exact h.2 1
      · have hh := h.2 2
        change x 2 / 2 ≤ b 2 at hh
        change x 2 ≤ 2 * b 2
        linarith
  · intro h
    constructor
    · intro i
      fin_cases i
      · exact h.1 0
      · exact h.1 1
      · have hh := h.1 2
        change 2 * a 2 ≤ x 2 at hh
        change a 2 ≤ x 2 / 2
        linarith
    · intro i
      fin_cases i
      · exact h.2 0
      · exact h.2 1
      · have hh := h.2 2
        change x 2 ≤ 2 * b 2 at hh
        change x 2 / 2 ≤ b 2
        linarith

private theorem stretchFirst_box (a b : CubeSpace) :
    stretchFirst '' Icc a b = Icc (stretchFirst a) (stretchFirst b) := by
  ext x
  rw [mem_image_stretchFirst]
  constructor
  · intro h
    constructor
    · intro i
      fin_cases i
      · have hh := h.1 0
        change a 0 ≤ x 0 / 2 at hh
        change 2 * a 0 ≤ x 0
        linarith
      · exact h.1 1
      · exact h.1 2
    · intro i
      fin_cases i
      · have hh := h.2 0
        change x 0 / 2 ≤ b 0 at hh
        change x 0 ≤ 2 * b 0
        linarith
      · exact h.2 1
      · exact h.2 2
  · intro h
    constructor
    · intro i
      fin_cases i
      · have hh := h.1 0
        change 2 * a 0 ≤ x 0 at hh
        change a 0 ≤ x 0 / 2
        linarith
      · exact h.1 1
      · exact h.1 2
    · intro i
      fin_cases i
      · have hh := h.2 0
        change x 0 ≤ 2 * b 0 at hh
        change x 0 / 2 ≤ b 0
        linarith
      · exact h.2 1
      · exact h.2 2

private theorem box_split_first (a b c d e f m : ℝ) (ham : a ≤ m) (hmd : m ≤ d) :
    Icc (![a,b,c] : CubeSpace) ![d,e,f] =
      Icc ![a,b,c] ![m,e,f] ∪ Icc ![m,b,c] ![d,e,f] := by
  ext u
  constructor
  · intro h
    by_cases hm : u 0 ≤ m
    · refine Or.inl ⟨h.1,?_⟩
      intro i
      fin_cases i
      · exact hm
      · exact h.2 1
      · exact h.2 2
    · refine Or.inr ⟨?_,h.2⟩
      intro i
      fin_cases i
      · exact (lt_of_not_ge hm).le
      · exact h.1 1
      · exact h.1 2
  · rintro (h | h)
    · refine ⟨h.1,?_⟩
      intro i
      fin_cases i
      · exact (h.2 0).trans hmd
      · exact h.2 1
      · exact h.2 2
    · refine ⟨?_,h.2⟩
      intro i
      fin_cases i
      · exact ham.trans (h.1 0)
      · exact h.1 1
      · exact h.1 2

private theorem box_split_last (a b c d e f m : ℝ) (hcm : c ≤ m) (hmf : m ≤ f) :
    Icc (![a,b,c] : CubeSpace) ![d,e,f] =
      Icc ![a,b,c] ![d,e,m] ∪ Icc ![a,b,m] ![d,e,f] := by
  ext u
  constructor
  · intro h
    by_cases hm : u 2 ≤ m
    · refine Or.inl ⟨h.1,?_⟩
      intro i
      fin_cases i
      · exact h.2 0
      · exact h.2 1
      · exact hm
    · refine Or.inr ⟨?_,h.2⟩
      intro i
      fin_cases i
      · exact h.1 0
      · exact h.1 1
      · exact (lt_of_not_ge hm).le
  · rintro (h | h)
    · refine ⟨h.1,?_⟩
      intro i
      fin_cases i
      · exact h.2 0
      · exact h.2 1
      · exact (h.2 2).trans hmf
    · refine ⟨?_,h.2⟩
      intro i
      fin_cases i
      · exact h.1 0
      · exact h.1 1
      · exact hcm.trans (h.1 2)

private theorem tripleFan_split :
    tripleFan = pairFan ∪ Icc (![0,0,0] : CubeSpace) ![1,1,0] := by
  ext u
  constructor
  · rintro ⟨h,h0 | h1 | h2⟩
    · exact Or.inl ⟨h,Or.inl h0⟩
    · exact Or.inl ⟨h,Or.inr h1⟩
    · refine Or.inr ⟨?_,?_⟩
      · intro i
        fin_cases i
        · exact h.1 0
        · exact h.1 1
        · exact h.1 2
      · intro i
        fin_cases i
        · exact h.2 0
        · exact h.2 1
        · exact h2.le
  · rintro (h | h)
    · rcases h.2 with h0 | h1
      · exact ⟨h.1,Or.inl h0⟩
      · exact ⟨h.1,Or.inr (Or.inl h1)⟩
    · refine ⟨⟨?_,?_⟩,Or.inr (Or.inr (le_antisymm (h.2 2) (h.1 2)))⟩
      · intro i
        fin_cases i
        · exact h.1 0
        · exact h.1 1
        · exact h.1 2
      · intro i
        fin_cases i
        · exact h.2 0
        · exact h.2 1
        · exact (h.2 2).trans zero_le_one

theorem model_five_image : lift3 '' (stretchLast '' pairFan) = cellUnion (extendedCodes 5) := by
  have s0 : stretchLast '' Icc (![0,0,0] : CubeSpace) ![0,1,1] =
      Icc ![0,0,0] ![0,1,2] := by
    simpa [stretchLast] using stretchLast_box (![0,0,0] : CubeSpace) ![0,1,1]
  have s1 : stretchLast '' Icc (![0,0,0] : CubeSpace) ![1,0,1] =
      Icc ![0,0,0] ![1,0,2] := by
    simpa [stretchLast] using stretchLast_box (![0,0,0] : CubeSpace) ![1,0,1]
  have c0 := cell_lift3 0 1 1
  have c1 := cell_lift3 1 0 1
  have c2 := cell_lift3 0 1 3
  have c3 := cell_lift3 1 0 3
  norm_num at c0 c1 c2 c3
  rw [pairFan_boxes,Set.image_union,s0,s1,
    box_split_last 0 0 0 0 1 2 1 (by norm_num) (by norm_num),
    box_split_last 0 0 0 1 0 2 1 (by norm_num) (by norm_num)]
  simp only [Set.image_union]
  rw [← c0,← c1,← c2,← c3]
  simp [extendedCodes_five,cellUnion,Set.union_assoc,Set.union_left_comm,Set.union_comm]

theorem model_six_image : lift3 '' tripleFan = cellUnion (extendedCodes 6) := by
  have c2 := cell_lift3 1 1 0
  norm_num at c2
  rw [tripleFan_split,Set.image_union,model_two_image,← c2]
  simp [extendedCodes_six,modelCodes,cellUnion,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Set.union_assoc]

theorem model_seven_image : lift3 '' (stretchFirst '' BingCubicalZigzagDisk.zigzag) =
    cellUnion (extendedCodes 7) := by
  have s0 : stretchFirst '' Icc (![0,0,0] : CubeSpace) ![1,1,0] =
      Icc ![0,0,0] ![2,1,0] := by
    simpa [stretchFirst] using stretchFirst_box (![0,0,0] : CubeSpace) ![1,1,0]
  have s1 : stretchFirst '' Icc (![0,1,-1] : CubeSpace) ![1,1,0] =
      Icc ![0,1,-1] ![2,1,0] := by
    simpa [stretchFirst] using stretchFirst_box (![0,1,-1] : CubeSpace) ![1,1,0]
  have s2 : stretchFirst '' Icc (![0,1,-1] : CubeSpace) ![1,2,-1] =
      Icc ![0,1,-1] ![2,2,-1] := by
    simpa [stretchFirst] using stretchFirst_box (![0,1,-1] : CubeSpace) ![1,2,-1]
  have c0 := cell_lift3 1 1 0
  have c1 := cell_lift3 3 1 0
  have c2 := cell_lift3 1 2 (-1)
  have c3 := cell_lift3 3 2 (-1)
  have c4 := cell_lift3 1 3 (-2)
  have c5 := cell_lift3 3 3 (-2)
  norm_num at c0 c1 c2 c3 c4 c5
  simp only [BingCubicalZigzagDisk.zigzag,BingCubicalZigzagDisk.firstSquare,
    BingCubicalZigzagDisk.middleSquare,BingCubicalZigzagDisk.lastSquare,Set.image_union]
  rw [s0,s1,s2,
    box_split_first 0 0 0 2 1 0 1 (by norm_num) (by norm_num),
    box_split_first 0 1 (-1) 2 1 0 1 (by norm_num) (by norm_num),
    box_split_first 0 1 (-1) 2 2 (-1) 1 (by norm_num) (by norm_num)]
  simp only [Set.image_union]
  rw [← c0,← c1,← c2,← c3,← c4,← c5]
  simp [extendedCodes_seven,cellUnion,Set.union_assoc]

theorem model_eight_image : lift3 '' BingCubicalSevenSquareDisk.sevenPatch =
    cellUnion (extendedCodes 8) := by
  have c0 := cell_lift3 1 1 0
  have c1 := cell_lift3 1 3 (-2)
  have c2 := cell_lift3 1 2 (-1)
  have c3 := cell_lift3 3 (-1) 0
  have c4 := cell_lift3 3 1 (-2)
  have c5 := cell_lift3 3 0 (-1)
  have c6 := cell_lift3 2 1 (-1)
  norm_num at c0 c1 c2 c3 c4 c5 c6
  simp only [BingCubicalSevenSquareDisk.sevenPatch,BingCubicalSevenSquareDisk.square0,
    BingCubicalSevenSquareDisk.square1,BingCubicalSevenSquareDisk.square2,
    BingCubicalSevenSquareDisk.square3,BingCubicalSevenSquareDisk.square4,
    BingCubicalSevenSquareDisk.square5,BingCubicalSevenSquareDisk.square6,Set.image_union]
  rw [← c0,← c1,← c2,← c3,← c4,← c5,← c6]
  simp [extendedCodes_eight,cellUnion]

theorem extended_isPLBall (k : Fin 9) : IsPLBall 2 (cellUnion (extendedCodes k)) := by
  fin_cases k
  · change IsPLBall 2 (cellUnion (extendedCodes (0 : Fin 9)))
    exact model_isPLBall 0
  · change IsPLBall 2 (cellUnion (extendedCodes (1 : Fin 9)))
    exact model_isPLBall 1
  · change IsPLBall 2 (cellUnion (extendedCodes (2 : Fin 9)))
    exact model_isPLBall 2
  · change IsPLBall 2 (cellUnion (extendedCodes (3 : Fin 9)))
    exact model_isPLBall 3
  · change IsPLBall 2 (cellUnion (extendedCodes (4 : Fin 9)))
    exact model_isPLBall 4
  · change IsPLBall 2 (cellUnion (extendedCodes (5 : Fin 9)))
    rw [← model_five_image]
    exact isPLBall_image_affine
      (isPLBall_image_affine pairFan_isPLBall stretchLast.toAffineMap stretchLast_injective)
      lift3.toAffineMap lift3_injective
  · change IsPLBall 2 (cellUnion (extendedCodes (6 : Fin 9)))
    rw [← model_six_image]
    exact isPLBall_image_affine tripleFan_isPLBall lift3.toAffineMap lift3_injective
  · change IsPLBall 2 (cellUnion (extendedCodes (7 : Fin 9)))
    rw [← model_seven_image]
    exact isPLBall_image_affine
      (isPLBall_image_affine BingCubicalZigzagDisk.zigzag_isPLBall
        stretchFirst.toAffineMap stretchFirst_injective)
      lift3.toAffineMap lift3_injective
  · change IsPLBall 2 (cellUnion (extendedCodes (8 : Fin 9)))
    rw [← model_eight_image]
    exact isPLBall_image_affine BingCubicalSevenSquareDisk.sevenPatch_isPLBall
      lift3.toAffineMap lift3_injective

end RauzyN4.BingCubicalExtendedFaceModels
