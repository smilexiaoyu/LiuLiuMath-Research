import RauzyN4.R148ActualRecursivePortInvariance
import RauzyN4.ColouredSingletons
import Mathlib.Tactic

/-!
UNVERIFIED_BY_NATIVE_WORKER

Whole recursive-port decomposition, with every complete-word boundary alias
retained.  Four literal prunings are empty.  The fifth proposed pruning,
`A ∩ cellB [0, 0]`, is NOT empty: its two actual points are supplied by
`Coloured.Kernel.pair_singleton 5` and `pair_singleton 14`.  Their complete
affine images belong to `D1` and `D3`, so both are absorbed rather than
discarded.  Only original infinite
addresses, genuine coloured pair contacts, and kernel integer equalities are
used.  There is no open-port finiteness or local simple-connectivity claim.
-/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualRecursivePortDecomposition
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open RauzyN4.OriginalStopping
open RauzyN4.R148ActualRecursivePortAffine
open RauzyN4.R148ActualRecursivePortInvariance

abbrev Blocks := OriginalStopping.Blocks

/- The finite mixed words compare the two actual complete addresses.  An
   unequal-length comparison retains the ENTIRE remaining return block. -/
def compareB10 : PairWord :=
  [(false, true), (false, true), (false, false), (false, false),
   (true, false), (true, true), (false, false)]

def compareB00 : PairWord :=
  [(false, true), (false, true), (false, false), (false, false),
   (true, false), (true, false), (false, false)]

def compareB01110 : PairWord :=
  [(false, true), (false, true), (false, false), (false, false),
   (true, false), (true, false), (false, true)]

def compareA10B0110 : PairWord :=
  [(false, true), (false, true), (false, false), (false, false),
   (true, false), (true, false), (false, true), (true, true),
   (false, false)]

def compareA1110B0110 : PairWord :=
  [(false, true), (false, true), (false, false), (false, false),
   (true, false), (true, false), (false, true), (true, true),
   (true, false)]

theorem compareB10_sides (d e : Digits) :
    prefixLeft compareB10 d = prefixRight (word aBlocks) d ∧
    prefixRight compareB10 e = prefixRight (word (bBlocks ++ [1])) e := by
  exact ⟨rfl, rfl⟩

theorem compareB00_sides (d e : Digits) :
    prefixLeft compareB00 d = prefixRight (word aBlocks) d ∧
    prefixRight compareB00 e = prefixRight (word (bBlocks ++ [0, 0])) e := by
  exact ⟨rfl, rfl⟩

theorem compareB01110_sides (d e : Digits) :
    prefixLeft compareB01110 d = prefixRight (word aBlocks) d ∧
    prefixRight compareB01110 (Coloured.returnDigits 2 e) =
      prefixRight (word (bBlocks ++ [0, 3])) e := by
  exact ⟨rfl, rfl⟩

theorem compareA10B0110_sides (d e : Digits) :
    prefixLeft compareA10B0110 d =
      prefixRight (word (aBlocks ++ [1])) d ∧
    prefixRight compareA10B0110 e =
      prefixRight (word (bBlocks ++ [0, 2])) e := by
  exact ⟨rfl, rfl⟩

theorem compareA1110B0110_sides (d e : Digits) :
    prefixLeft compareA1110B0110 (Coloured.returnDigits 1 d) =
      prefixRight (word (aBlocks ++ [3])) d ∧
    prefixRight compareA1110B0110 e =
      prefixRight (word (bBlocks ++ [0, 2])) e := by
  exact ⟨rfl, rfl⟩

/- These computations concern original carryNext, not sampled points. -/
theorem compareB10_carry :
    wordCarry 0 compareB10 = ![0, -1, 0, 2] := by decide

theorem compareB00_carry :
    wordCarry 0 compareB00 = Coloured.Kernel.carryVector 14 := by decide

theorem compareB01110_carry :
    wordCarry 0 compareB01110 = Coloured.Kernel.carryVector 13 := by decide

theorem compareA10B0110_carry :
    wordCarry 0 compareA10B0110 = ![1, 0, 0, -2] := by decide

theorem compareA1110B0110_carry :
    wordCarry 0 compareA1110B0110 = Coloured.Kernel.carryVector 34 := by decide

theorem compareB10_carry_not_mem :
    wordCarry 0 compareB10 ∉ binaryCarries := by decide

theorem compareA10B0110_carry_not_mem :
    wordCarry 0 compareA10B0110 ∉ binaryCarries := by decide

/- The forward implication complementary to the existing prefix_difference.
   Stable-plane injectivity is applied to the whole code difference. -/
theorem tail_difference_of_prefix_difference (q : Z4) (w : PairWord)
    (d e : Digits)
    (h : originalCode (prefixRight w e) -
      originalCode (prefixLeft w d) = proj q) :
    originalCode e - originalCode d = proj (wordCarry q w) := by
  induction w generalizing q with
  | nil => exact h
  | cons a w ih =>
      have hh : H (originalCode (prefixRight w e) -
          originalCode (prefixLeft w d)) =
          H (proj (carryNext q a.1 a.2)) := by
        change originalCode (cons a.2 (prefixRight w e)) -
          originalCode (cons a.1 (prefixLeft w d)) = proj q at h
        rw [code_cons, code_cons] at h
        have hcarry : H (proj (carryNext q a.1 a.2)) = proj q +
            ((if a.1 then (1 : ℝ) else 0) - (if a.2 then 1 else 0)) • v :=
          carryNext_projection q a.1 a.2
        rw [hcarry]
        have hsub : H (originalCode (prefixRight w e) -
            originalCode (prefixLeft w d)) =
            H (originalCode (prefixRight w e)) -
              H (originalCode (prefixLeft w d)) := by
          simp [H, M_sub, P_sub]
        rw [hsub]
        ext i
        have hi := congrFun h i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      have ht : originalCode (prefixRight w e) -
          originalCode (prefixLeft w d) = proj (carryNext q a.1 a.2) :=
        H_injective_on_plane
          (stable_difference (originalCode_mem_plane _) (originalCode_mem_plane _))
          (total_P _) hh
      exact ih (carryNext q a.1 a.2) ht

theorem intCarry_prefix (q : Z4) (w : PairWord) (d e : Digits) :
    intCarry q (prefixLeft w d) (prefixRight w e) w.length =
      wordCarry q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      rw [List.length_cons, ← intCarry_drop_one]
      simpa only [prefixLeft, prefixRight, cons_zero, drop_one_cons, wordCarry]
        using ih (carryNext q a.1 a.2)

theorem carry_mem_of_equal_prefixed_codes (w : PairWord) (d e : Digits)
    (h : originalCode (prefixLeft w d) = originalCode (prefixRight w e)) :
    wordCarry 0 w ∈ binaryCarries := by
  have hz : (0 : Z4) ∈ binaryCarries := by decide
  have he : originalCode (prefixRight w e) -
      originalCode (prefixLeft w d) = proj 0 := by rw [h, sub_self, proj_zero]
  have hm := actual_binary_carry_mem hz he w.length
  rwa [intCarry_prefix] at hm

/- The four genuinely empty complete intersections. -/
theorem A_inter_B10_empty : A ∩ cellB [1] = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨d, _, hd⟩ := hx.1
  obtain ⟨e, _, he⟩ := hx.2
  have hcodes : originalCode (prefixLeft compareB10 d) =
      originalCode (prefixRight compareB10 e) := by
    rw [(compareB10_sides d e).1, (compareB10_sides d e).2, hd, he]
  exact compareB10_carry_not_mem (carry_mem_of_equal_prefixed_codes _ _ _ hcodes)

theorem A10_inter_B0110_empty : cellA [1] ∩ cellB [0, 2] = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨d, _, hd⟩ := hx.1
  obtain ⟨e, _, he⟩ := hx.2
  have hcodes : originalCode (prefixLeft compareA10B0110 d) =
      originalCode (prefixRight compareA10B0110 e) := by
    rw [(compareA10B0110_sides d e).1, (compareA10B0110_sides d e).2, hd, he]
  exact compareA10B0110_carry_not_mem
    (carry_mem_of_equal_prefixed_codes _ _ _ hcodes)

theorem A_inter_B01110_empty : A ∩ cellB [0, 3] = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨d, hd, hdx⟩ := hx.1
  obtain ⟨e, he, hex⟩ := hx.2
  have hdlegal : Admissible d := (word_admissible_iff aBlocks d).mp hd
  have helegal : Admissible e :=
    (word_admissible_iff (bBlocks ++ [0, 3]) e).mp he
  have hdiff : originalCode (Coloured.returnDigits 2 e) - originalCode d =
      proj (Coloured.Kernel.carryVector 13) := by
    have hp : originalCode (prefixRight compareB01110 (Coloured.returnDigits 2 e)) -
        originalCode (prefixLeft compareB01110 d) = proj 0 := by
      rw [(compareB01110_sides d e).1, (compareB01110_sides d e).2,
        hdx, hex, sub_self, proj_zero]
    simpa only [compareB01110_carry] using
      tail_difference_of_prefix_difference 0 compareB01110 d
        (Coloured.returnDigits 2 e) hp
  have hdTile : originalCode d ∈ originalTile := ⟨d, hdlegal, rfl⟩
  rw [← Coloured.tiles_cover] at hdTile
  obtain ⟨j, hj⟩ := mem_iUnion.mp hdTile
  have heTile : originalCode (Coloured.returnDigits 2 e) ∈ Coloured.tile 2 :=
    (Coloured.tile_codes 2 _).mpr ⟨e, helegal, rfl⟩
  have hm : originalCode (Coloured.returnDigits 2 e) ∈
      Coloured.pairSet (Coloured.Kernel.state (2, 13, j)) := by
    refine ⟨heTile, ?_⟩
    change originalCode (Coloured.returnDigits 2 e) -
      proj (Coloured.Kernel.carryVector 13) ∈ Coloured.tile j
    rw [← hdiff, sub_sub_cancel]
    exact hj
  have hr : 0 < Coloured.Kernel.rank (2, 13, j) := by fin_cases j <;> decide
  rw [Coloured.Kernel.pair_empty_of_rank_pos _ hr] at hm
  exact hm

theorem A1110_inter_B0110_empty : cellA [3] ∩ cellB [0, 2] = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨d, hd, hdx⟩ := hx.1
  obtain ⟨e, he, hex⟩ := hx.2
  have hdlegal : Admissible d :=
    (word_admissible_iff (aBlocks ++ [3]) d).mp hd
  have helegal : Admissible e :=
    (word_admissible_iff (bBlocks ++ [0, 2]) e).mp he
  have hdiff : originalCode e - originalCode (Coloured.returnDigits 1 d) =
      proj (Coloured.Kernel.carryVector 34) := by
    have hp : originalCode (prefixRight compareA1110B0110 e) -
        originalCode (prefixLeft compareA1110B0110 (Coloured.returnDigits 1 d)) =
        proj 0 := by
      rw [(compareA1110B0110_sides d e).1, (compareA1110B0110_sides d e).2,
        hdx, hex, sub_self, proj_zero]
    simpa only [compareA1110B0110_carry] using
      tail_difference_of_prefix_difference 0 compareA1110B0110
        (Coloured.returnDigits 1 d) e hp
  have heTile : originalCode e ∈ originalTile := ⟨e, helegal, rfl⟩
  rw [← Coloured.tiles_cover] at heTile
  obtain ⟨i, hi⟩ := mem_iUnion.mp heTile
  have hdTile : originalCode (Coloured.returnDigits 1 d) ∈ Coloured.tile 1 :=
    (Coloured.tile_codes 1 _).mpr ⟨d, hdlegal, rfl⟩
  have hm : originalCode e ∈
      Coloured.pairSet (Coloured.Kernel.state (i, 34, 1)) := by
    refine ⟨hi, ?_⟩
    change originalCode e - proj (Coloured.Kernel.carryVector 34) ∈ Coloured.tile 1
    rw [← hdiff, sub_sub_cancel]
    exact hdTile
  have hr : 0 < Coloured.Kernel.rank (i, 34, 1) := by fin_cases i <;> decide
  rw [Coloured.Kernel.pair_empty_of_rank_pos _ hr] at hm
  exact hm

/- Both surviving B00 contacts, with their complete aliases. -/
def kernelPoint (k : Coloured.Kernel.WitnessId) : stablePlane :=
  ⟨Coloured.Kernel.witnessPoint k, Coloured.Kernel.rationalPoint_plane _⟩

theorem kernelPoint_mem_original_tile (k : Coloured.Kernel.WitnessId) :
    (kernelPoint k : R4) ∈ originalTile :=
  Coloured.tile_subset _ (Coloured.Kernel.witnessPoint_left k)

theorem kernelPoint_mem_plane_tile (k : Coloured.Kernel.WitnessId) :
    kernelPoint k ∈ planeTranslate 0 := by
  simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using
    kernelPoint_mem_original_tile k

theorem kernelPoint_image_mem (b : Blocks) (k : Coloured.Kernel.WitnessId) :
    AffineCylinderInteriors.wordHomeomorph (word b) (kernelPoint k) ∈
      planeCell b := by
  rw [planeCell_eq_homeomorph_image]
  exact ⟨kernelPoint k, kernelPoint_mem_plane_tile k, rfl⟩

theorem affineWord_rationalPoint (w : PairWord) (q : Z4) :
    RauzyN4.affineWord w (Coloured.Kernel.rationalPoint q) =
      Coloured.Kernel.rationalPoint
        ((Coloured.Kernel.witnessDenominator : ℤ) • wordShift w +
          (integerM^[w.length]) q) := by
  rw [affineWord_formula]
  unfold Coloured.Kernel.rationalPoint
  rw [iterate_smul, iterate_proj, proj_add, Coloured.Kernel.proj_zsmul,
    smul_add, smul_smul]
  norm_num [Coloured.Kernel.witnessDenominator]

def b00Point : stablePlane :=
  AffineCylinderInteriors.wordHomeomorph (word (bBlocks ++ [0, 0]))
    (kernelPoint 23)

theorem b00Point_eq_A_image :
    b00Point = AffineCylinderInteriors.wordHomeomorph (word aBlocks)
      (kernelPoint 44) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
    (Coloured.Kernel.witnessPoint 23) =
      RauzyN4.affineWord (word aBlocks) (Coloured.Kernel.witnessPoint 44)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  congr 1
  decide

theorem b00Point_eq_B010_image :
    b00Point = AffineCylinderInteriors.wordHomeomorph (word (bBlocks ++ [0, 1]))
      (kernelPoint 15) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
    (Coloured.Kernel.witnessPoint 23) =
      RauzyN4.affineWord (word (bBlocks ++ [0, 1])) (Coloured.Kernel.witnessPoint 15)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  congr 1
  decide

theorem b00Point_eq_A0_image :
    b00Point = AffineCylinderInteriors.wordHomeomorph (word (aBlocks ++ [0]))
      (kernelPoint 91) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
    (Coloured.Kernel.witnessPoint 23) =
      RauzyN4.affineWord (word (aBlocks ++ [0])) (Coloured.Kernel.witnessPoint 91)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  congr 1
  decide

theorem b00Point_eq_B0110_image :
    b00Point = AffineCylinderInteriors.wordHomeomorph (word (bBlocks ++ [0, 2]))
      (kernelPoint 91) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
    (Coloured.Kernel.witnessPoint 23) =
      RauzyN4.affineWord (word (bBlocks ++ [0, 2])) (Coloured.Kernel.witnessPoint 91)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  congr 1
  decide

theorem b00Point_eq_B1110_image :
    b00Point = AffineCylinderInteriors.wordHomeomorph (word (bBlocks ++ [3]))
      (kernelPoint 15) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
    (Coloured.Kernel.witnessPoint 23) =
      RauzyN4.affineWord (word (bBlocks ++ [3])) (Coloured.Kernel.witnessPoint 15)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  congr 1
  decide

theorem b00Point_mem_A : b00Point ∈ A := by
  rw [b00Point_eq_A_image]
  exact kernelPoint_image_mem aBlocks 44

theorem b00Point_mem_B00 : b00Point ∈ cellB [0, 0] :=
  kernelPoint_image_mem (bBlocks ++ [0, 0]) 23

theorem b00Point_mem_D1 : b00Point ∈ D1 := by
  refine ⟨b00Point_mem_A, ?_⟩
  rw [b00Point_eq_B010_image]
  exact kernelPoint_image_mem (bBlocks ++ [0, 1]) 15

theorem b00Point_mem_D2 : b00Point ∈ D2 := by
  constructor
  · rw [b00Point_eq_A0_image]
    exact kernelPoint_image_mem (aBlocks ++ [0]) 91
  · rw [b00Point_eq_B0110_image]
    exact kernelPoint_image_mem (bBlocks ++ [0, 2]) 91

theorem b00Point_mem_recursive_piece : b00Point ∈ g '' F := by
  rw [g_image_F]
  refine ⟨b00Point_mem_A, ?_⟩
  change b00Point ∈ planeCell (bBlocks ++ [3])
  rw [b00Point_eq_B1110_image]
  exact kernelPoint_image_mem (bBlocks ++ [3]) 15

/- The additional live state (1,14,2) is a second genuine singleton.  It
   must not be discarded by the colour classification. -/
def b00OtherPoint : stablePlane :=
  AffineCylinderInteriors.wordHomeomorph (word (bBlocks ++ [0, 0]))
    (kernelPoint 70)

theorem b00OtherPoint_eq_A_image :
    b00OtherPoint = AffineCylinderInteriors.wordHomeomorph (word aBlocks)
      (kernelPoint 125) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
    (Coloured.Kernel.witnessPoint 70) =
      RauzyN4.affineWord (word aBlocks) (Coloured.Kernel.witnessPoint 125)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  congr 1
  decide

theorem b00OtherPoint_eq_A110_image :
    b00OtherPoint = AffineCylinderInteriors.wordHomeomorph (word (aBlocks ++ [2]))
      (kernelPoint 18) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
    (Coloured.Kernel.witnessPoint 70) =
      RauzyN4.affineWord (word (aBlocks ++ [2])) (Coloured.Kernel.witnessPoint 18)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  congr 1
  decide

theorem b00OtherPoint_eq_B0110_image :
    b00OtherPoint = AffineCylinderInteriors.wordHomeomorph (word (bBlocks ++ [0, 2]))
      (kernelPoint 67) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
    (Coloured.Kernel.witnessPoint 70) =
      RauzyN4.affineWord (word (bBlocks ++ [0, 2])) (Coloured.Kernel.witnessPoint 67)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  congr 1
  decide

theorem b00OtherPoint_eq_B1110_image :
    b00OtherPoint = AffineCylinderInteriors.wordHomeomorph (word (bBlocks ++ [3]))
      (kernelPoint 18) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
    (Coloured.Kernel.witnessPoint 70) =
      RauzyN4.affineWord (word (bBlocks ++ [3])) (Coloured.Kernel.witnessPoint 18)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  congr 1
  decide

theorem b00OtherPoint_mem_A : b00OtherPoint ∈ A := by
  rw [b00OtherPoint_eq_A_image]
  exact kernelPoint_image_mem aBlocks 125

theorem b00OtherPoint_mem_B00 : b00OtherPoint ∈ cellB [0, 0] :=
  kernelPoint_image_mem (bBlocks ++ [0, 0]) 70

theorem b00OtherPoint_mem_D3 : b00OtherPoint ∈ D3 := by
  constructor
  · rw [b00OtherPoint_eq_A110_image]
    exact kernelPoint_image_mem (aBlocks ++ [2]) 18
  · rw [b00OtherPoint_eq_B0110_image]
    exact kernelPoint_image_mem (bBlocks ++ [0, 2]) 67

theorem b00OtherPoint_mem_recursive_piece : b00OtherPoint ∈ g '' F := by
  rw [g_image_F]
  refine ⟨b00OtherPoint_mem_A, ?_⟩
  change b00OtherPoint ∈ planeCell (bBlocks ++ [3])
  rw [b00OtherPoint_eq_B1110_image]
  exact kernelPoint_image_mem (bBlocks ++ [3]) 18

theorem b00OtherPoint_ne_b00Point : b00OtherPoint ≠ b00Point := by
  intro he
  have hk : kernelPoint 70 = kernelPoint 23 :=
    (AffineCylinderInteriors.wordHomeomorph
      (word (bBlocks ++ [0, 0]))).injective he
  have h0 := congrArg (fun x : stablePlane => (x : R4) 0) hk
  have h70 : Coloured.Kernel.witnessNum 70 = (![1, -2, 1, 1] : Z4) := by decide
  have h23 : Coloured.Kernel.witnessNum 23 = (![-2, -2, 1, 1] : Z4) := by decide
  change Coloured.Kernel.rationalPoint (Coloured.Kernel.witnessNum 70) 0 =
    Coloured.Kernel.rationalPoint (Coloured.Kernel.witnessNum 23) 0 at h0
  rw [h70, h23] at h0
  norm_num [Coloured.Kernel.rationalPoint,
    Coloured.Kernel.witnessDenominator, proj, latticeVec, P, total, perron,
    Matrix.vecHead, Matrix.cons_val_two, Matrix.cons_val_three,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
  linarith [b_lt_one]

theorem compareB00_rank_zero_colours (i j : Coloured.Colour)
    (h : Coloured.Kernel.rank (i, 14, j) = 0) :
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) := by
  revert h
  fin_cases i <;> fin_cases j <;> decide

theorem A_inter_B00_eq_pair :
    A ∩ cellB [0, 0] = {b00Point, b00OtherPoint} := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨d, hd, hdx⟩ := hx.1
    obtain ⟨e, he, hex⟩ := hx.2
    have hdlegal : Admissible d := (word_admissible_iff aBlocks d).mp hd
    have helegal : Admissible e :=
      (word_admissible_iff (bBlocks ++ [0, 0]) e).mp he
    have hdiff : originalCode e - originalCode d =
        proj (Coloured.Kernel.carryVector 14) := by
      have hp : originalCode (prefixRight compareB00 e) -
          originalCode (prefixLeft compareB00 d) = proj 0 := by
        rw [(compareB00_sides d e).1, (compareB00_sides d e).2,
          hdx, hex, sub_self, proj_zero]
      simpa only [compareB00_carry] using
        tail_difference_of_prefix_difference 0 compareB00 d e hp
    have heTile : originalCode e ∈ originalTile := ⟨e, helegal, rfl⟩
    have hdTile : originalCode d ∈ originalTile := ⟨d, hdlegal, rfl⟩
    rw [← Coloured.tiles_cover] at heTile hdTile
    obtain ⟨i, hi⟩ := mem_iUnion.mp heTile
    obtain ⟨j, hj⟩ := mem_iUnion.mp hdTile
    have hm : originalCode e ∈
        Coloured.pairSet (Coloured.Kernel.state (i, 14, j)) := by
      refine ⟨hi, ?_⟩
      change originalCode e - proj (Coloured.Kernel.carryVector 14) ∈ Coloured.tile j
      rw [← hdiff, sub_sub_cancel]
      exact hj
    have hr := (Coloured.Kernel.pair_nonempty_iff_rank_zero (i, 14, j)).mp
      ⟨originalCode e, hm⟩
    have hepoint : originalCode e = Coloured.Kernel.witnessPoint 23 ∨
        originalCode e = Coloured.Kernel.witnessPoint 70 := by
      rcases compareB00_rank_zero_colours i j hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hsingle : Coloured.pairSet (Coloured.Kernel.state (0, 14, 0)) =
            {Coloured.Kernel.witnessPoint 23} :=
          Coloured.Kernel.pair_singleton 5
        rw [hsingle] at hm
        exact Or.inl (mem_singleton_iff.mp hm)
      · have hsingle : Coloured.pairSet (Coloured.Kernel.state (1, 14, 2)) =
            {Coloured.Kernel.witnessPoint 70} :=
          Coloured.Kernel.pair_singleton 14
        rw [hsingle] at hm
        exact Or.inr (mem_singleton_iff.mp hm)
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hepoint with hepoint | hepoint
    · apply Or.inl
      apply Subtype.ext
      calc
        (x : R4) = originalCode (prefixRight (word (bBlocks ++ [0, 0])) e) := hex.symm
        _ = RauzyN4.affineWord (word (bBlocks ++ [0, 0])) (originalCode e) :=
          (affineWord_code _ _).symm
        _ = RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
            (Coloured.Kernel.witnessPoint 23) := by rw [hepoint]
        _ = (b00Point : R4) := by
          simpa only [b00Point, kernelPoint] using
            (AffineCylinderInteriors.wordHomeomorph_val
              (word (bBlocks ++ [0, 0])) (kernelPoint 23)).symm
    · apply Or.inr
      apply Subtype.ext
      calc
        (x : R4) = originalCode (prefixRight (word (bBlocks ++ [0, 0])) e) := hex.symm
        _ = RauzyN4.affineWord (word (bBlocks ++ [0, 0])) (originalCode e) :=
          (affineWord_code _ _).symm
        _ = RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
            (Coloured.Kernel.witnessPoint 70) := by rw [hepoint]
        _ = (b00OtherPoint : R4) := by
          simpa only [b00OtherPoint, kernelPoint] using
            (AffineCylinderInteriors.wordHomeomorph_val
              (word (bBlocks ++ [0, 0])) (kernelPoint 70)).symm
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨b00Point_mem_A, b00Point_mem_B00⟩
    · exact ⟨b00OtherPoint_mem_A, b00OtherPoint_mem_B00⟩

theorem A_inter_B00_nonempty : (A ∩ cellB [0, 0]).Nonempty :=
  ⟨b00Point, b00Point_mem_A, b00Point_mem_B00⟩

theorem A_inter_B00_ne_empty : A ∩ cellB [0, 0] ≠ ∅ :=
  A_inter_B00_nonempty.ne_empty

theorem A_inter_B00_subset_D1_union_D3 : A ∩ cellB [0, 0] ⊆ D1 ∪ D3 := by
  rw [A_inter_B00_eq_pair]
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact Or.inl b00Point_mem_D1
  · exact Or.inr b00OtherPoint_mem_D3

/- Full first-return coverage at every complete suffix, retaining ALL aliases. -/
theorem complete_children_cover (p : Blocks) :
    planeCell p = ⋃ i : Coloured.Colour, planeCell (p ++ [i]) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨d, hd, hdx⟩ := hx
    have hdlegal : Admissible d := (word_admissible_iff p d).mp hd
    obtain ⟨i, e, he, hde⟩ := first_return_decomposition d hdlegal
    apply mem_iUnion.mpr
    refine ⟨i, e, word_prefix_admissible (p ++ [i]) he, ?_⟩
    rw [word_append, prefixRight_append]
    simpa only [word, List.append_nil, prefixRight_returnWord, ← hde] using hdx
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact R148ActualCofinalStoppingCores.planeCell_append_subset p [i] hi

theorem A_inter_B0110_eq_D2_union_D3 :
    A ∩ cellB [0, 2] = D2 ∪ D3 := by
  apply Subset.antisymm
  · intro x hx
    have hchild := hx.1
    change x ∈ planeCell aBlocks at hchild
    rw [complete_children_cover] at hchild
    obtain ⟨i, hi⟩ := mem_iUnion.mp hchild
    fin_cases i
    · exact Or.inl ⟨hi, hx.2⟩
    · have hm : x ∈ cellA [1] ∩ cellB [0, 2] := ⟨hi, hx.2⟩
      rw [A10_inter_B0110_empty] at hm
      exact hm.elim
    · exact Or.inr ⟨hi, hx.2⟩
    · have hm : x ∈ cellA [3] ∩ cellB [0, 2] := ⟨hi, hx.2⟩
      rw [A1110_inter_B0110_empty] at hm
      exact hm.elim
  · intro x hx
    rcases hx with hx | hx
    · exact ⟨(D2_subset_F hx).1, hx.2⟩
    · exact ⟨(D3_subset_F hx).1, hx.2⟩

/- The resulting literal recursive equation has no caller contact certificate. -/
theorem whole_recursive_port_decomposition :
    F = D1 ∪ D2 ∪ D3 ∪ D4 ∪ g '' F := by
  apply Subset.antisymm
  · intro x hx
    have hB := hx.2
    change x ∈ planeCell bBlocks at hB
    rw [complete_children_cover] at hB
    obtain ⟨i, hi⟩ := mem_iUnion.mp hB
    fin_cases i
    · rw [complete_children_cover] at hi
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      fin_cases j
      · rcases A_inter_B00_subset_D1_union_D3 ⟨hx.1, hj⟩ with hm | hm
        · exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
        · exact Or.inl (Or.inl (Or.inr hm))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx.1, hj⟩)))
      · have hm : x ∈ A ∩ cellB [0, 2] := ⟨hx.1, hj⟩
        rw [A_inter_B0110_eq_D2_union_D3] at hm
        rcases hm with hm | hm
        · exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
        · exact Or.inl (Or.inl (Or.inr hm))
      · have hm : x ∈ A ∩ cellB [0, 3] := ⟨hx.1, hj⟩
        rw [A_inter_B01110_empty] at hm
        exact hm.elim
    · have hm : x ∈ A ∩ cellB [1] := ⟨hx.1, hi⟩
      rw [A_inter_B10_empty] at hm
      exact hm.elim
    · exact Or.inl (Or.inr ⟨hx.1, hi⟩)
    · apply Or.inr
      rw [g_image_F]
      exact ⟨hx.1, hi⟩
  · intro x hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact D1_subset_F hx
    · exact D2_subset_F hx
    · exact D3_subset_F hx
    · exact D4_subset_F hx
    · exact g_image_F_subset_F hx

/- Every full iteration has the same complete-cell decomposition. -/
theorem iterate_whole_recursive_port_decomposition (j : ℕ) :
    (g^[j]) '' F =
      (g^[j]) '' D1 ∪ (g^[j]) '' D2 ∪ (g^[j]) '' D3 ∪
      (g^[j]) '' D4 ∪ (g^[j+1]) '' F := by
  calc
    (g^[j]) '' F = (g^[j]) '' (D1 ∪ D2 ∪ D3 ∪ D4 ∪ g '' F) :=
      congrArg (fun E => (g^[j]) '' E) whole_recursive_port_decomposition
    _ = (g^[j]) '' D1 ∪ (g^[j]) '' D2 ∪ (g^[j]) '' D3 ∪
        (g^[j]) '' D4 ∪ (g^[j]) '' (g '' F) := by
      simp only [image_union]
    _ = _ := by rw [← iterate_succ_image]

end RauzyN4.R148ActualRecursivePortDecomposition
