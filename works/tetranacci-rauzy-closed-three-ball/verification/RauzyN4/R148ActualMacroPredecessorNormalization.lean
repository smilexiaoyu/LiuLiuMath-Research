import RauzyN4.R148ActualRecursivePortRootIdentifications
import RauzyN4.R148CarryCoordinates
import Mathlib.Tactic

/-!
UNVERIFIED_BY_NATIVE_WORKER

Whole-set normalization of genuine complete stopping cells.  The offset is
computed from the actual integer word shifts; it is not supplied by a query
row, an observer, or a representative-address certificate.  The first two
pairs of the first archived macro profile are then bound to entire original
root carriers.  Neither JSON query truth nor any open-cut topology is an
input.  This module does not prove all-predecessor connectedness or a local
open-side fundamental-group statement.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualMacroPredecessorNormalization
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine
open R148ActualRecursivePortRootIdentifications
open Coloured.Common

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

/-- The actual inverse of the integral companion matrix, including its
complete fourth coordinate. -/
def inverseIntegerM (q : Z4) : Z4 := carryNext q false false

@[simp] theorem integerM_inverseIntegerM (q : Z4) :
    integerM (inverseIntegerM q) = q := by
  ext i
  fin_cases i <;> simp [inverseIntegerM, carryNext, integerM, mass] <;> ring

@[simp] theorem inverseIntegerM_integerM (q : Z4) :
    inverseIntegerM (integerM q) = q := by
  ext i
  fin_cases i <;> simp [inverseIntegerM, carryNext, integerM, mass] <;> ring

theorem integerM_iterate_inverse (n : ℕ) (q : Z4) :
    (integerM^[n]) ((inverseIntegerM^[n]) q) = q := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply' inverseIntegerM,
        Function.iterate_succ_apply integerM,
        integerM_inverseIntegerM, ih]

/-- Every pair of words has an actual, uniquely specified native offset.
No claim of contact nonemptiness is implicit in this definition. -/
def normalizedOffset (base other : PairWord) : Z4 :=
  (inverseIntegerM^[base.length]) (wordShift other - wordShift base)

theorem normalizedOffset_spec (base other : PairWord) :
    wordShift other = wordShift base +
      (integerM^[base.length]) (normalizedOffset base other) := by
  rw [normalizedOffset, integerM_iterate_inverse]
  abel

def zeroWord : ℕ → PairWord
  | 0 => []
  | n+1 => (false, false) :: zeroWord n

@[simp] theorem zeroWord_length (n : ℕ) : (zeroWord n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeroWord, List.length_cons, ih]

private theorem integerM_zero_local : integerM (0 : Z4) = 0 := by
  ext i
  fin_cases i <;> simp [integerM, mass]

@[simp] theorem zeroWord_shift (n : ℕ) : wordShift (zeroWord n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [zeroWord, wordShift, ih, digitVector, Bool.false_eq_true,
        if_false, integerM_zero_local, add_zero]

/-- The entire affine map, of any nonnegative relative depth, on the actual
three-dimensional stable plane. -/
def normalFormHomeomorph (n : ℕ) (q : Z4) : stablePlane ≃ₜ stablePlane :=
  (wordHomeomorph (zeroWord n)).trans
    (planeVectorTranslation ⟨proj q, total_P _⟩)

@[simp] theorem normalFormHomeomorph_val (n : ℕ) (q : Z4)
    (x : stablePlane) :
    (normalFormHomeomorph n q x : R4) = proj q + (H^[n]) (x : R4) := by
  change proj q + (wordHomeomorph (zeroWord n) x : R4) = _
  rw [wordHomeomorph_formula, zeroWord_shift, proj_zero, zero_add,
    zeroWord_length]

theorem wordHomeomorph_normal_form (base other : PairWord)
    (hlen : base.length ≤ other.length) (x : stablePlane) :
    wordHomeomorph other x = wordHomeomorph base
      (normalFormHomeomorph (other.length - base.length)
        (normalizedOffset base other) x) := by
  apply Subtype.ext
  rw [wordHomeomorph_formula, wordHomeomorph_formula,
    normalFormHomeomorph_val]
  have hlength : other.length = base.length + (other.length - base.length) := by
    omega
  rw [normalizedOffset_spec base other, proj_add, hlength,
    Function.iterate_add_apply, iterate_add, iterate_proj]
  simp only [Nat.add_sub_cancel_left, add_assoc]

/-- A complete native carrier for a normalized cell, with every original
infinite tail retained. -/
def normalizedCell (base other : OriginalStopping.Blocks) : Set stablePlane :=
  normalFormHomeomorph ((word other).length - (word base).length)
    (normalizedOffset (word base) (word other)) '' planeTranslate 0

theorem planeCell_eq_normalized_image (base other : OriginalStopping.Blocks)
    (hlen : (word base).length ≤ (word other).length) :
    planeCell other = wordHomeomorph (word base) '' normalizedCell base other := by
  rw [planeCell_eq_homeomorph_image other]
  unfold normalizedCell
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨normalFormHomeomorph _ _ y, ⟨y, hy, rfl⟩, ?_⟩
    exact (wordHomeomorph_normal_form _ _ hlen y).symm
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, wordHomeomorph_normal_form _ _ hlen y⟩

private theorem homeomorph_image_inter (e : stablePlane ≃ₜ stablePlane)
    (A B : Set stablePlane) : e '' (A ∩ B) = e '' A ∩ e '' B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy.1, rfl⟩, ⟨y, hy.2, rfl⟩⟩
  · rintro ⟨⟨y, hy, hey⟩, ⟨z, hz, hez⟩⟩
    have hzy : z = y := e.injective (hez.trans hey.symm)
    exact ⟨y, ⟨hy, hzy ▸ hz⟩, hey⟩

/-- Arbitrary real complete cells, normalized by their computed integral
offset.  The only premise is the decidable length comparison. -/
theorem whole_pair_normal_form (base other : OriginalStopping.Blocks)
    (hlen : (word base).length ≤ (word other).length) :
    planeCell base ∩ planeCell other = wordHomeomorph (word base) ''
      (planeTranslate 0 ∩ normalizedCell base other) := by
  rw [planeCell_eq_homeomorph_image base,
    planeCell_eq_normalized_image base other hlen,
    homeomorph_image_inter]

/-- Whole triples use the same normalization map in all three positions;
there is no pairwise-query-to-triple implication. -/
theorem whole_triple_normal_form (base left right : OriginalStopping.Blocks)
    (hl : (word base).length ≤ (word left).length)
    (hr : (word base).length ≤ (word right).length) :
    planeCell base ∩ (planeCell left ∩ planeCell right) =
      wordHomeomorph (word base) ''
        (planeTranslate 0 ∩
          (normalizedCell base left ∩ normalizedCell base right)) := by
  rw [planeCell_eq_homeomorph_image base,
    planeCell_eq_normalized_image base left hl,
    planeCell_eq_normalized_image base right hr,
    homeomorph_image_inter, homeomorph_image_inter]

/-- The already proved append identity applies before any carrier
classification.  This quantifies over every complete stem and suffix. -/
theorem common_prefix_pair (stem left right : OriginalStopping.Blocks) :
    planeCell (stem ++ left) ∩ planeCell (stem ++ right) =
      wordHomeomorph (word stem) '' (planeCell left ∩ planeCell right) := by
  rw [planeCell_append, planeCell_append, homeomorph_image_inter]

theorem common_prefix_triple (stem a b c : OriginalStopping.Blocks) :
    planeCell (stem ++ a) ∩
        (planeCell (stem ++ b) ∩ planeCell (stem ++ c)) =
      wordHomeomorph (word stem) ''
        (planeCell a ∩ (planeCell b ∩ planeCell c)) := by
  rw [planeCell_append, planeCell_append, planeCell_append,
    homeomorph_image_inter, homeomorph_image_inter]

/-! The distinction between a carry coordinate and a physical polynomial
offset is explicit.  These are integral identities, not geometric input. -/

def archivePhysicalOffset (q : Z4) : Z4 :=
  (integerM^[4]) (R148CarryCoordinates.toNative q)

theorem forward_iterate_toNative (n : ℕ) (q : Z4) :
    R148CarryCoordinates.toNative ((R148CarryCoordinates.forward^[n]) q) =
      (integerM^[n]) (R148CarryCoordinates.toNative q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply',
        R148CarryCoordinates.forward_toNative, ih,
        Function.iterate_succ_apply']

theorem first_profile_offset_adapter :
    archivePhysicalOffset ![-1,-1,-1,1] = Coloured.Kernel.carryVector 19 ∧
    archivePhysicalOffset ![0,-2,1,0] = rootAt 4 ∧
    R148CarryCoordinates.toNative ![0,-1,0,0] = rootAt 4 := by
  decide

/-! The first profile's gap-one carrier is a full original root6 image.
The rank certificates discard whole coloured contacts, never point samples. -/

private theorem K3_eq_pair_zero19 :
    Parents.K 3 = Coloured.pairSet (Coloured.Kernel.state (0,19,0)) := by
  have hc : Coloured.Common.Data.config (OccurrenceData.parentId 3) =
      [(0,0),(0,Coloured.Kernel.carryVector 19)] := by decide
  change realize (Coloured.Common.Data.config (OccurrenceData.parentId 3)) = _
  rw [hc]
  ext x
  constructor
  · intro hx
    constructor
    · simpa only [Coloured.Kernel.state, proj_zero, sub_zero] using
        hx.2 (0,0) (by simp)
    · exact hx.2 (0,Coloured.Kernel.carryVector 19) (by simp)
  · intro hx
    refine ⟨originalTile_subset_plane (Coloured.tile_subset 0 hx.1), ?_⟩
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simpa only [Coloured.Kernel.state, proj_zero, sub_zero] using hx.1
    · exact hx.2

theorem K3_eq_whole_root6_image : Parents.K 3 = H '' rootContact 6 := by
  have h := Parents.zeroColourPair_as_coreImage 3 0 (by decide)
  have hroot : coreSet 0 = rootContact 6 := Noncut.baseCore_eq_root 0
  rwa [hroot] at h

private theorem planePair_empty (i : Coloured.Colour)
    (hr : 0 < Coloured.Kernel.rank (i,19,0)) : planePair i 19 0 = ∅ := by
  unfold planePair
  rw [Coloured.Kernel.pair_empty_of_rank_pos _ hr]
  exact preimage_empty

theorem mixedOverlap19_eq_planeParent3 : mixedOverlap 19 = planeParent 3 := by
  rw [mixedOverlap_whole_coloured_cover]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    fin_cases i <;> dsimp only at hi
    · change (x : R4) ∈ Parents.K 3
      rw [K3_eq_pair_zero19]
      exact hi
    · have hi' : x ∈ planePair 1 19 0 := hi
      rw [planePair_empty 1 (by decide)] at hi'
      exact hi'.elim
    · have hi' : x ∈ planePair 2 19 0 := hi
      rw [planePair_empty 2 (by decide)] at hi'
      exact hi'.elim
    · have hi' : x ∈ planePair 3 19 0 := hi
      rw [planePair_empty 3 (by decide)] at hi'
      exact hi'.elim
  · intro hx
    apply mem_iUnion.mpr
    refine ⟨0, ?_⟩
    change (x : R4) ∈ Parents.K 3 at hx
    rw [K3_eq_pair_zero19] at hx
    exact hx

theorem mixedOverlap19_eq_whole_root6_image :
    mixedOverlap 19 = planeBranch 0 '' planeRoot 6 := by
  rw [mixedOverlap19_eq_planeParent3, planeParent, K3_eq_whole_root6_image]
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    let yp : stablePlane :=
      ⟨y, R148AffineRootMemberBoundary.rootContact_subset_plane 6 hy⟩
    refine ⟨yp, hy, ?_⟩
    apply Subtype.ext
    change proj (0 : Z4) + H y = (x : R4)
    simpa only [proj_zero, zero_add] using he
  · rintro ⟨y, hy, he⟩
    refine ⟨(y : R4), hy, ?_⟩
    have he' := congrArg Subtype.val he
    simpa only [planeBranch_val, branchAffine, proj_zero, zero_add] using he'

/-- The actual sibling pair in Bad1, uniformly under every complete stem.
The outside map is the SHORT cell a10, not merely the common parent a. -/
theorem sibling_10_110_whole_root6 (stem : OriginalStopping.Blocks) :
    planeCell (stem ++ [1]) ∩ planeCell (stem ++ [2]) =
      wordHomeomorph (word (stem ++ [1])) ''
        (planeBranch 0 '' planeRoot 6) := by
  have h12 : planeCell ([1] : OriginalStopping.Blocks) ∩ planeCell [2] =
      wordHomeomorph (word [1]) '' mixedOverlap 19 :=
    R148ActualRecursivePortRootIdentifications.normalized_whole_intersection
      [1] [2] 19 (by decide) (by decide)
  rw [common_prefix_pair, h12, mixedOverlap19_eq_whole_root6_image,
    word_append, wordHomeomorph_append_image]

/-! Literal first profile words, retaining the actual binary reset parsing.
No profile query or macro-tree connectivity assertion is imported. -/

def firstMacroPrefix : OriginalStopping.Blocks := [0,0,1,1,1,1,0,0,0,0]
def firstMacroNew0 : OriginalStopping.Blocks := firstMacroPrefix ++ [1]
def firstMacroNew1 : OriginalStopping.Blocks := firstMacroPrefix ++ [2]
def firstMacroOld2 : OriginalStopping.Blocks := [0,0,1,1,1,1,0,0,0,2]

theorem first_macro_binary_tapes :
    (word firstMacroNew0).map Prod.snd =
      [false,false,true,false,true,false,true,false,true,false,
        false,false,false,false,true,false] ∧
    (word firstMacroNew1).map Prod.snd =
      [false,false,true,false,true,false,true,false,true,false,
        false,false,false,false,true,true,false] ∧
    (word firstMacroOld2).map Prod.snd =
      [false,false,true,false,true,false,true,false,true,false,
        false,false,false,true,true,false] := by decide

theorem first_macro_word_lengths :
    (word firstMacroPrefix).length = 14 ∧
    (word firstMacroNew0).length = 16 ∧
    (word firstMacroNew1).length = 17 ∧
    (word firstMacroOld2).length = 16 := by decide

theorem first_macro_internal_pair_whole :
    planeCell firstMacroNew0 ∩ planeCell firstMacroNew1 =
      wordHomeomorph (word firstMacroNew0) ''
        (planeBranch 0 '' planeRoot 6) :=
  sibling_10_110_whole_root6 firstMacroPrefix

theorem first_macro_native_offset_certificates :
    normalizedOffset (word firstMacroNew0) (word firstMacroNew1) =
      archivePhysicalOffset ![-1,-1,-1,1] ∧
    normalizedOffset (word firstMacroOld2) (word firstMacroNew0) =
      archivePhysicalOffset ![0,-2,1,0] := by decide

private theorem normalForm_zero_image_root (r : Fin 12) :
    planeTranslate 0 ∩
      (normalFormHomeomorph 0 (rootAt r) '' planeTranslate 0) = planeRoot r := by
  have hA : IsA3 (rootAt r) :=
    (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem r))).1
  have hp : proj (rootAt r) = latticeVec (rootAt r) :=
    P_eq_self (latticeVec_mem hA)
  ext x
  constructor
  · rintro ⟨hx, y, hy, he⟩
    change (x : R4) ∈ originalTile ∩ translatedTile (rootAt r)
    refine ⟨?_, ?_⟩
    · simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using hx
    · change (x : R4) - latticeVec (rootAt r) ∈ originalTile
      have hev := congrArg Subtype.val he
      rw [normalFormHomeomorph_val] at hev
      change proj (rootAt r) + (y : R4) = (x : R4) at hev
      rw [← hev, hp, add_sub_cancel_left]
      simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using hy
  · intro hx
    change (x : R4) ∈ originalTile ∩ translatedTile (rootAt r) at hx
    refine ⟨?_, ?_⟩
    · simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using hx.1
    let y : stablePlane :=
      ⟨(x : R4) - proj (rootAt r), stable_difference x.property (total_P _)⟩
    refine ⟨y, ?_, ?_⟩
    · change (x : R4) - proj (rootAt r) ∈ translatedTile 0
      rw [translatedTile_zero, hp]
      exact hx.2
    · apply Subtype.ext
      rw [normalFormHomeomorph_val]
      change proj (rootAt r) + ((x : R4) - proj (rootAt r)) = (x : R4)
      abel

/-- The FIRST cross-piece of macro cut0: pairFK [0,2], node
e:0,-1,0,0.  Its complete carrier is a genuine root4 image based at the old
word.  The finite vector identity is checked independently of query truth. -/
theorem first_macro_cross_piece_whole_root4 :
    planeCell firstMacroNew0 ∩ planeCell firstMacroOld2 =
      wordHomeomorph (word firstMacroOld2) '' planeRoot 4 := by
  rw [inter_comm]
  rw [whole_pair_normal_form firstMacroOld2 firstMacroNew0 (by decide)]
  have hgap : (word firstMacroNew0).length - (word firstMacroOld2).length = 0 :=
    by decide
  have hoff : normalizedOffset (word firstMacroOld2) (word firstMacroNew0) =
      rootAt 4 := by decide
  rw [normalizedCell, hgap, hoff, normalForm_zero_image_root]

/-- A genuine whole root-to-cross-piece Homeomorph, with the actual word
map as its forward value.  This is not merely a nonempty contact query. -/
def firstMacroCrossPieceRootHomeomorph :
    ↥(rootContact 4) ≃ₜ ↥(planeCell firstMacroNew0 ∩ planeCell firstMacroOld2) :=
  (rootPlaneHomeomorph 4).trans
    (((wordHomeomorph (word firstMacroOld2)).image (planeRoot 4)).trans
      (Homeomorph.setCongr first_macro_cross_piece_whole_root4.symm))

theorem firstMacroCrossPieceRootHomeomorph_apply (x : ↥(rootContact 4)) :
    (firstMacroCrossPieceRootHomeomorph x : stablePlane) =
      wordHomeomorph (word firstMacroOld2) (rootPlaneHomeomorph 4 x) := rfl

end RauzyN4.R148ActualMacroPredecessorNormalization
