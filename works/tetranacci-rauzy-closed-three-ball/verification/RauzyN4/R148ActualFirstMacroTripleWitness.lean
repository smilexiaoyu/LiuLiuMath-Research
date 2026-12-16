import RauzyN4.R148ActualMacroPredecessorNormalization
import RauzyN4.ColouredSingletons
import RauzyN4.CommonPointSemantics
import Mathlib.Tactic

/-!
UNVERIFIED_BY_NATIVE_WORKER

The first literal macro tie has an actual complete three-cell carrier,
not just a nonempty registry query.  Its entire carrier is one transported
point from the original coloured coding bank.  The two additional complete
cell aliases are checked by the true integral affine word formulas.
Whole-contact uniqueness uses all four original colours and the native
singleton theorem, which checks every live infinite-tail successor.
No membership in an open predecessor cut, attachment connectivity, or
local open-side fundamental-group conclusion is asserted here.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualFirstMacroTripleWitness
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine
open R148ActualRecursivePortDecomposition
open R148ActualRecursivePortRootIdentifications
open R148ActualMacroPredecessorNormalization
open Coloured.Common

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

/-- The common complete 13-bit prefix, before any of the three local cuts. -/
def firstTieStem : OriginalStopping.Blocks := [0,0,1,1,1,1,0,0,0]

theorem first_tie_literal_suffixes :
    firstMacroNew0 = firstTieStem ++ [0,1] ∧
    firstMacroNew1 = firstTieStem ++ [0,2] ∧
    firstMacroOld2 = firstTieStem ++ [2] := by decide

theorem first_tie_stem_binary_tape :
    (word firstTieStem).length = 13 ∧
    (word firstTieStem).map Prod.snd =
      [false,false,true,false,true,false,true,false,true,
        false,false,false,false] := by decide

/-- Each occurrence denotes its entire reset cylinder and every admissible
tail, with no selected address or representative cell substituted. -/
def firstTieTriple : Set stablePlane :=
  planeCell firstMacroNew0 ∩
    (planeCell firstMacroNew1 ∩ planeCell firstMacroOld2)

theorem first_tie_triple_literal :
    firstTieTriple =
      planeCell ([0,0,1,1,1,1,0,0,0,0,1] : OriginalStopping.Blocks) ∩
        (planeCell ([0,0,1,1,1,1,0,0,0,0,2] : OriginalStopping.Blocks) ∩
          planeCell ([0,0,1,1,1,1,0,0,0,2] : OriginalStopping.Blocks)) := rfl

theorem first_tie_bank_numerators :
    Coloured.Kernel.witnessNum 23 = ![-2,-2,1,1] ∧
    Coloured.Kernel.witnessNum 15 = ![-2,1,-2,1] ∧
    Coloured.Kernel.witnessNum 91 = ![1,-2,-2,1] := by decide

theorem first_tie_old_new1_shift_certificate :
    (word firstMacroNew1).length = (word firstMacroOld2).length + 1 ∧
    wordShift (word firstMacroNew1) =
      wordShift (word firstMacroOld2) +
        (integerM^[(word firstMacroOld2).length])
          (Coloured.Kernel.carryVector 14) := by decide

theorem first_tie_old_new1_normalized_whole :
    planeCell firstMacroOld2 ∩ planeCell firstMacroNew1 =
      wordHomeomorph (word firstMacroOld2) '' mixedOverlap 14 :=
  normalized_whole_intersection firstMacroOld2 firstMacroNew1 14
    first_tie_old_new1_shift_certificate.1
    first_tie_old_new1_shift_certificate.2

private theorem nonzero_colour_mixed14_empty (i : Coloured.Colour)
    (hi : i ≠ 0) : planePair i 14 0 = ∅ := by
  have hr : 0 < Coloured.Kernel.rank (i,14,0) := by
    fin_cases i <;> first | exact (hi rfl).elim | decide
  unfold planePair
  rw [Coloured.Kernel.pair_empty_of_rank_pos _ hr]
  exact preimage_empty

private theorem zero_colour_mixed14_singleton :
    planePair 0 14 0 = {kernelPoint 23} := by
  have hs : Coloured.Kernel.singletonId 5 =
      ((0,14,0) : Coloured.Kernel.StateId) := by decide
  have hw : Coloured.Kernel.singletonWitness 5 = 23 := by decide
  have hwhole := Coloured.Kernel.pair_singleton 5
  rw [hs, Coloured.Kernel.singletonPoint, hw] at hwhole
  ext x
  change (x : R4) ∈ Coloured.pairSet (Coloured.Kernel.state (0,14,0)) ↔
    x ∈ ({kernelPoint 23} : Set stablePlane)
  rw [hwhole]
  constructor
  · intro hx
    exact mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hx))
  · intro hx
    exact mem_singleton_iff.mpr
      (congrArg Subtype.val (mem_singleton_iff.mp hx))

/-- Exhaustive whole-set classification, rather than a single coding path. -/
theorem first_tie_mixed14_whole_singleton :
    mixedOverlap 14 = {kernelPoint 23} := by
  rw [mixedOverlap_whole_coloured_cover]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases hi0 : i = 0
    · subst i
      rwa [zero_colour_mixed14_singleton] at hi
    · rw [nonzero_colour_mixed14_empty i hi0] at hi
      exact hi.elim
  · intro x hx
    refine mem_iUnion.mpr ⟨0, ?_⟩
    rwa [zero_colour_mixed14_singleton]

/-- The witness is given in the original old cell's entire affine chart. -/
def firstTiePoint : stablePlane :=
  wordHomeomorph (word firstMacroOld2) (kernelPoint 23)

theorem first_tie_point_eq_new0_bank :
    firstTiePoint = wordHomeomorph (word firstMacroNew0) (kernelPoint 15) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word firstMacroOld2)
      (Coloured.Kernel.witnessPoint 23) =
    RauzyN4.affineWord (word firstMacroNew0) (Coloured.Kernel.witnessPoint 15)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  exact congrArg Coloured.Kernel.rationalPoint (by decide)

theorem first_tie_point_eq_new1_bank :
    firstTiePoint = wordHomeomorph (word firstMacroNew1) (kernelPoint 91) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word firstMacroOld2)
      (Coloured.Kernel.witnessPoint 23) =
    RauzyN4.affineWord (word firstMacroNew1) (Coloured.Kernel.witnessPoint 91)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  exact congrArg Coloured.Kernel.rationalPoint (by decide)

/-- All three memberships use the actual complete original infinite codes. -/
theorem first_tie_point_whole_memberships :
    firstTiePoint ∈ planeCell firstMacroNew0 ∧
    firstTiePoint ∈ planeCell firstMacroNew1 ∧
    firstTiePoint ∈ planeCell firstMacroOld2 := by
  refine ⟨?_, ?_, kernelPoint_image_mem firstMacroOld2 23⟩
  · rw [first_tie_point_eq_new0_bank]
    exact kernelPoint_image_mem firstMacroNew0 15
  · rw [first_tie_point_eq_new1_bank]
    exact kernelPoint_image_mem firstMacroNew1 91

theorem first_tie_second_cross_piece_whole_singleton :
    planeCell firstMacroNew1 ∩ planeCell firstMacroOld2 = {firstTiePoint} := by
  calc
    _ = planeCell firstMacroOld2 ∩ planeCell firstMacroNew1 := inter_comm _ _
    _ = wordHomeomorph (word firstMacroOld2) '' mixedOverlap 14 :=
      first_tie_old_new1_normalized_whole
    _ = {firstTiePoint} := by
      rw [first_tie_mixed14_whole_singleton, Set.image_singleton]
      rfl

/-- The entire literal first triple, with every tail and alias retained. -/
theorem first_tie_triple_whole_singleton :
    firstTieTriple = {firstTiePoint} := by
  ext x
  constructor
  · intro hx
    have hpair : x ∈ planeCell firstMacroNew1 ∩ planeCell firstMacroOld2 := hx.2
    rwa [first_tie_second_cross_piece_whole_singleton] at hpair
  · intro hx
    obtain rfl := mem_singleton_iff.mp hx
    exact first_tie_point_whole_memberships

theorem first_tie_triple_nonempty : firstTieTriple.Nonempty :=
  ⟨firstTiePoint, first_tie_point_whole_memberships⟩

theorem first_tie_bank_root4_difference_certificate :
    Coloured.Kernel.witnessNum 23 - (3 : ℤ) • rootAt 4 =
      Coloured.Kernel.witnessNum 15 := by decide

theorem first_tie_bank_point_mem_whole_root4 :
    kernelPoint 23 ∈ planeRoot 4 := by
  change (kernelPoint 23 : R4) ∈ originalTile ∩ translatedTile (rootAt 4)
  refine ⟨kernelPoint_mem_original_tile 23, ?_⟩
  change Coloured.Kernel.witnessPoint 23 - latticeVec (rootAt 4) ∈ originalTile
  have hA : IsA3 (rootAt 4) :=
    (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem 4))).1
  have hp : proj (rootAt 4) = latticeVec (rootAt 4) :=
    P_eq_self (latticeVec_mem hA)
  rw [← hp]
  have he : Coloured.Kernel.witnessPoint 23 - proj (rootAt 4) =
      Coloured.Kernel.witnessPoint 15 := by
    change Coloured.Kernel.rationalPoint (Coloured.Kernel.witnessNum 23) -
        proj (rootAt 4) =
      Coloured.Kernel.rationalPoint (Coloured.Kernel.witnessNum 15)
    rw [← rationalPoint_difference, first_tie_bank_root4_difference_certificate]
  rw [he]
  exact kernelPoint_mem_original_tile 15

def firstTieRootPoint : ↥(rootContact 4) :=
  ⟨(kernelPoint 23 : R4), first_tie_bank_point_mem_whole_root4⟩

theorem first_tie_root_point_plane_value :
    rootPlaneHomeomorph 4 firstTieRootPoint = kernelPoint 23 := by
  apply Subtype.ext
  rfl

/-- The existing whole root4/cross-piece correspondence has the SAME value
at the actual first triple witness, not just the same membership class. -/
theorem first_tie_root4_cross_piece_value :
    (firstMacroCrossPieceRootHomeomorph firstTieRootPoint : stablePlane) =
      firstTiePoint := by
  rw [firstMacroCrossPieceRootHomeomorph_apply, first_tie_root_point_plane_value]
  rfl

theorem first_tie_triple_eq_bank_image :
    firstTieTriple =
      wordHomeomorph (word firstMacroOld2) '' ({kernelPoint 23} : Set stablePlane) := by
  rw [first_tie_triple_whole_singleton, Set.image_singleton]
  rfl

/-- Genuine whole-carrier transport, with the original word map on every
source point.  The source singleton is an actual original bank carrier. -/
def firstTieTripleBankHomeomorph :
    ↥({kernelPoint 23} : Set stablePlane) ≃ₜ ↥firstTieTriple :=
  ((wordHomeomorph (word firstMacroOld2)).image
      ({kernelPoint 23} : Set stablePlane)).trans
    (Homeomorph.setCongr first_tie_triple_eq_bank_image.symm)

theorem firstTieTripleBankHomeomorph_apply
    (x : ↥({kernelPoint 23} : Set stablePlane)) :
    (firstTieTripleBankHomeomorph x : stablePlane) =
      wordHomeomorph (word firstMacroOld2) (x : stablePlane) := rfl

end RauzyN4.R148ActualFirstMacroTripleWitness
