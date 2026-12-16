import RauzyN4.R148ActualSecondMacroCompleteContactAtlas
import RauzyN4.R148ActualRecursivePortDecomposition
import Mathlib.Tactic

/-!
Actual whole-cell tree witnesses.

The fifteen literal Bad2 spanning-tree edges have actual common points in
the three complete original cells named by each edge.  Each point is an
image of a previously certified infinite coloured coding witness.  The
three image values are identified by exact integral affine arithmetic;
no pairwise nonemptiness result or frozen Boolean query is consumed.

This module proves closed triple memberships and closed cross-piece
intersections.  It makes no claim about open-cut retention, all-threshold
macro ownership, a fundamental-group map, or a local-core zero map.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualSecondMacroTreeWitness
open OriginalStopping AffineCylinderInteriors
open R148ActualSecondMacroLiteralCells
open R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroFirstCrossContacts
open R148ActualSecondMacroCompleteContactAtlas
open R148ActualRecursivePortDecomposition

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Actual cell indices, in the frozen Bad2 spanning-tree edge order.
The inner index names one of the THREE whole cells, not a pair component. -/
def secondTreeCells : Fin 15 → Fin 3 → Fin 14 :=
  ![
    ![0,1,2], ![0,2,3], ![0,2,4], ![0,2,6], ![0,2,7],
    ![0,2,8], ![2,3,10], ![2,3,11], ![2,3,5], ![2,3,9],
    ![2,6,13], ![2,9,10], ![2,9,11], ![2,9,13], ![9,12,13]
  ]

/-- A certified original coding-bank tail for EACH prescribed whole cell.
These are not independently chosen pair-contact witnesses: all three
affine images are proved to have the same exact numerator below. -/
def secondTreeBanks : Fin 15 → Fin 3 → Coloured.Kernel.WitnessId :=
  ![
    ![67,91,18], ![67,18,15], ![67,18,91], ![91,15,0], ![91,15,15],
    ![91,15,91], ![67,91,15], ![67,91,91], ![21,26,0], ![67,91,18],
    ![125,67,18], ![67,18,15], ![67,18,91], ![91,15,0], ![125,18,67]
  ]

/-- The common native integral numerator; the real point is its projection
divided by the previously certified denominator three. -/
def secondTreeNumerator : Fin 15 → Z4 :=
  ![
    ![-10223,-5303,-2753,-1427],
    ![-10223,-5303,-2753,-1427],
    ![-10223,-5303,-2753,-1427],
    ![-18839,-9773,-5072,-2630],
    ![-18839,-9773,-5072,-2630],
    ![-18839,-9773,-5072,-2630],
    ![-7904,-4100,-2129,-1103],
    ![-7904,-4100,-2129,-1103],
    ![-39917,-20708,-10745,-5573],
    ![-7904,-4100,-2129,-1103],
    ![-3434,-1781,-926,-479],
    ![-7904,-4100,-2129,-1103],
    ![-7904,-4100,-2129,-1103],
    ![-16520,-8570,-4448,-2306],
    ![-1115,-578,-302,-155]
  ]

/-- Parent and child slots are in the real Fin 2 × Fin 12 whole atlas.
The second coordinate is an old-cell SLOT, not a literal cell index. -/
def secondTreeParent : Fin 15 → Fin 2 × Fin 12 :=
  ![
    (0,0),(0,0),(0,0),(0,0),(0,0),
    (0,0),(0,2),(0,2),(0,2),(0,2),
    (0,5),(0,8),(0,9),(0,11),(1,11)
  ]

def secondTreeChild : Fin 15 → Fin 2 × Fin 12 :=
  ![
    (0,1),(0,2),(0,3),(0,5),(0,6),
    (0,7),(0,8),(0,9),(0,4),(1,2),
    (0,11),(1,8),(1,9),(1,11),(1,10)
  ]

private theorem second_tree_integral_image_certificate
    (e : Fin 15) (k : Fin 3) :
    (Coloured.Kernel.witnessDenominator : ℤ) •
        wordShift (word (secondCutCell (secondTreeCells e k))) +
      (integerM^[(word (secondCutCell (secondTreeCells e k))).length])
        (Coloured.Kernel.witnessNum (secondTreeBanks e k)) =
      secondTreeNumerator e := by
  fin_cases e <;> fin_cases k <;> decide +kernel

/-- An actual point, specified in the first prescribed whole-cell chart. -/
def secondTreePoint (e : Fin 15) : stablePlane :=
  wordHomeomorph (word (secondCutCell (secondTreeCells e 0)))
    (kernelPoint (secondTreeBanks e 0))

/-- The reported native numerator is bound to the actual stable-plane value. -/
theorem second_tree_point_native_coordinates (e : Fin 15) :
    (secondTreePoint e : R4) =
      Coloured.Kernel.rationalPoint (secondTreeNumerator e) := by
  simp only [secondTreePoint, wordHomeomorph_val]
  change RauzyN4.affineWord (word (secondCutCell (secondTreeCells e 0)))
      (Coloured.Kernel.witnessPoint (secondTreeBanks e 0)) = _
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, second_tree_integral_image_certificate]

private theorem second_tree_point_eq_bank_image (e : Fin 15) (k : Fin 3) :
    secondTreePoint e =
      wordHomeomorph (word (secondCutCell (secondTreeCells e k)))
        (kernelPoint (secondTreeBanks e k)) := by
  apply Subtype.ext
  simp only [secondTreePoint, wordHomeomorph_val]
  change RauzyN4.affineWord (word (secondCutCell (secondTreeCells e 0)))
      (Coloured.Kernel.witnessPoint (secondTreeBanks e 0)) =
    RauzyN4.affineWord (word (secondCutCell (secondTreeCells e k)))
      (Coloured.Kernel.witnessPoint (secondTreeBanks e k))
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  exact congrArg Coloured.Kernel.rationalPoint
    ((second_tree_integral_image_certificate e 0).trans
      (second_tree_integral_image_certificate e k).symm)

/-- Every selected original coding-bank tail belongs to its complete cell,
and the SAME point value is retained in all three memberships. -/
theorem second_tree_whole_memberships (e : Fin 15) :
    ∀ k : Fin 3,
      secondTreePoint e ∈ planeCell (secondCutCell (secondTreeCells e k)) := by
  intro k
  rw [second_tree_point_eq_bank_image e k]
  exact kernelPoint_image_mem _ _

/-- An unconditional genuine three-whole-cell witness for every tree edge. -/
theorem second_tree_actual_triple_nonempty (e : Fin 15) :
    ∃ x : stablePlane,
      x ∈ planeCell (secondCutCell (secondTreeCells e 0)) ∧
      x ∈ planeCell (secondCutCell (secondTreeCells e 1)) ∧
      x ∈ planeCell (secondCutCell (secondTreeCells e 2)) :=
  ⟨secondTreePoint e, second_tree_whole_memberships e 0,
    second_tree_whole_memberships e 1, second_tree_whole_memberships e 2⟩

private theorem second_tree_point_parent_child_cells (e : Fin 15) :
    secondTreePoint e ∈ planeCell (secondNewCell (secondTreeParent e).1) ∧
    secondTreePoint e ∈ planeCell (secondOldCell (secondTreeParent e).2) ∧
    secondTreePoint e ∈ planeCell (secondNewCell (secondTreeChild e).1) ∧
    secondTreePoint e ∈ planeCell (secondOldCell (secondTreeChild e).2) := by
  have h0 := second_tree_whole_memberships e 0
  have h1 := second_tree_whole_memberships e 1
  have h2 := second_tree_whole_memberships e 2
  fin_cases e
  · exact ⟨h2,h0,h2,h1⟩
  · exact ⟨h1,h0,h1,h2⟩
  · exact ⟨h1,h0,h1,h2⟩
  · exact ⟨h1,h0,h1,h2⟩
  · exact ⟨h1,h0,h1,h2⟩
  · exact ⟨h1,h0,h1,h2⟩
  · exact ⟨h0,h1,h0,h2⟩
  · exact ⟨h0,h1,h0,h2⟩
  · exact ⟨h0,h1,h0,h2⟩
  · exact ⟨h0,h1,h2,h1⟩
  · exact ⟨h0,h1,h0,h2⟩
  · exact ⟨h0,h2,h1,h2⟩
  · exact ⟨h0,h2,h1,h2⟩
  · exact ⟨h0,h2,h1,h2⟩
  · exact ⟨h0,h2,h0,h1⟩

/-- The actual whole atlas identifications preserve the chosen common point. -/
theorem second_tree_actual_cross_piece_memberships (e : Fin 15) :
    secondTreePoint e ∈
        secondCrossModel (secondTreeParent e).1 (secondTreeParent e).2 ∧
    secondTreePoint e ∈
        secondCrossModel (secondTreeChild e).1 (secondTreeChild e).2 := by
  obtain ⟨hpNew,hpOld,hcNew,hcOld⟩ := second_tree_point_parent_child_cells e
  constructor
  · rw [← second_all_old_whole_contacts]
    exact ⟨hpNew,hpOld⟩
  · rw [← second_all_old_whole_contacts]
    exact ⟨hcNew,hcOld⟩

/-- Fifteen real intersections in the complete Fin 2 × Fin 12 attachment
atlas; no finite graph-connectivity label is used as a geometric premise. -/
theorem second_tree_actual_cross_piece_intersections_nonempty (e : Fin 15) :
    (secondCrossModel (secondTreeParent e).1 (secondTreeParent e).2 ∩
      secondCrossModel (secondTreeChild e).1 (secondTreeChild e).2).Nonempty :=
  ⟨secondTreePoint e, second_tree_actual_cross_piece_memberships e⟩

end RauzyN4.R148ActualSecondMacroTreeWitness
