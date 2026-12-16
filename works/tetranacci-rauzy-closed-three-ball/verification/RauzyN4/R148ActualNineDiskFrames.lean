import RauzyN4.R148ActualFirstMacroNineDiskTraces

/-! Whole ambient frame certificates for the nine actual macro disks.
The paired complete-tile neighborhoods are not inferred from the disk
contact identity. Their entire image is proved to lie in the same ten-cell
union. Three unequal-side cases require retaining colour zero only. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualNineDiskFrames
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortRootIdentifications
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroFourContacts
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroNineDiskTraces
open R148ActualRecursiveOpenDiskPorts R148ActualCofinalStoppingCores
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def frameHost : Fin 9 → Fin 10 := ![2,3,4,7,8,6,1,7,8]
def frameSuffix : Fin 9 → PairWord :=
  ![[],[],[],word [0],word [0],word [0],[],[(true,true)],word [1]]
def frameWord (i : Fin 9) : PairWord := word (firstCutCell (frameHost i)) ++ frameSuffix i

theorem two_branch_frame (w v : PairWord) (a b : Z4)
    (hl : v.length = w.length + 1 + 1)
    (hs : wordShift v = (wordShift w + (integerM^[w.length]) a) +
      (integerM^[w.length+1]) b) (z : stablePlane) :
    wordHomeomorph w (planeBranch a (planeBranch b z)) = wordHomeomorph v z := by
  apply Subtype.ext
  rw [wordHomeomorph_formula,wordHomeomorph_formula]
  change macroAffine w.length (wordShift w)
    (branchAffine a (branchAffine b (z:R4))) = macroAffine v.length (wordShift v) (z:R4)
  rw [branch_eq_macro,branch_eq_macro,macroAffine_comp,macroAffine_comp,←hs,←hl]

/-- Equality of maps at EVERY ambient point, not merely on the contact. -/
theorem diskFrame_eq_word (i : Fin 9) (z : stablePlane) :
    diskFrame i z = wordHomeomorph (frameWord i) z := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change wordHomeomorph (word (firstCutCell 7)) (branchFrame 0 z) = _
    rw [branchFrame_apply]
    exact (wordHomeomorph_comp_planeBranch _ _ 0 (by decide) (by decide) z).symm
  · change wordHomeomorph (word (firstCutCell 8)) (branchFrame 0 z) = _
    rw [branchFrame_apply]
    exact (wordHomeomorph_comp_planeBranch _ _ 0 (by decide) (by decide) z).symm
  · change wordHomeomorph (word (firstCutCell 6)) (branchFrame 0 z) = _
    rw [branchFrame_apply]
    exact (wordHomeomorph_comp_planeBranch _ _ 0 (by decide) (by decide) z).symm
  · change wordHomeomorph (word (firstCutCell 7))
      (branchFrame 0 (branchFrame (Coloured.Kernel.carryVector 29) z)) = _
    simp only [branchFrame_apply]
    exact two_branch_frame _ _ 0 (Coloured.Kernel.carryVector 29) (by decide) (by decide) z
  · change wordHomeomorph (word (firstCutCell 7)) (branchFrame intE0 z) = _
    rw [branchFrame_apply]
    exact (wordHomeomorph_comp_planeBranch _ _ intE0 (by decide) (by decide) z).symm
  · change wordHomeomorph (word (firstCutCell 8)) (branchFrame intE0 (branchFrame 0 z)) = _
    simp only [branchFrame_apply]
    exact two_branch_frame _ _ intE0 0 (by decide) (by decide) z

def requiresZero : Fin 9 → Bool := ![false,false,true,false,false,false,true,true,false]
def neighborBlocks : Fin 9 → OriginalStopping.Blocks :=
  ![firstMacroNew0,firstMacroNew1,firstMacroNew1,firstMacroNew0,firstMacroNew0,
    firstMacroNew1,firstCutCell 7 ++ [0,1],firstMacroNew1,firstMacroNew1]

theorem neighbor_length (i : Fin 9) :
    (word (neighborBlocks i)).length = (frameWord i).length +
      (if requiresZero i then 1 else 0) := by fin_cases i <;> decide

theorem neighbor_shift (i : Fin 9) :
    wordShift (word (neighborBlocks i)) = wordShift (frameWord i) +
      (integerM^[(frameWord i).length]) (rootAt (diskRoot i)) := by fin_cases i <;> decide

theorem selected_cell_subset (k : Fin 10) : planeCell (firstCutCell k) ⊆ firstCutUnion := by
  rw [first_cut_union_eq_ten_complete_cells]
  intro x hx
  exact mem_iUnion.mpr ⟨k,hx⟩

theorem neighbor_cell_subset (i : Fin 9) : planeCell (neighborBlocks i) ⊆ firstCutUnion := by
  fin_cases i
  · exact selected_cell_subset 0
  · exact selected_cell_subset 1
  · exact selected_cell_subset 1
  · exact selected_cell_subset 0
  · exact selected_cell_subset 0
  · exact selected_cell_subset 1
  · exact (planeCell_append_subset (firstCutCell 7) [0,1]).trans (selected_cell_subset 7)
  · exact selected_cell_subset 1
  · exact selected_cell_subset 1

/-- An arbitrary binary suffix retains the ORIGINAL no-1111 tile by the
already proved BinaryNormalization theorem. This is a whole-set inclusion. -/
theorem frame_tile_subset (i : Fin 9) :
    wordHomeomorph (frameWord i) '' planeTranslate 0 ⊆ firstCutUnion := by
  rw [frameWord,wordHomeomorph_append_image]
  apply Subset.trans _ (selected_cell_subset (frameHost i))
  rw [planeCell_eq_homeomorph_image]
  apply image_mono
  rw [wordHomeomorph_image_tile]
  exact planeCylinder_subset_tile _

def retainedNeighborhood (i : Fin 9) : Set stablePlane :=
  if requiresZero i then rootZeroNeighbour (diskRoot i)
  else planeTranslate 0 ∪ planeTranslate (rootAt (diskRoot i))

/-- The entire two-sided neighborhood, with the retained zero-colour tail
when required, lies in the SAME original ten complete cells. -/
theorem whole_neighborhood_image_subset (i : Fin 9) :
    diskFrame i '' retainedNeighborhood i ⊆ firstCutUnion := by
  rintro x ⟨y,hy,rfl⟩
  rw [diskFrame_eq_word]
  by_cases hz : requiresZero i = true
  · change y ∈ (if requiresZero i then _ else _) at hy
    rw [if_pos hz] at hy
    rcases hy with hy0 | hyr
    · exact frame_tile_subset i ⟨y,hy0,rfl⟩
    · obtain ⟨z,hzK,hzy⟩ := hyr
      let zp : stablePlane := ⟨z,originalTile_subset_plane hzK⟩
      have hp : y = planeBranch (rootAt (diskRoot i)) zp := by
        apply Subtype.ext
        change (y:R4) = proj (rootAt (diskRoot i)) + H z
        rw [proj_on_a3 (rootAt_a3 (diskRoot i))]
        change H z = (y:R4) - latticeVec (rootAt (diskRoot i)) at hzy
        rw [hzy]
        abel
      rw [hp,←wordHomeomorph_comp_planeBranch (frameWord i) (word (neighborBlocks i))
        (rootAt (diskRoot i)) (by simpa only [hz,ite_true] using neighbor_length i) (neighbor_shift i)]
      apply neighbor_cell_subset i
      rw [planeCell_eq_homeomorph_image]
      refine ⟨zp,?_,rfl⟩
      simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hzK
  · change y ∈ (if requiresZero i then _ else _) at hy
    rw [if_neg hz] at hy
    rcases hy with hy0 | hyr
    · exact frame_tile_subset i ⟨y,hy0,rfl⟩
    · rw [←planeLatticeShift_tile (rootAt_a3 (diskRoot i))] at hyr
      obtain ⟨z,hzK,rfl⟩ := hyr
      rw [←wordHomeomorph_comp_planeLatticeShift (frameWord i) (word (neighborBlocks i))
        (rootAt (diskRoot i)) (by simpa [hz] using neighbor_length i)
        (neighbor_shift i)]
      exact neighbor_cell_subset i ((planeCell_eq_homeomorph_image _).symm ▸ ⟨z,hzK,rfl⟩)

end RauzyN4.R148ActualNineDiskFrames
