import RauzyN4.R148ActualGoodProfileTreeWitnessData

/-!
Actual complete-cell witnesses.

Each of the 1337 selected good-profile tree ties has ONE actual stable-plane
point in the centre and both actual complete old cells.  Three certified
infinite coding-bank images are identified by exact integer arithmetic.
The finite profile attachment below is a genuine intersection of complete
OriginalStopping.planeCells, not a graph label or a query truth value.

The targeted conclusions are actual memberships, including arbitrary complete
prefix images. IMPORTANT SCOPE: frozen two-point labels are NOT identified
with actual path components. Membership in a whole pair does not establish
membership in an intended labelled component. Neither single-component PC
nor profile attachment PC is proved by this candidate. All-q instances that
are not common-prefix copies still need one simultaneous cut-frame identity
for the complete carrier family, not separate pair homeomorphisms. No actual
all-q predecessor / owner identity or ordinary pi1 / hzero is asserted.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualGoodProfileTreeWitness
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortDecomposition
open R148ActualGoodProfileTreeWitnessData

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- The actual complete centre cell for every one of the 200 literal profiles. -/
def goodProfileNewSupport (p : GoodProfileId) : Set stablePlane :=
  planeCell (goodCompleteCell (goodProfileCentre p))

/-- All listed old WHOLE cells are retained, not just those used in the tree. -/
def goodProfileOldSupport (p : GoodProfileId) : Set stablePlane :=
  ⋃ c ∈ goodProfileOldCells p, planeCell (goodCompleteCell c)

/-- A real finite whole attachment. This is not the all-q predecessor predicate. -/
def goodProfileAttachment (p : GoodProfileId) : Set stablePlane :=
  goodProfileNewSupport p ∩ goodProfileOldSupport p

/-- Slot zero is the centre; the other two slots are the two actual old cells. -/
def goodTreePoint (e : GoodTreeEdgeId) : stablePlane :=
  wordHomeomorph (word (goodCompleteCell (goodTreeCells e 0)))
    (kernelPoint (goodTreeBanks e 0))

theorem good_tree_point_native_coordinates (e : GoodTreeEdgeId) :
    (goodTreePoint e : R4) =
      Coloured.Kernel.rationalPoint (goodTreeNumerator e) := by
  simp only [goodTreePoint, wordHomeomorph_val]
  change RauzyN4.affineWord (word (goodCompleteCell (goodTreeCells e 0)))
      (Coloured.Kernel.witnessPoint (goodTreeBanks e 0)) = _
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, good_tree_integral_image_certificate]

private theorem good_tree_point_eq_bank_image (e : GoodTreeEdgeId) (k : Fin 3) :
    goodTreePoint e =
      wordHomeomorph (word (goodCompleteCell (goodTreeCells e k)))
        (kernelPoint (goodTreeBanks e k)) := by
  apply Subtype.ext
  simp only [goodTreePoint, wordHomeomorph_val]
  change RauzyN4.affineWord (word (goodCompleteCell (goodTreeCells e 0)))
      (Coloured.Kernel.witnessPoint (goodTreeBanks e 0)) =
    RauzyN4.affineWord (word (goodCompleteCell (goodTreeCells e k)))
      (Coloured.Kernel.witnessPoint (goodTreeBanks e k))
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  exact congrArg Coloured.Kernel.rationalPoint
    ((good_tree_integral_image_certificate e 0).trans
      (good_tree_integral_image_certificate e k).symm)

/-- The SAME actual point belongs to all THREE complete cells. -/
theorem good_tree_whole_memberships (e : GoodTreeEdgeId) :
    ∀ k : Fin 3,
      goodTreePoint e ∈ planeCell (goodCompleteCell (goodTreeCells e k)) := by
  intro k
  rw [good_tree_point_eq_bank_image e k]
  exact kernelPoint_image_mem _ _

theorem good_tree_actual_triple_nonempty (e : GoodTreeEdgeId) :
    ∃ x : stablePlane,
      x ∈ planeCell (goodCompleteCell (goodTreeCells e 0)) ∧
      x ∈ planeCell (goodCompleteCell (goodTreeCells e 1)) ∧
      x ∈ planeCell (goodCompleteCell (goodTreeCells e 2)) :=
  ⟨goodTreePoint e, good_tree_whole_memberships e 0,
    good_tree_whole_memberships e 1, good_tree_whole_memberships e 2⟩

/-- The entire literal profile's old carrier is retained in this target. -/
theorem good_tree_point_in_full_profile_attachment (e : GoodTreeEdgeId) :
    goodTreePoint e ∈ goodProfileAttachment (goodTreeProfile e) := by
  obtain ⟨hcentre, hparent, _⟩ := good_tree_profile_bindings e
  change goodTreePoint e ∈ goodProfileNewSupport (goodTreeProfile e) ∧
    goodTreePoint e ∈ goodProfileOldSupport (goodTreeProfile e)
  constructor
  · have h0 := good_tree_whole_memberships e 0
    rw [hcentre] at h0
    exact h0
  · exact mem_iUnion₂.mpr
      ⟨goodTreeCells e 1, hparent, good_tree_whole_memberships e 1⟩

/-- These are actual full pair carriers. No component label is interpreted here. -/
def goodTreeParentPort (e : GoodTreeEdgeId) : Set stablePlane :=
  goodProfileNewSupport (goodTreeProfile e) ∩
    planeCell (goodCompleteCell (goodTreeCells e 1))

def goodTreeChildPort (e : GoodTreeEdgeId) : Set stablePlane :=
  goodProfileNewSupport (goodTreeProfile e) ∩
    planeCell (goodCompleteCell (goodTreeCells e 2))

theorem good_tree_actual_parent_child_port_memberships (e : GoodTreeEdgeId) :
    goodTreePoint e ∈ goodTreeParentPort e ∧
      goodTreePoint e ∈ goodTreeChildPort e := by
  have hcentre := (good_tree_point_in_full_profile_attachment e).1
  exact ⟨⟨hcentre, good_tree_whole_memberships e 1⟩,
    ⟨hcentre, good_tree_whole_memberships e 2⟩⟩

theorem good_tree_actual_parent_child_intersections_nonempty (e : GoodTreeEdgeId) :
    (goodTreeParentPort e ∩ goodTreeChildPort e).Nonempty :=
  ⟨goodTreePoint e, good_tree_actual_parent_child_port_memberships e⟩

/-- Arbitrary complete prefixes preserve the same point in all three cells. -/
def goodTreePointAfterPrefix (stem : OriginalStopping.Blocks) (e : GoodTreeEdgeId) :
    stablePlane := wordHomeomorph (word stem) (goodTreePoint e)

theorem good_tree_after_prefix_whole_memberships
    (stem : OriginalStopping.Blocks) (e : GoodTreeEdgeId) :
    ∀ k : Fin 3, goodTreePointAfterPrefix stem e ∈
      planeCell (stem ++ goodCompleteCell (goodTreeCells e k)) := by
  intro k
  rw [planeCell_append]
  exact ⟨goodTreePoint e, good_tree_whole_memberships e k, rfl⟩

end RauzyN4.R148ActualGoodProfileTreeWitness
