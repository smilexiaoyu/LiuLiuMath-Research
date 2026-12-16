import RauzyN4.R148ActualBadMacroFrameBinding
import RauzyN4.R148ActualSmallCorePairGeometry
import RauzyN4.R148ActualRecursivePortDecomposition
import RauzyN4.RootLocalPaths
import RauzyN4.R148ActualFiniteMacroInsertion
import RauzyN4.R148ActualClosedSidesSimplyConnected
import RauzyN4.R148AllStoppingPairModelsLPC
import RauzyN4.R148ActualFullAttachmentDisconnected
import RauzyN4.R148ActualScheduledAttachment
import RauzyN4.R148ActualCutFrameContactAdmissionV2
import RauzyN4.R148WholeCutFrameFinite
import RauzyN4.R148ActualBad2ShortestNewContact
import RauzyN4.R148ActualGoodSymbolicProfileBinding
import RauzyN4.R148ActualHelperOwnerPartition
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import RauzyN4.R148ActualSmallCorePi1Zero
import RauzyN4.R148ActualCofinalCoreFundamentalGroups
import RauzyN4.OriginalInteriorPaths
import RauzyN4.R148OriginalRootCellDisks
import RauzyN4.R148BoundarySphereGluing
import RauzyN4.R148ActualStoppingCellOpenCutPi1Surjection
import RauzyN4.R148ActualStoppingCellOpenCutPathControl
import RauzyN4.ControlledCircleFilling
import RauzyN4.R148ActualFiniteCellPi1Generators
import RauzyN4.R148AllActualOpenPortComponents
import RauzyN4.R148AllThresholdSingleCellPathSegmentation
import RauzyN4.R148ActualSafeStoppingRemainders

/-! All current proof bodies, re-elaborated without imports of their current-round artifacts.
This is an accepted-mainline checkpoint candidate, NOT a proof of AmbientThreeBall. -/

section CompleteSourceUnit0

/-!
UNCOMPILED WORKSPACE CANDIDATE, 2026-10-22. No author Lean/lake/native/lease.

The twelve NONEMPTY whole cross-pairs of the first canonical macro are
proved path connected by exact FQ whole-model identities and actual root/
mixed-carrier geometry.  In particular the two-root entry is consumed as
its entire connected mixed carrier, not replaced by one selected disk.
Each of eleven tree joins uses one actual common world point in THREE
complete cells: its three bank images have exactly equal integer numerators.
This proves the CLOSED attachment only.  The later interior cut can discard
these joins and is already known not preconnected.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualBad1ClosedAttachmentConnectivity

open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroOpenRetention
open R148ActualFirstMacroCompleteContacts R148ActualFirstMacroNineDiskTraces
open R148ActualStoppingPairAdmissionBridge R148ActualSmallCorePairGeometry
open R148ActualRecursivePortDecomposition

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 100000

def firstActivePair : Fin 12 → Fin 2 × Fin 8 :=
  ![(0,0),(0,1),(0,5),(0,6),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7)]

def firstActivePiece (j : Fin 12) : Set stablePlane :=
  wholeCrossModel (firstActivePair j).1 (firstActivePair j).2

private def firstPieceShort : Fin 12 → Fin 10 :=
  ![0,0,7,8,2,1,4,5,6,7,8,9]

private def firstPieceLong : Fin 12 → Fin 10 :=
  ![2,3,0,0,1,3,1,1,1,1,1,1]

private def firstPieceModel : Fin 12 → ModelId :=
  ![.inl 12,.inr 3,.inr 6,.inr 5,.inr 0,.inl 15,.inr 14,.inr 12,.inr 7,.inr 21,.inr 20,.inr 16]

private theorem first_piece_integer_certificate (j : Fin 12) :
    (word (firstCutCell (firstPieceShort j))).length ≤
      (word (firstCutCell (firstPieceLong j))).length ∧
    modelGap (firstPieceModel j) =
      (word (firstCutCell (firstPieceLong j))).length -
        (word (firstCutCell (firstPieceShort j))).length ∧
    normalizedOffset (word (firstCutCell (firstPieceShort j)))
      (word (firstCutCell (firstPieceLong j))) = modelOffset (firstPieceModel j) ∧
    NonexceptionalModel (firstPieceModel j) := by
  unfold NonexceptionalModel
  fin_cases j <;> decide +kernel

private theorem first_active_piece_eq_actual_pair (j : Fin 12) :
    firstActivePiece j =
      planeCell (firstCutCell (firstPieceShort j)) ∩
        planeCell (firstCutCell (firstPieceLong j)) := by
  unfold firstActivePiece
  rw [← all_sixteen_whole_contacts]
  fin_cases j <;>
    simp [firstActivePair, firstPieceShort, firstPieceLong, newIndex, oldIndex,
      Set.inter_comm]

private theorem first_active_piece_isPathConnected (j : Fin 12) :
    IsPathConnected (firstActivePiece j) := by
  obtain ⟨hlen, hgap, hoff, hnonexceptional⟩ := first_piece_integer_certificate j
  rw [first_active_piece_eq_actual_pair,
    whole_pair_eq_model_image (firstCutCell (firstPieceShort j))
      (firstCutCell (firstPieceLong j)) hlen (firstPieceModel j) hgap hoff]
  exact (nonexceptional_model_isPathConnected (firstPieceModel j) hnonexceptional).image
    (wordHomeomorph (word (firstCutCell (firstPieceShort j)))).continuous

private theorem first_closed_attachment_eq_twelve_whole_pieces :
    firstMacroClosedAttachment = ⋃ j : Fin 12, firstActivePiece j := by
  have hclass (n : Fin 2) (k : Fin 8) :
      (∃ j : Fin 12, firstActivePair j = (n, k)) ∨ wholeCrossModel n k = ∅ := by
    fin_cases n <;> fin_cases k
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inl ⟨3, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨4, rfl⟩
    · exact Or.inl ⟨5, rfl⟩
    · exact Or.inl ⟨6, rfl⟩
    · exact Or.inl ⟨7, rfl⟩
    · exact Or.inl ⟨8, rfl⟩
    · exact Or.inl ⟨9, rfl⟩
    · exact Or.inl ⟨10, rfl⟩
    · exact Or.inl ⟨11, rfl⟩
  rw [closed_attachment_all_pairs]
  ext x
  constructor
  · intro hx
    obtain ⟨n, k, hx⟩ := Set.mem_iUnion₂.mp hx
    rcases hclass n k with ⟨j, hj⟩ | hempty
    · refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      change x ∈ wholeCrossModel (firstActivePair j).1 (firstActivePair j).2
      rw [hj]
      exact hx
    · rw [hempty] at hx
      exact hx.elim
  · intro hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion₂.mpr ⟨(firstActivePair j).1, (firstActivePair j).2, hj⟩

def firstClosedTreeCells : Fin 11 → Fin 3 → Fin 10 :=
  ![
    ![0,2,3],
    ![0,2,7],
    ![0,1,2],
    ![0,1,3],
    ![0,1,7],
    ![1,3,4],
    ![1,3,5],
    ![1,4,6],
    ![1,4,8],
    ![1,4,9],
    ![0,1,8]]

def firstClosedTreeBanks : Fin 11 → Fin 3 → Coloured.Kernel.WitnessId :=
  ![
    ![15,0,15],
    ![15,0,44],
    ![15,91,0],
    ![15,91,15],
    ![15,91,44],
    ![67,18,125],
    ![67,18,67],
    ![18,67,18],
    ![18,67,67],
    ![18,67,18],
    ![0,15,21]]

private def firstClosedTreeNumerator : Fin 11 → Z4 :=
  ![
    ![-26753,-13880,-7199,-3737],
    ![-26753,-13880,-7199,-3737],
    ![-26753,-13880,-7199,-3737],
    ![-26753,-13880,-7199,-3737],
    ![-26753,-13880,-7199,-3737],
    ![5260,2728,1417,733],
    ![5260,2728,1417,733],
    ![-3356,-1742,-902,-470],
    ![-3356,-1742,-902,-470],
    ![-3356,-1742,-902,-470],
    ![-35369,-18350,-9518,-4940]]

private def firstClosedTreeParent : Fin 11 → Fin 12 :=
  ![0,0,0,1,2,5,5,6,6,6,10]

private def firstClosedTreeChild : Fin 11 → Fin 12 :=
  ![1,2,4,5,9,6,7,8,10,11,3]

private theorem first_closed_tree_integral_image_certificate
    (e : Fin 11) (k : Fin 3) :
    (Coloured.Kernel.witnessDenominator : ℤ) •
        wordShift (word (firstCutCell (firstClosedTreeCells e k))) +
      (integerM^[(word (firstCutCell (firstClosedTreeCells e k))).length])
        (Coloured.Kernel.witnessNum (firstClosedTreeBanks e k)) =
      firstClosedTreeNumerator e := by
  fin_cases e <;> fin_cases k <;> decide +kernel

def firstClosedTreePoint (e : Fin 11) : stablePlane :=
  wordHomeomorph (word (firstCutCell (firstClosedTreeCells e 0)))
    (kernelPoint (firstClosedTreeBanks e 0))

private theorem first_closed_tree_point_eq_bank_image (e : Fin 11) (k : Fin 3) :
    firstClosedTreePoint e =
      wordHomeomorph (word (firstCutCell (firstClosedTreeCells e k)))
        (kernelPoint (firstClosedTreeBanks e k)) := by
  apply Subtype.ext
  simp only [firstClosedTreePoint, wordHomeomorph_val]
  change RauzyN4.affineWord (word (firstCutCell (firstClosedTreeCells e 0)))
      (Coloured.Kernel.witnessPoint (firstClosedTreeBanks e 0)) =
    RauzyN4.affineWord (word (firstCutCell (firstClosedTreeCells e k)))
      (Coloured.Kernel.witnessPoint (firstClosedTreeBanks e k))
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  exact congrArg Coloured.Kernel.rationalPoint
    ((first_closed_tree_integral_image_certificate e 0).trans
      (first_closed_tree_integral_image_certificate e k).symm)

/-- The SAME genuine world point lies in each prescribed whole cell. -/
theorem first_closed_tree_whole_memberships (e : Fin 11) :
    ∀ k : Fin 3, firstClosedTreePoint e ∈
      planeCell (firstCutCell (firstClosedTreeCells e k)) := by
  intro k
  rw [first_closed_tree_point_eq_bank_image e k]
  exact kernelPoint_image_mem _ _

private theorem first_closed_tree_cross_piece_memberships (e : Fin 11) :
    firstClosedTreePoint e ∈ firstActivePiece (firstClosedTreeParent e) ∧
      firstClosedTreePoint e ∈ firstActivePiece (firstClosedTreeChild e) := by
  have h0 := first_closed_tree_whole_memberships e 0
  have h1 := first_closed_tree_whole_memberships e 1
  have h2 := first_closed_tree_whole_memberships e 2
  unfold firstActivePiece
  rw [← all_sixteen_whole_contacts, ← all_sixteen_whole_contacts]
  fin_cases e
  · exact ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩
  · exact ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩
  · exact ⟨⟨h0, h2⟩, ⟨h1, h2⟩⟩
  · exact ⟨⟨h0, h2⟩, ⟨h1, h2⟩⟩
  · exact ⟨⟨h0, h2⟩, ⟨h1, h2⟩⟩
  · exact ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩
  · exact ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩
  · exact ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩
  · exact ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩
  · exact ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩
  · exact ⟨⟨h1, h2⟩, ⟨h0, h2⟩⟩

private theorem first_closed_tree_intersection_nonempty (e : Fin 11) :
    (firstActivePiece (firstClosedTreeParent e) ∩
      firstActivePiece (firstClosedTreeChild e)).Nonempty :=
  ⟨firstClosedTreePoint e, first_closed_tree_cross_piece_memberships e⟩

/-- Assemble the SAME twelve complete pieces through the certified tree.
The family is kept abstract here to avoid repeatedly unfolding its geometry. -/
private theorem twelve_piece_tree_pathConnected {X : Type*} [TopologicalSpace X]
    (A : Fin 12 → Set X) (hA : ∀ i, IsPathConnected (A i))
    (hj : ∀ e : Fin 11,
      (A (firstClosedTreeParent e) ∩ A (firstClosedTreeChild e)).Nonempty) :
    IsPathConnected (⋃ i : Fin 12, A i) := by
  obtain ⟨a, ha⟩ := (hA 0).nonempty
  let U : Set X := ⋃ i : Fin 12, A i
  have step (i j : Fin 12) (hi : ∀ x ∈ A i, JoinedIn U a x)
      (hij : (A i ∩ A j).Nonempty) : ∀ x ∈ A j, JoinedIn U a x := by
    obtain ⟨z, hzi, hzj⟩ := hij
    intro x hx
    exact (hi z hzi).trans ((hA j).joinedIn z hzj x hx |>.mono
      (Set.subset_iUnion A j))
  have h0 : ∀ x ∈ A 0, JoinedIn U a x := by
    intro x hx
    exact ((hA 0).joinedIn a ha x hx).mono (Set.subset_iUnion A 0)
  have h1 := step 0 1 h0 (hj 0)
  have h2 := step 0 2 h0 (hj 1)
  have h4 := step 0 4 h0 (hj 2)
  have h5 := step 1 5 h1 (hj 3)
  have h9 := step 2 9 h2 (hj 4)
  have h6 := step 5 6 h5 (hj 5)
  have h7 := step 5 7 h5 (hj 6)
  have h8 := step 6 8 h6 (hj 7)
  have h10 := step 6 10 h6 (hj 8)
  have h11 := step 6 11 h6 (hj 9)
  have h3 := step 10 3 h10 (hj 10)
  refine ⟨a, Set.mem_iUnion.mpr ⟨0, ha⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  fin_cases i
  · exact h0 x hi
  · exact h1 x hi
  · exact h2 x hi
  · exact h3 x hi
  · exact h4 x hi
  · exact h5 x hi
  · exact h6 x hi
  · exact h7 x hi
  · exact h8 x hi
  · exact h9 x hi
  · exact h10 x hi
  · exact h11 x hi

/-- Complete original closed attachment; no open-cut conclusion is asserted. -/
theorem first_closed_attachment_isPathConnected :
    IsPathConnected firstMacroClosedAttachment := by
  rw [first_closed_attachment_eq_twelve_whole_pieces]
  exact twelve_piece_tree_pathConnected firstActivePiece
    first_active_piece_isPathConnected first_closed_tree_intersection_nonempty

end RauzyN4.R148ActualBad1ClosedAttachmentConnectivity
end
end CompleteSourceUnit0


/-! Combined checking of eight existing mainline candidate bodies. -/

section CompilationUnit0

/-!
UNCOMPILED WORKSPACE CANDIDATE, 2026-10-22. No author Lean/lake/native/lease.

Concrete SC/LPC of both canonical helper supports and PC of both COMPLETE
old/support intersections.  Bad2 reuses the already accepted full atlas/tree
and supportSC. Bad1 uses the true whole root6 seam and the actual finite macro
insertion theorem to join two actual SC stopping cells.  There are no caller
topology, finite-classification, archived-Boolean or representative premises.

The known first OPEN attachment remains not preconnected.  A final public
scope pin preserves that exact refutation after canonical frame binding.
No open-cut PC, local pi1 zero, all-q PC, or closed-ball result is asserted.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualCanonicalBadMacroGeometry

open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingLayerHit R148ActualCofinalStoppingCores
open R148ActualMacroPredecessorNormalization R148WholeCutFrameFinite
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroNineDiskTraces
open R148ActualRecursivePortRootIdentifications
open R148ActualClosedSidesSimplyConnected R148ActualFiniteMacroInsertion
open R148ActualBadMacroFrameBinding R148ActualBad1ClosedAttachmentConnectivity
open R148ActualSecondMacroLiteralCells R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroPredecessorFiltering R148ActualSecondMacroAttachmentConnectivity
open R148ActualSecondMacroSupportCoreZero

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem child_frameCarrier_eq_planeCell (c : Coloured.Colour) :
    frameCarrier (childCutFrame c.val) = planeCell [c] := by
  have he : normalFormHomeomorph (c.val + 1) (wordShift (returnWord c.val)) =
      wordHomeomorph (word [c]) := by
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    rw [normalFormHomeomorph_val, R148ActualRecursivePortAffine.wordHomeomorph_formula]
    simp only [word, List.append_nil, returnWord_length]
  rw [planeCell_eq_homeomorph_image]
  exact congrArg (fun e : stablePlane ≃ₜ stablePlane => e '' planeTranslate 0) he

private theorem bad1_support_eq_two_actual_siblings :
    frameUnion bad1NewFrames = planeCell ([1] : Blocks) ∪ planeCell [2] := by
  have h1 : frameCarrier (childCutFrame 1) = planeCell ([1] : Blocks) :=
    child_frameCarrier_eq_planeCell 1
  have h2 : frameCarrier (childCutFrame 2) = planeCell ([2] : Blocks) :=
    child_frameCarrier_eq_planeCell 2
  ext x
  simp [frameUnion, bad1NewFrames, h1, h2]

private theorem selectedLayer_singleton (b : Blocks) :
    selectedLayer {b} = planeCell b := by
  ext x
  simp [selectedLayer]

private theorem one_sibling_stopsAt_one (c : Coloured.Colour) :
    StopsAt 1 [c] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [word, List.append_nil, returnWord_length]
    omega
  · simp
  · intro _
    simp [word]

private theorem actual_bad1_whole_seam_isPathConnected :
    IsPathConnected (planeCell ([1] : Blocks) ∩ planeCell [2]) := by
  have hroot : IsPathConnected (planeRoot 6) :=
    (rootContact_isPathConnected 6).preimage_coe
      (R148AffineRootMemberBoundary.rootContact_subset_plane 6)
  have hbranch : Continuous (planeBranch (0 : Z4)) := by
    unfold planeBranch branchAffine
    exact (continuous_const.add (continuous_H.comp continuous_subtype_val)).subtype_mk _
  have hsibling := sibling_10_110_whole_root6 ([] : Blocks)
  simp only [List.nil_append] at hsibling
  rw [hsibling]
  exact (hroot.image hbranch).image (wordHomeomorph (word ([1] : Blocks))).continuous

/-- The canonical Bad1 support is SC as the union of two genuine complete
stopping cells along their entire actual root6 seam.  No NDR or SC premise
is supplied by the caller. -/
theorem canonical_bad1_support_simplyConnectedSpace :
    SimplyConnectedSpace ↥(frameUnion bad1NewFrames) := by
  let S : Finset Blocks := {([1] : Blocks)}
  let T : Finset Blocks := {([2] : Blocks)}
  have hS : ∀ b ∈ S, StopsAt 1 b := by
    intro b hb
    have he : b = ([1] : Blocks) := Finset.mem_singleton.mp hb
    subst b
    exact one_sibling_stopsAt_one 1
  have hT : ∀ b ∈ T, StopsAt 1 b := by
    intro b hb
    have he : b = ([2] : Blocks) := Finset.mem_singleton.mp hb
    subst b
    exact one_sibling_stopsAt_one 2
  have hOld : SimplyConnectedSpace ↥(selectedLayer S) := by
    rw [show selectedLayer S = planeCell ([1] : Blocks) from selectedLayer_singleton [1]]
    exact originalStoppingCell_simplyConnectedSpace [1]
  have hNew : SimplyConnectedSpace ↥(selectedLayer T) := by
    rw [show selectedLayer T = planeCell ([2] : Blocks) from selectedLayer_singleton [2]]
    exact originalStoppingCell_simplyConnectedSpace [2]
  have hJ : IsPathConnected (selectedLayer S ∩ selectedLayer T) := by
    change IsPathConnected (selectedLayer {([1] : Blocks)} ∩ selectedLayer {([2] : Blocks)})
    rw [selectedLayer_singleton, selectedLayer_singleton]
    exact actual_bad1_whole_seam_isPathConnected
  have h := actual_finite_macro_union_simplyConnectedSpace 1 S T hS hT hOld hNew hJ
  change SimplyConnectedSpace
    ↥(selectedLayer {([1] : Blocks)} ∪ selectedLayer {([2] : Blocks)}) at h
  rw [selectedLayer_singleton, selectedLayer_singleton] at h
  rwa [bad1_support_eq_two_actual_siblings]

private def bad2SupportHomeomorph :
    ↥(frameUnion bad2NewFrames) ≃ₜ ↥secondNewSupport :=
  ((wordHomeomorph (word secondCanonicalPrefix)).image (frameUnion bad2NewFrames)).trans
    (Homeomorph.setCongr bad2_new_whole_image)

/-- Bad2's canonical two-cell support is exactly the accepted actual second
support, so its SC is transported through the exact whole-frame map. -/
theorem canonical_bad2_support_simplyConnectedSpace :
    SimplyConnectedSpace ↥(frameUnion bad2NewFrames) := by
  letI : SimplyConnectedSpace ↥secondNewSupport := second_new_support_simplyConnectedSpace
  exact bad2SupportHomeomorph.toHomotopyEquiv.simplyConnectedSpace

private theorem finite_compact_union_locallyPathConnected
    {X : Type*} {ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    (C : ι → Set X) (hc : ∀ i, IsCompact (C i))
    (hl : ∀ i, LocallyPathConnectedSpace ↥(C i)) :
    LocallyPathConnectedSpace ↥(⋃ i, C i) := by
  classical
  letI : ∀ i, CompactSpace ↥(C i) := fun i => isCompact_iff_compactSpace.mp (hc i)
  letI : ∀ i, LocallyPathConnectedSpace ↥(C i) := hl
  let f : (Σ i, ↥(C i)) → ↥(⋃ i, C i) :=
    fun z => ⟨z.2.val, mem_iUnion.mpr ⟨z.1, z.2.property⟩⟩
  have hv : Continuous (fun z : Σ i, ↥(C i) => z.2.val) :=
    continuous_sigma fun _ => continuous_subtype_val
  have hf : Continuous f := hv.subtype_mk _
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact ⟨⟨i, ⟨x.val, hi⟩⟩, rfl⟩
  exact (Topology.IsQuotientMap.of_surjective_continuous hs hf).locallyPathConnectedSpace

private theorem stopping_cell_locallyPathConnected
    {q : ℕ} (b : Blocks) (hb : StopsAt q b) :
    LocallyPathConnectedSpace ↥(planeCell b) := by
  have h := (R148AllStoppingPairModelsLPC.actual_stopping_pair_compact_locallyPathConnected
    q b b hb hb).2
  change LocallyPathConnectedSpace ↥(planeCell b ∩ planeCell b) at h
  rw [Set.inter_self] at h
  exact h

/-- LPC of the entire first helper support follows from the quotient of
its two compact actual LPC cells; no intersection hypothesis is required. -/
theorem canonical_bad1_support_locallyPathConnectedSpace :
    LocallyPathConnectedSpace ↥(frameUnion bad1NewFrames) := by
  let C : Fin 2 → Set stablePlane :=
    ![planeCell ([1] : Blocks), planeCell ([2] : Blocks)]
  have hC : LocallyPathConnectedSpace ↥(⋃ i : Fin 2, C i) := by
    apply finite_compact_union_locallyPathConnected C
    · intro i
      fin_cases i
      · exact whole_planeCell_isCompact [1]
      · exact whole_planeCell_isCompact [2]
    · intro i
      fin_cases i
      · exact stopping_cell_locallyPathConnected [1] (one_sibling_stopsAt_one 1)
      · exact stopping_cell_locallyPathConnected [2] (one_sibling_stopsAt_one 2)
  have he : (⋃ i : Fin 2, C i) = planeCell ([1] : Blocks) ∪ planeCell [2] := by
    ext x
    simp [C, Fin.exists_fin_succ]
  rw [he] at hC
  rwa [bad1_support_eq_two_actual_siblings]

/-- LPC of the entire second helper support, transported from its two
complete compact actual stopping cells. -/
theorem canonical_bad2_support_locallyPathConnectedSpace :
    LocallyPathConnectedSpace ↥(frameUnion bad2NewFrames) := by
  have hLiteral : LocallyPathConnectedSpace ↥secondNewSupport := by
    rw [second_new_support_eq_two_whole_cells]
    apply finite_compact_union_locallyPathConnected
    · intro i
      exact whole_planeCell_isCompact (secondNewCell i)
    · intro i
      exact stopping_cell_locallyPathConnected (secondNewCell i)
        (second_cut_cells_stopsAt_fifteen (secondNewIndex i))
  letI : LocallyPathConnectedSpace ↥secondNewSupport := hLiteral
  exact bad2SupportHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace

/-- PC of Bad1's COMPLETE canonical old/support intersection, with all
eight old sources and both new whole cells.  This is a closed-set theorem. -/
theorem canonical_bad1_complete_attachment_isPathConnected :
    IsPathConnected (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames) := by
  have h := first_closed_attachment_isPathConnected
  rw [← bad1_attachment_whole_image] at h
  have h' := h.image (wordHomeomorph (word firstMacroPrefix)).symm.continuous
  simpa [Set.image_image, Function.comp_def] using h'

/-- PC of Bad2's COMPLETE canonical old/support intersection.  The proof
reuses the accepted sixteen whole pieces and true fifteen-edge world tree. -/
theorem canonical_bad2_complete_attachment_isPathConnected :
    IsPathConnected (frameUnion bad2OldFrames ∩ frameUnion bad2NewFrames) := by
  have h := actual_second_predecessor_attachment_isPathConnected
  rw [actual_full_predecessor_attachment_eq_twelve_old,
    ← bad2_attachment_whole_image] at h
  have h' := h.image (wordHomeomorph (word secondCanonicalPrefix)).symm.continuous
  simpa [Set.image_image, Function.comp_def] using h'

/-- The accepted historical open-cut counterexample is preserved exactly.
Closed attachment PC does NOT remove the isolated open disk trace. -/
theorem canonical_bad1_further_open_cut_not_preconnected :
    ¬ IsPreconnected
      ((wordHomeomorph (word firstMacroPrefix) ''
        (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames)) ∩ firstMacroU0) := by
  rw [bad1_open_attachment_exact_cut]
  exact R148ActualFullAttachmentDisconnected.full_attachment_not_preconnected

end RauzyN4.R148ActualCanonicalBadMacroGeometry
end
end CompilationUnit0

section CompilationUnit1

/-!
  Actual all-history Bad1 owner support and complete scheduled attachment.

  Both new siblings and every actual old source remain whole.  The ordinary
  cutoff for contacts with either sibling is the requester p++[1].  Every
  genuine contact is placed in the full GI census and admitted by the actual
  integer contact bridge.  Conversely every finite endpoint is realized as
  an actual ordinary predecessor at that same requester cutoff.

  Only p and its actual fold2355 are caller inputs.  No owner, helper,
  contact classifier, source-seed predicate or geometry premise is supplied.
  No q lower bound is required for this actual Bad1 binding.

  Static Lean 4.33.1 candidate. Lean/lake/native/audit/lease NOT RUN.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualBad1OwnerFrameBinding

open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine hiding Blocks
open R148ActualMacroPredecessorNormalization
open R148GIOrderedHistoryData R148OrderedContextStep R148EqualityTailData
open R148ActualHelperOwnerPartition R148ActualScheduledAttachment
open R148ActualOrderedEndpointWholeCell R148ActualAllQPredecessorCutAtlas
open R148WholeCutFrameFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem append_singleton_eq_iff
    {p r : Blocks} {c d : Coloured.Colour} :
    p ++ [c] = r ++ [d] ↔ p = r ∧ c = d := by
  constructor
  · intro h
    have hpr : p = r := by
      simpa using congrArg List.dropLast h
    subst r
    exact ⟨rfl, by simpa using List.append_cancel_left h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem bad1_request_target
    {q : ℕ} {p h : Blocks} (hreq : RauzyN4.R148ActualHelperOwnerPartition.H q (p ++ [1]) h) :
    h = p ++ [2] := by
  rcases hreq with h1 | h2
  · obtain ⟨r, _, _, hz, hh⟩ := h1
    have hpr : p = r := (append_singleton_eq_iff.mp hz).1
    subst r
    exact hh
  · obtain ⟨r, b, _, _, _, hz, _⟩ := h2
    have hc : (1 : Coloured.Colour) = 0 := (append_singleton_eq_iff.mp hz).2
    exact ((by decide : (1 : Coloured.Colour) ≠ 0) hc).elim

private theorem bad1_owned_cell_eq_two_cells
    (p : Blocks) (hfold : actualL1 p = (2355 : Fin 3270)) :
    ownedCell (word p).length (p ++ [1]) =
      planeCell (p ++ [1]) ∪ planeCell (p ++ [2]) := by
  have hreq : RauzyN4.R148ActualHelperOwnerPartition.H (word p).length (p ++ [1]) (p ++ [2]) :=
    Or.inl (actual_bad1_rule p hfold)
  have hw : Active (word p).length (p ++ [1]) := actual_helper_source_active hreq
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    rcases hv.2 with hself | hrequest
    · exact Or.inl (by simpa only [hself] using hxv)
    · exact Or.inr (by simpa only [bad1_request_target hrequest] using hxv)
  · rintro (hx | hx)
    · exact Set.mem_iUnion₂.mpr ⟨p ++ [1], ⟨hw, Or.inl rfl⟩, hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨p ++ [2], ⟨hw, Or.inr hreq⟩, hx⟩

private theorem child_frameCarrier_eq_planeCell (c : Coloured.Colour) :
    frameCarrier (childCutFrame c.val) = planeCell [c] := by
  have he : normalFormHomeomorph (c.val + 1) (wordShift (returnWord c.val)) =
      wordHomeomorph (word [c]) := by
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    rw [normalFormHomeomorph_val, R148ActualRecursivePortAffine.wordHomeomorph_formula]
    simp only [word, List.append_nil, returnWord_length]
  rw [planeCell_eq_homeomorph_image]
  exact congrArg (fun e : stablePlane ≃ₜ stablePlane => e '' planeTranslate 0) he

private theorem bad1_new_frames_eq_two_cells :
    frameUnion bad1NewFrames = planeCell ([1] : Blocks) ∪ planeCell [2] := by
  have h1 : frameCarrier (childCutFrame 1) = planeCell ([1] : Blocks) :=
    child_frameCarrier_eq_planeCell 1
  have h2 : frameCarrier (childCutFrame 2) = planeCell ([2] : Blocks) :=
    child_frameCarrier_eq_planeCell 2
  ext x
  simp [frameUnion, bad1NewFrames, h1, h2]

private theorem bad1_new_union_image (p : Blocks) :
    planeCell (p ++ [1]) ∪ planeCell (p ++ [2]) =
      wordHomeomorph (word p) '' frameUnion bad1NewFrames := by
  rw [bad1_new_frames_eq_two_cells, Set.image_union,
    ← planeCell_append p [1], ← planeCell_append p [2]]

private theorem bad1_actual_contact_has_old_frame
    (p : Blocks) (hfold : actualL1 p = (2355 : Fin 3270))
    (c : Coloured.Colour) (hc : childCutFrame c.val ∈ bad1NewFrames)
    (b : Blocks) (hb : actualOrdinaryPredecessor p 1 b)
    (hcontact : (planeCell (p ++ [c]) ∩ planeCell b).Nonempty) :
    ∃ t : R148GIOrderedHistoryData.OrderedTriple, ∃ n : ℕ,
      ActualEndpointCompleteCell p t n b ∧ endpointCutFrame t n ∈ bad1OldFrames := by
  obtain ⟨t, ht, n, hn, hcell⟩ :=
    actual_child_whole_contact_has_ordered_endpoint p c b hb.1 hcontact
  have htRow : t ∈ orderedContextFinset (2355 : Fin 3270) := by
    change t ∈ orderedContextFinset (actualL1 p) at ht
    simpa only [hfold] using ht
  have hpred : R148WholeCutFrameFinite.endpointOrdinaryPredecessor t 1 n :=
    (hcell.predecessor 1).mp hb
  have hframe : contactRelevant (childCutFrame c.val) (endpointCutFrame t n) :=
    R148ActualCutFrameContactAdmissionV2.contactRelevant_of_actual_endpoint
      p c t n b hcell hcontact
  have hn4 : n < 4 := by omega
  let k : Fin 4 := ⟨n, hn4⟩
  refine ⟨t, n, hcell, ?_⟩
  unfold bad1OldFrames ordinaryFramesAt
  apply Finset.mem_image.mpr
  refine ⟨(t, k), ?_, rfl⟩
  apply Finset.mem_filter.mpr
  exact ⟨(mem_endpointCompletions (2355 : Fin 3270) t k).mpr ⟨htRow, hn⟩,
    hpred, ⟨childCutFrame c.val, hc, hframe⟩⟩

private theorem bad1_two_cell_ordinary_attachment_image
    (p : Blocks) (hfold : actualL1 p = (2355 : Fin 3270)) :
    (planeCell (p ++ [1]) ∪ planeCell (p ++ [2])) ∩
        actualOrdinaryPredecessorUnion p 1 =
      wordHomeomorph (word p) ''
        (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames) := by
  ext x
  constructor
  · rintro ⟨hxNew, hxOld⟩
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hxOld
    change actualOrdinaryPredecessor p 1 b at hb
    have hchild : ∃ c : Coloured.Colour,
        childCutFrame c.val ∈ bad1NewFrames ∧ x ∈ planeCell (p ++ [c]) := by
      rcases hxNew with hx | hx
      · exact ⟨1, by decide +kernel, hx⟩
      · exact ⟨2, by decide +kernel, hx⟩
    obtain ⟨c, hc, hxc⟩ := hchild
    obtain ⟨t, n, hcell, hf⟩ :=
      bad1_actual_contact_has_old_frame p hfold c hc b hb ⟨x, hxc, hxb⟩
    obtain ⟨y, hyNew, hxy⟩ := bad1_new_union_image p ▸ hxNew
    obtain ⟨z, hzOld, hxz⟩ := hcell.whole ▸ hxb
    have hzy : z = y := (wordHomeomorph (word p)).injective
      (hxz.trans hxy.symm)
    have hyOld : y ∈ frameCarrier (endpointCutFrame t n) := by
      change y ∈ endpointCutCarrier t n
      exact hzy ▸ hzOld
    exact ⟨y, ⟨⟨endpointCutFrame t n, hf, hyOld⟩, hyNew⟩, hxy⟩
  · rintro ⟨y, ⟨hyOld, hyNew⟩, rfl⟩
    obtain ⟨f, hf, hyf⟩ := hyOld
    unfold bad1OldFrames ordinaryFramesAt at hf
    obtain ⟨⟨t, n⟩, hfilter, hframe⟩ := Finset.mem_image.mp hf
    obtain ⟨hcompletion, hpred, _⟩ := Finset.mem_filter.mp hfilter
    obtain ⟨ht, hn⟩ := (mem_endpointCompletions (2355 : Fin 3270) t n).mp hcompletion
    have htActual : t ∈ actualOrderedRow p := by
      change t ∈ orderedContextFinset (actualL1 p)
      rw [hfold]
      exact ht
    obtain ⟨b, hcell, _⟩ := ordered_endpoint_complete_cell_existsUnique p t htActual n.val hn
    have hb : actualOrdinaryPredecessor p 1 b := (hcell.predecessor 1).mpr hpred
    refine ⟨?_, Set.mem_iUnion₂.mpr ⟨b, hb, ?_⟩⟩
    · rw [bad1_new_union_image p]
      exact ⟨y, hyNew, rfl⟩
    · rw [hcell.whole]
      refine ⟨y, ?_, rfl⟩
      change y ∈ frameCarrier (endpointCutFrame t n.val)
      rw [hframe]
      exact hyf

/-- A real Bad1 request automatically has exactly the complete canonical
two-cell whole support, under its actual complete-parent chart. -/
theorem actual_bad1_owned_support_whole_image
    (p : Blocks) (hfold : actualL1 p = (2355 : Fin 3270)) :
    ownedCell (word p).length (p ++ [1]) =
      wordHomeomorph (word p) '' frameUnion bad1NewFrames := by
  exact (bad1_owned_cell_eq_two_cells p hfold).trans (bad1_new_union_image p)

/-- The full actual scheduled attachment at every real Bad1 requester is
exactly the complete canonical eight-old/two-new attachment. -/
theorem actual_bad1_scheduled_whole_attachment_image
    (p : Blocks) (hfold : actualL1 p = (2355 : Fin 3270)) :
    ownedCell (word p).length (p ++ [1]) ∩
        actualScheduledPredecessorUnion (word p).length (p ++ [1]) =
      wordHomeomorph (word p) ''
        (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames) := by
  have hreq : RauzyN4.R148ActualHelperOwnerPartition.H (word p).length (p ++ [1]) (p ++ [2]) :=
    Or.inl (actual_bad1_rule p hfold)
  have hw : Active (word p).length (p ++ [1]) := actual_helper_source_active hreq
  rw [actual_scheduled_whole_support_attachment_eq_ordinary hw,
    bad1_owned_cell_eq_two_cells p hfold]
  exact bad1_two_cell_ordinary_attachment_image p hfold

end RauzyN4.R148ActualBad1OwnerFrameBinding
end
end CompilationUnit1

section CompilationUnit2

/-!
UNCOMPILED WORKSPACE CANDIDATE. No author Lean/lake/native/audit/lease.

For EVERY actual complete p with fold2472 and EVERY genuine GO helper b,
the active owner p++[0] has exactly the canonical two whole new frames, and
its entire scheduled attachment has exactly the canonical twelve old frames.
The caller supplies only the real GO record, not a geometric classifier.

All earlier primitive-new cells have shortest length q+1. The trigger's
complete actual GI row excludes every earlier non-seed contact; the helper's
accepted shortest-contact classification excludes those cells as well.
Thus the full ordinary predecessor domain reduces, on the whole two-cell
support, to the entire source-seed union. Both seed families are realized by
GQ and rebased to the SAME p chart using hb.nativeParentFrame and sameLength.
No representative context or unique point-address assumption is used.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualBad2OwnerFrameBinding

open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open R148ActualStoppingSourceSeed R148ActualOriginalPredecessorOrder
open R148ActualHelperOwnerPartition R148ActualScheduledAttachment
open R148ActualBad2HelperRealization R148ActualBad2ShortestNewContact
open R148ActualMacroPredecessorNormalization R148CarryCoordinates
open R148EqualityTailData R148GIOrderedHistoryData R148OrderedContextStep
open R148ActualOrderedEndpointWholeCell R148ActualAllQPredecessorCutAtlas
open R148WholeCutFrameFinite

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 32000000
set_option maxRecDepth 100000

private abbrev ActualGI := R148GIOrderedHistoryData.OrderedTriple

private theorem append_singleton_eq_iff
    {p r : Blocks} {c d : Coloured.Colour} :
    p ++ [c] = r ++ [d] ↔ p = r ∧ c = d := by
  constructor
  · intro h
    have hpr : p = r := by simpa using congrArg List.dropLast h
    subst r
    exact ⟨rfl, by simpa using List.append_cancel_left h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem actual_bad2_request (p b : Blocks)
    (hfold : actualL1 p = (2472 : Fin 3270)) (hb : ActualBad2Helper p b) :
    RauzyN4.R148ActualHelperOwnerPartition.H (word p).length (p ++ [0]) (b ++ [0]) :=
  Or.inr ⟨p, b, rfl, hfold, hb, rfl, rfl⟩

private theorem actual_bad2_outgoing_target_eq
    (p b : Blocks) (hfold : actualL1 p = (2472 : Fin 3270))
    (hb : ActualBad2Helper p b) {v : Blocks}
    (hv : RauzyN4.R148ActualHelperOwnerPartition.H (word p).length (p ++ [0]) v) : v = b ++ [0] := by
  rcases hv with h1 | h2
  · obtain ⟨r, _, _, hz, _⟩ := h1
    have h01 : (0 : Coloured.Colour) = 1 := (append_singleton_eq_iff.mp hz).2
    exact False.elim ((by decide : (0 : Coloured.Colour) ≠ 1) h01)
  · obtain ⟨h, _, huniq⟩ := actual_bad2_rule_existsUnique p hfold
    have hbreq : H2 (word p).length (p ++ [0]) (b ++ [0]) :=
      ⟨p, b, rfl, hfold, hb, rfl, rfl⟩
    exact (huniq v h2).trans (huniq (b ++ [0]) hbreq).symm

private theorem actual_bad2_ownedCell_eq_two_cells
    (p b : Blocks) (hfold : actualL1 p = (2472 : Fin 3270))
    (hb : ActualBad2Helper p b) :
    ownedCell (word p).length (p ++ [0]) =
      planeCell (p ++ [0]) ∪ planeCell (b ++ [0]) := by
  have hreq := actual_bad2_request p b hfold hb
  have hz : Active (word p).length (p ++ [0]) := actual_helper_source_active hreq
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    rcases hv.2 with heq | hrequest
    · exact Or.inl (by simpa only [heq] using hxv)
    · exact Or.inr (by
        simpa only [actual_bad2_outgoing_target_eq p b hfold hb hrequest] using hxv)
  · rintro (hx | hx)
    · exact Set.mem_iUnion₂.mpr ⟨p ++ [0], ⟨hz, Or.inl rfl⟩, hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨b ++ [0], ⟨hz, Or.inr hreq⟩, hx⟩

private theorem append_zero_length (p : Blocks) :
    (word (p ++ [0])).length = (word p).length + 1 := by
  rw [word_append]
  simp only [word, List.append_nil, List.length_append, returnWord_length]
  rfl

private theorem singleton_zero_cell_eq_trigger_frame :
    planeCell ([0] : Blocks) = frameCarrier bad2TriggerFrame := by
  have hmap (x : stablePlane) :
      wordHomeomorph (word ([0] : Blocks)) x =
        normalFormHomeomorph 1 (wordShift (returnWord 0)) x := by
    apply Subtype.ext
    rw [R148ActualRecursivePortAffine.wordHomeomorph_formula, normalFormHomeomorph_val]
    simp only [word, List.append_nil, returnWord_length]
    rfl
  rw [planeCell_eq_homeomorph_image]
  change wordHomeomorph (word ([0] : Blocks)) '' planeTranslate 0 =
    normalFormHomeomorph 1 (wordShift (returnWord 0)) '' planeTranslate 0
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (hmap y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, hmap y⟩

private theorem normalForm_zero_zero (x : stablePlane) :
    normalFormHomeomorph 0 0 x = x := by
  apply Subtype.ext
  simp only [normalFormHomeomorph_val, Function.iterate_zero_apply, proj_zero, zero_add]

private theorem normalForm_zero_shift_comp (s : Z4) (f : CutFrame) (x : stablePlane) :
    normalFormHomeomorph 0 s (normalFormHomeomorph f.1 f.2 x) =
      normalFormHomeomorph f.1 (s + f.2) x := by
  apply Subtype.ext
  simp only [normalFormHomeomorph_val, Function.iterate_zero_apply, proj_add]
  abel

private theorem root_chart (p : Blocks) (x : stablePlane) :
    wordHomeomorph (word p) x =
      wordHomeomorph (word p) (normalFormHomeomorph 0 0 x) := by
  rw [normalForm_zero_zero]

private theorem helper_chart (p b : Blocks) (hb : ActualBad2Helper p b)
    (x : stablePlane) :
    wordHomeomorph (word b) x =
      wordHomeomorph (word p) (normalFormHomeomorph 0 bad2HelperShift x) := by
  have hlen : (word p).length ≤ (word b).length := le_of_eq hb.sameLength.symm
  have h := wordHomeomorph_normal_form (word p) (word b) hlen x
  simpa only [hb.sameLength, Nat.sub_self, hb.nativeParentFrame,
    helperNativeH, bad2HelperShift] using h

/-- The only rebase used below is one simultaneous whole affine map. -/
private theorem frame_image_rebase (e : stablePlane ≃ₜ stablePlane)
    (a : Blocks) (s : Z4)
    (hchart : ∀ x : stablePlane, wordHomeomorph (word a) x =
      e (normalFormHomeomorph 0 s x)) (f : CutFrame) :
    e '' frameCarrier (shiftFrame s f) =
      wordHomeomorph (word a) '' frameCarrier f := by
  have hmap (z : stablePlane) :
      wordHomeomorph (word a) (normalFormHomeomorph f.1 f.2 z) =
        e (normalFormHomeomorph f.1 (s + f.2) z) :=
    (hchart _).trans (congrArg e (normalForm_zero_shift_comp s f z))
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨normalFormHomeomorph f.1 f.2 z, ⟨z, hz, rfl⟩, hmap z⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨normalFormHomeomorph f.1 (s + f.2) z, ⟨z, hz, rfl⟩, (hmap z).symm⟩

private theorem trigger_whole_image (p : Blocks) :
    planeCell (p ++ [0]) =
      wordHomeomorph (word p) '' frameCarrier bad2TriggerFrame := by
  rw [R148ActualRecursivePortAffine.planeCell_append, singleton_zero_cell_eq_trigger_frame]

private theorem helper_whole_image (p b : Blocks) (hb : ActualBad2Helper p b) :
    planeCell (b ++ [0]) =
      wordHomeomorph (word p) '' frameCarrier bad2HelperFrame := by
  rw [R148ActualRecursivePortAffine.planeCell_append, singleton_zero_cell_eq_trigger_frame]
  exact (frame_image_rebase (wordHomeomorph (word p)) b bad2HelperShift
    (helper_chart p b hb) bad2TriggerFrame).symm

private theorem frameUnion_pair (a b : CutFrame) :
    frameUnion {a,b} = frameCarrier a ∪ frameCarrier b := by
  ext x
  simp [frameUnion]

/-- Every actual fold2472 owner owns the exact canonical two whole frames.
The real helper record includes all actual parents, offsets and infinite tails. -/
theorem actual_bad2_owned_support_whole_image (p b : Blocks)
    (hfold : actualL1 p = (2472 : Fin 3270)) (hb : ActualBad2Helper p b) :
    ownedCell (word p).length (p ++ [0]) =
      wordHomeomorph (word p) '' frameUnion bad2NewFrames := by
  rw [actual_bad2_ownedCell_eq_two_cells p b hfold hb,
    bad2NewFrames, frameUnion_pair, Set.image_union,
    ← trigger_whole_image p, ← helper_whole_image p b hb]

private theorem boolBitLT_asymm_local {a b : Bool} (hab : boolBitLT a b) :
    ¬ boolBitLT b a := by
  intro hba
  rcases hab with ⟨_, hb⟩
  rcases hba with ⟨hb', _⟩
  have hfalse : (true : Bool) = false := hb.symm.trans hb'
  cases hfalse

private theorem actualPairWordLT_asymm_local {a b : PairWord}
    (hab : actualPairWordLT a b) : ¬ actualPairWordLT b a := by
  intro hba
  rcases hab with habLen | ⟨habLen, habLex⟩
  · rcases hba with hbaLen | ⟨hbaLen, _⟩ <;> omega
  · rcases hba with hbaLen | ⟨_, hbaLex⟩
    · omega
    · exact List.lex_asymm boolBitLT_asymm_local habLex hbaLex

private theorem actualPairWordLT_length_le_local {a b : PairWord}
    (hab : actualPairWordLT a b) : a.length ≤ b.length := by
  rcases hab with hlt | ⟨heq, _⟩
  · simpa only [pairRightAddress, List.length_map] using Nat.le_of_lt hlt
  · apply le_of_eq
    simpa only [pairRightAddress, List.length_map] using heq

private def bad2TriggerEarlierNewEndpoint (t : ActualGI) : Prop :=
  R148EPActualPredicateBridge.wholeSafe t.boundaryId
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail 0) ∧
  ¬ R148EPActualPredicateBridge.oldSeed t.boundaryId (rightPhaseAt t.equalityId)
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail 0) ∧
  contactRelevant (childCutFrame 0) (endpointCutFrame t 0) ∧
  R148WholeCutFrameFinite.endpointBefore t 0 0

private instance bad2TriggerEarlierNewEndpoint_decidable (t : ActualGI) :
    Decidable (bad2TriggerEarlierNewEndpoint t) := by
  unfold bad2TriggerEarlierNewEndpoint R148EPActualPredicateBridge.wholeSafe
    R148EPActualPredicateBridge.oldSeed R148WholeCutFrameFinite.endpointBefore
  unfold R148EPActualPredicateBridge.wholeSafe
  infer_instance

private def bad2TriggerEarlierNewEndpoints : Finset ActualGI :=
  (orderedContextFinset (2472 : Fin 3270)).filter bad2TriggerEarlierNewEndpoint

private theorem bad2_trigger_earlier_new_endpoints_empty :
    bad2TriggerEarlierNewEndpoints = ∅ := by
  decide +kernel

private theorem bad2_trigger_no_earlier_primitive_contact
    (p v : Blocks) (hfold : actualL1 p = (2472 : Fin 3270))
    (hv : primitiveNew actualU (word p).length v)
    (hbefore : actualPairWordLT (word v) (word (p ++ [0]))) :
    planeCell (p ++ [0]) ∩ planeCell v = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hcontact
  have hvlen : (word v).length = (word p).length + 1 := by
    have hlo := hv.1.length_lower
    have hhi := actualPairWordLT_length_le_local hbefore
    rw [append_zero_length] at hhi
    omega
  obtain ⟨t, ht, n, _, cert⟩ :=
    actual_child_whole_contact_has_ordered_endpoint p 0 v hv.1 hcontact
  have hn : n = 0 := by
    have hlen := cert.length
    omega
  subst n
  have htrow : t ∈ orderedContextFinset (2472 : Fin 3270) := by
    change t ∈ orderedContextFinset (actualL1 p) at ht
    simpa only [hfold] using ht
  have hsafe := cert.safe.mp hv.2.1
  have hnotseed : ¬ R148EPActualPredicateBridge.oldSeed t.boundaryId
      (rightPhaseAt t.equalityId)
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail 0) := by
    intro hs
    exact hv.2.2 (cert.seed.mpr hs)
  have hrel := R148ActualCutFrameContactAdmissionV2.contactRelevant_of_actual_endpoint
    p 0 t 0 v cert hcontact
  have hbef : R148WholeCutFrameFinite.endpointBefore t 0 0 :=
    (cert.order 0).mp hbefore
  have hmem : t ∈ bad2TriggerEarlierNewEndpoints :=
    Finset.mem_filter.mpr ⟨htrow, hsafe, hnotseed, hrel, hbef⟩
  rw [bad2_trigger_earlier_new_endpoints_empty] at hmem
  simpa using hmem

private theorem bad2_helper_no_earlier_primitive_contact
    (p b v : Blocks) (hfold : actualL1 p = (2472 : Fin 3270))
    (hb : ActualBad2Helper p b) (hv : primitiveNew actualU (word p).length v)
    (hbefore : actualPairWordLT (word v) (word (p ++ [0]))) :
    planeCell (b ++ [0]) ∩ planeCell v = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hcontact
  have hvlen : (word v).length = (word p).length + 1 := by
    have hlo := hv.1.length_lower
    have hhi := actualPairWordLT_length_le_local hbefore
    rw [append_zero_length] at hhi
    omega
  have heither := actual_bad2_shortest_primitive_new_contact p b v hb hv hvlen hcontact
  rcases heither with heq | heq
  · subst v
    exact actualPairWordLT_asymm_local hbefore hbefore
  · subst v
    have hlate := (actual_helper_request_primitiveNew_and_later
      (actual_bad2_request p b hfold hb)).2.2
    exact actualPairWordLT_asymm_local hlate hbefore

private theorem owned_ordinary_attachment_eq_source_seed_attachment
    (p b : Blocks) (hfold : actualL1 p = (2472 : Fin 3270))
    (hb : ActualBad2Helper p b) :
    ownedCell (word p).length (p ++ [0]) ∩
        actualOrdinaryPredecessorUnionAt (word p).length (p ++ [0]) =
      ownedCell (word p).length (p ++ [0]) ∩ safeCore actualU (word p).length := by
  rw [actual_ordinary_predecessor_union_eq_prefix]
  ext x
  constructor
  · rintro ⟨hxOwned, hxCore | hxEarlier⟩
    · exact ⟨hxOwned, hxCore⟩
    · obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hxEarlier
      rw [actual_bad2_ownedCell_eq_two_cells p b hfold hb] at hxOwned
      rcases hxOwned with hxTrigger | hxHelper
      · have hempty := bad2_trigger_no_earlier_primitive_contact p v hfold hv.1 hv.2
        have hxEmpty : x ∈ (∅ : Set stablePlane) := by
          rw [← hempty]
          exact ⟨hxTrigger, hxv⟩
        exact hxEmpty.elim
      · have hempty := bad2_helper_no_earlier_primitive_contact p b v hfold hb hv.1 hv.2
        have hxEmpty : x ∈ (∅ : Set stablePlane) := by
          rw [← hempty]
          exact ⟨hxHelper, hxv⟩
        exact hxEmpty.elim
  · rintro ⟨hxOwned, hxCore⟩
    exact ⟨hxOwned, Or.inl hxCore⟩

private theorem orientedPairFrame_shift (s : Z4) (a b : CutFrame) :
    orientedPairFrame (shiftFrame s a) (shiftFrame s b) = orientedPairFrame a b := by
  have hsub : s + b.2 - (s + a.2) = b.2 - a.2 := by abel
  have hsub' : s + a.2 - (s + b.2) = a.2 - b.2 := by abel
  simp only [orientedPairFrame, shiftFrame, hsub, hsub']

private theorem contactRelevant_shift_iff (s : Z4) (a b : CutFrame) :
    contactRelevant (shiftFrame s a) (shiftFrame s b) ↔ contactRelevant a b := by
  unfold contactRelevant
  rw [orientedPairFrame_shift]

private theorem seeded_cell_subset_safeCore (q : ℕ) (v : Blocks)
    (hv : StopsAt (q + 1) v) (hs : sourceSeed actualU q v) :
    planeCell v ⊆ safeCore actualU q := by
  intro x hx
  rw [← actual_source_seed_cover_eq_safeCore q]
  exact Set.mem_iUnion₂.mpr ⟨v, (mem_sourceSeedWords_iff actualU q hv).mpr hs, hx⟩

private theorem rebased_endpoint_whole (e : stablePlane ≃ₜ stablePlane)
    (a : Blocks) (s : Z4)
    (hchart : ∀ x : stablePlane, wordHomeomorph (word a) x =
      e (normalFormHomeomorph 0 s x))
    {t : ActualGI} {n : ℕ} {v : Blocks}
    (cert : ActualEndpointCompleteCell a t n v) :
    planeCell v = e '' frameCarrier (shiftFrame s (endpointCutFrame t n)) := by
  rw [cert.whole]
  exact (frame_image_rebase e a s hchart (endpointCutFrame t n)).symm

/-- Every selected seed frame is an entire true source-seed cell; its whole
carrier is inside the actual old safe core, regardless of which new member
the finite contact filter used to select it. -/
private theorem source_seed_frames_subset_safeCore
    (q : ℕ) (a : Blocks) (i : Fin 3270) (s : Z4) (ownNew : CutFrame)
    (e : stablePlane ≃ₜ stablePlane)
    (hlen : (word a).length = q) (hfold : actualL1 a = i)
    (hchart : ∀ x : stablePlane, wordHomeomorph (word a) x =
      e (normalFormHomeomorph 0 s x)) :
    e '' frameUnion (sourceSeedFramesAt i s ownNew) ⊆ safeCore actualU q := by
  rintro x ⟨y, ⟨f, hf, hyf⟩, hxy⟩
  obtain ⟨⟨t,n⟩, he, hframe⟩ := Finset.mem_image.mp hf
  obtain ⟨hep, hseed, _⟩ := Finset.mem_filter.mp he
  obtain ⟨ht, hn⟩ := (mem_endpointCompletions i t n).mp hep
  have htActual : t ∈ actualOrderedRow a := by
    change t ∈ orderedContextFinset (actualL1 a)
    simpa only [hfold] using ht
  obtain ⟨v, cert, _⟩ := ordered_endpoint_complete_cell_existsUnique a t htActual n.val hn
  have hvstop : StopsAt (q + 1) v := by simpa only [hlen] using cert.complete
  have hvseed : sourceSeed actualU q v := by
    have hs := cert.seed.mpr hseed.2
    simpa only [hlen, actualU] using hs
  have hxv : x ∈ planeCell v := by
    rw [rebased_endpoint_whole e a s hchart cert]
    exact ⟨y, by simpa only [hframe] using hyf, hxy⟩
  exact seeded_cell_subset_safeCore q v hvstop hvseed hxv

/-- The complete actual seed domain gives every seed contact at this new
zero child. Contact admission is derived from the actual shared point. -/
private theorem seed_contact_mem_rebased_frames
    (q : ℕ) (a : Blocks) (i : Fin 3270) (s : Z4) (ownNew : CutFrame)
    (e : stablePlane ≃ₜ stablePlane)
    (hlen : (word a).length = q) (hfold : actualL1 a = i)
    (hown : ownNew = shiftFrame s (childCutFrame 0))
    (hchart : ∀ x : stablePlane, wordHomeomorph (word a) x =
      e (normalFormHomeomorph 0 s x))
    {x : stablePlane} (hxNew : x ∈ planeCell (a ++ [0]))
    (hxCore : x ∈ safeCore actualU q) :
    x ∈ e '' frameUnion (sourceSeedFramesAt i s ownNew) := by
  classical
  rw [← actual_source_seed_cover_eq_safeCore q] at hxCore
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hxCore
  have hvstop : StopsAt (q + 1) v :=
    (mem_stoppingWords (q + 1) v).mp (Finset.mem_filter.mp hv).1
  have hvseed : sourceSeed actualU q v :=
    (mem_sourceSeedWords_iff actualU q hvstop).mp hv
  have hvsafe : planeCell v ⊆ actualU := (planeCell_cutAncestor_subset hvstop).trans hvseed
  have hvstopA : StopsAt ((word a).length + 1) v := by simpa only [hlen] using hvstop
  obtain ⟨t, ht, n, hn, cert⟩ :=
    actual_child_whole_contact_has_ordered_endpoint a 0 v hvstopA ⟨x, hxNew, hxv⟩
  have htrow : t ∈ orderedContextFinset i := by
    change t ∈ orderedContextFinset (actualL1 a) at ht
    simpa only [hfold] using ht
  have hseed : endpointSourceSeed t n :=
    ⟨cert.safe.mp hvsafe, cert.seed.mp (by simpa only [hlen, actualU] using hvseed)⟩
  have hcontact := R148ActualCutFrameContactAdmissionV2.contactRelevant_of_actual_endpoint
    a 0 t n v cert ⟨x, hxNew, hxv⟩
  have hrel : contactRelevant ownNew (shiftFrame s (endpointCutFrame t n)) := by
    rw [hown]
    exact (contactRelevant_shift_iff s (childCutFrame 0) (endpointCutFrame t n)).mpr hcontact
  have hn4 : n < 4 := by omega
  let k : Fin 4 := ⟨n, hn4⟩
  have hframe : shiftFrame s (endpointCutFrame t n) ∈ sourceSeedFramesAt i s ownNew := by
    apply Finset.mem_image.mpr
    exact ⟨(t,k), Finset.mem_filter.mpr
      ⟨(mem_endpointCompletions i t k).mpr ⟨htrow, hn⟩, hseed, hrel⟩, rfl⟩
  obtain ⟨y, hy, hxy⟩ := (rebased_endpoint_whole e a s hchart cert) ▸ hxv
  exact ⟨y, ⟨shiftFrame s (endpointCutFrame t n), hframe, hy⟩, hxy⟩

private theorem frameUnion_union (S T : Finset CutFrame) :
    frameUnion (S ∪ T) = frameUnion S ∪ frameUnion T := by
  ext x
  simp only [frameUnion, Set.mem_setOf_eq, Finset.mem_union]
  constructor
  · rintro ⟨f, hf | hf, hxf⟩
    · exact Or.inl ⟨f, hf, hxf⟩
    · exact Or.inr ⟨f, hf, hxf⟩
  · rintro (⟨f,hf,hxf⟩ | ⟨f,hf,hxf⟩)
    · exact ⟨f, Or.inl hf, hxf⟩
    · exact ⟨f, Or.inr hf, hxf⟩

private theorem bad2_source_seed_attachment_whole_image
    (p b : Blocks) (hfold : actualL1 p = (2472 : Fin 3270))
    (hb : ActualBad2Helper p b) :
    ownedCell (word p).length (p ++ [0]) ∩ safeCore actualU (word p).length =
      wordHomeomorph (word p) ''
        (frameUnion bad2OldFrames ∩ frameUnion bad2NewFrames) := by
  have hbFold : actualL1 b = (2460 : Fin 3270) := by
    rw [actualL1_eq_bad2L1Fold]
    exact hb.rightL1
  have hrootOwn : bad2TriggerFrame = shiftFrame 0 (childCutFrame 0) := by
    simp [bad2TriggerFrame, shiftFrame]
  have hhelperOwn : bad2HelperFrame = shiftFrame bad2HelperShift (childCutFrame 0) := rfl
  let e := wordHomeomorph (word p)
  have hRootSubset :
      e '' frameUnion (sourceSeedFramesAt 2472 0 bad2TriggerFrame) ⊆
        safeCore actualU (word p).length :=
    source_seed_frames_subset_safeCore (word p).length p 2472 0 bad2TriggerFrame e
      rfl hfold (root_chart p)
  have hHelperSubset :
      e '' frameUnion (sourceSeedFramesAt 2460 bad2HelperShift bad2HelperFrame) ⊆
        safeCore actualU (word p).length :=
    source_seed_frames_subset_safeCore (word p).length b 2460 bad2HelperShift bad2HelperFrame e
      hb.sameLength hbFold (helper_chart p b hb)
  ext x
  constructor
  · rintro ⟨hxOwned, hxCore⟩
    have hxNew : x ∈ e '' frameUnion bad2NewFrames := by
      rw [← actual_bad2_owned_support_whole_image p b hfold hb]
      exact hxOwned
    have hxOld : x ∈ e '' frameUnion bad2OldFrames := by
      rw [bad2OldFrames, frameUnion_union, Set.image_union]
      rw [actual_bad2_ownedCell_eq_two_cells p b hfold hb] at hxOwned
      rcases hxOwned with hxTrigger | hxHelper
      · exact Or.inl (seed_contact_mem_rebased_frames (word p).length p 2472 0
          bad2TriggerFrame e rfl hfold hrootOwn (root_chart p) hxTrigger hxCore)
      · exact Or.inr (seed_contact_mem_rebased_frames (word p).length b 2460 bad2HelperShift
          bad2HelperFrame e hb.sameLength hbFold hhelperOwn (helper_chart p b hb) hxHelper hxCore)
    obtain ⟨y, hyOld, hxy⟩ := hxOld
    obtain ⟨z, hzNew, hxz⟩ := hxNew
    have hzy : z = y := e.injective (hxz.trans hxy.symm)
    exact ⟨y, ⟨hyOld, hzy ▸ hzNew⟩, hxy⟩
  · rintro ⟨y, ⟨hyOld, hyNew⟩, hxy⟩
    have hxOwned : x ∈ ownedCell (word p).length (p ++ [0]) := by
      rw [actual_bad2_owned_support_whole_image p b hfold hb]
      exact ⟨y, hyNew, hxy⟩
    have hxCore : x ∈ safeCore actualU (word p).length := by
      rw [bad2OldFrames, frameUnion_union] at hyOld
      rcases hyOld with hyRoot | hyHelper
      · exact hRootSubset ⟨y, hyRoot, hxy⟩
      · exact hHelperSubset ⟨y, hyHelper, hxy⟩
    exact ⟨hxOwned, hxCore⟩

/-- Every genuine actual fold2472 owner has exactly the canonical whole
scheduled attachment, at ALL q. Earlier primitive-new cells are excluded on
both complete members, and every source-seed cell is retained and rebased. -/
theorem actual_bad2_scheduled_whole_attachment_image (p b : Blocks)
    (hfold : actualL1 p = (2472 : Fin 3270)) (hb : ActualBad2Helper p b) :
    ownedCell (word p).length (p ++ [0]) ∩
        actualScheduledPredecessorUnion (word p).length (p ++ [0]) =
      wordHomeomorph (word p) ''
        (frameUnion bad2OldFrames ∩ frameUnion bad2NewFrames) := by
  have hz : Active (word p).length (p ++ [0]) :=
    actual_helper_source_active (actual_bad2_request p b hfold hb)
  rw [actual_scheduled_whole_support_attachment_eq_ordinary hz,
    owned_ordinary_attachment_eq_source_seed_attachment p b hfold hb]
  exact bad2_source_seed_attachment_whole_image p b hfold hb

end RauzyN4.R148ActualBad2OwnerFrameBinding
end
end CompilationUnit2

section CompilationUnit3

/-!
  Actual active owners are classified by their fixed outgoing helper rules,
  before any ordinary-profile argument is used.  Thus a good ordinary label
  is never silently treated as a singleton if it actually owns a helper.

  At a singleton owner the actual primitive-new geometry supplies the real
  diagonal guard and a real one of the 1116 outputs.  Closed finite checks
  recover the actual GI row and return from the two bad output profiles.
  They produce an actual H1/H2 request, contradicting the singleton case.
  GP therefore supplies the complete singleton scheduled attachment's PC.

  All caller inputs are q>=8, an actual Blocks owner, and actual Active.
  No owner/profile/contact classifier or caller PC assumption is used.
  Static Lean 4.33.1 candidate. Lean/lake/native/audit/lease NOT RUN.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualOwnerProfileClassification

open OriginalStopping AffineCylinderInteriors
open R148GIOrderedHistoryData R148OrderedContextStep
open R148ActualHelperOwnerPartition R148ActualScheduledAttachment
open R148ActualStoppingSourceSeed R148ActualAllQPredecessorCutAtlas
open R148WholeCutFrameFinite R148WholeCutFrameData R148WholeCutFrameCertificates
open R148ActualAdmittedWholeFrameAtlas R148ActualPrimitiveNewProfileEntrance
open R148ActualGoodSymbolicProfileBinding R148ActualBad2HelperRealization
open R148ActualBad1OwnerFrameBinding R148ActualBad2OwnerFrameBinding

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 100000

private theorem profile187_outputs_exact :
    ((Finset.univ : Finset OutputId).filter
      (fun o => outputProfile o = (187 : ProfileId))) = {(769 : OutputId)} := by
  decide +kernel

private theorem profile195_outputs_exact :
    ((Finset.univ : Finset OutputId).filter
      (fun o => outputProfile o = (195 : ProfileId))) = {(832 : OutputId)} := by
  decide +kernel

private theorem profile187_output_row_colour
    (o : OutputId) (ho : outputProfile o = (187 : ProfileId)) :
    outputRow o = (2355 : Fin 3270) ∧ outputColour o = (1 : Coloured.Colour) := by
  have hm : o ∈ ((Finset.univ : Finset OutputId).filter
      (fun x => outputProfile x = (187 : ProfileId))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩
  rw [profile187_outputs_exact] at hm
  have heq : o = (769 : OutputId) := Finset.mem_singleton.mp hm
  subst o
  decide +kernel

private theorem profile195_output_row_colour
    (o : OutputId) (ho : outputProfile o = (195 : ProfileId)) :
    outputRow o = (2472 : Fin 3270) ∧ outputColour o = (0 : Coloured.Colour) := by
  have hm : o ∈ ((Finset.univ : Finset OutputId).filter
      (fun x => outputProfile x = (195 : ProfileId))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩
  rw [profile195_outputs_exact] at hm
  have heq : o = (832 : OutputId) := Finset.mem_singleton.mp hm
  subst o
  decide +kernel

private theorem ownedCell_eq_self_of_no_outgoing
    {q : ℕ} {w : Blocks} (hw : Active q w)
    (hnone : ¬ ∃ h : Blocks, RauzyN4.R148ActualHelperOwnerPartition.H q w h) :
    ownedCell q w = planeCell w := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    rcases hv.2 with hself | hreq
    · simpa only [hself] using hxv
    · exact (hnone ⟨v, hreq⟩).elim
  · intro hx
    exact Set.mem_iUnion₂.mpr ⟨w, ⟨hw, Or.inl rfl⟩, hx⟩

/-- Unlike an existential profile alone, this retains the real output id,
actual parent fold, actual return and the complete actual attachment. -/
private theorem active_owner_has_actual_output
    (q : ℕ) (w : Blocks) (hq : 8 ≤ q) (hw : Active q w) :
    ∃ p : Blocks, ∃ c : Coloured.Colour, ∃ o : OutputId,
      (word p).length = q ∧ w = p ++ [c] ∧
      outputRow o = actualL1 p ∧ outputColour o = c ∧
      planeCell w ∩ actualOrdinaryPredecessorUnionAt q w =
        wordHomeomorph (word p) '' symbolicProfileAttachment (outputProfile o) := by
  have hnew : primitiveNew (interior (planeTranslate 0)) q w := hw.1
  obtain ⟨p, c, hwpc, hpq, _, _⟩ :=
    (primitiveNew_iff_explicit_prefix
      (interior (planeTranslate 0)) q hnew.1).mp hnew
  have hnewChild : primitiveNew (interior (planeTranslate 0))
      (word p).length (p ++ [c]) := by
    rw [hpq, ← hwpc]
    exact hnew
  have hdiag := actual_primitive_new_has_diagonal_cut_guard p c hnewChild
  have hsat := saturated_of_length_ge_eight ((word p).map Prod.fst)
    (by simp only [List.length_map]; omega)
  have hguard : outputGuard (actualL1 p) c := ⟨hsat, hdiag⟩
  obtain ⟨o, hrow, hcolour⟩ := outputGuard_has_outputId (actualL1 p) c hguard
  have hcert := output_frames_checked_all o
  have hframes : cutFrameFinset (actualL1 p) c =
      profileOldFrames (outputProfile o) := by
    rw [← hrow, ← hcolour]
    exact hcert.1
  have hprofileColour : c = profileColour (outputProfile o) :=
    hcolour.symm.trans hcert.2
  refine ⟨p, c, o, hpq, hwpc, hrow, hcolour, ?_⟩
  rw [hwpc, ← hpq]
  change planeCell (p ++ [c]) ∩ actualOrdinaryPredecessorUnion p c =
    wordHomeomorph (word p) ''
      (frameCarrier (childCutFrame (profileColour (outputProfile o)).val) ∩
        frameUnion (profileOldFrames (outputProfile o)))
  rw [← hprofileColour, ← hframes]
  exact actual_ordinary_attachment_eq_admitted_whole_frames p c

/-- Every actual active owner in the saturation range has a genuine Bad1
whole macro, a genuine Bad2 whole macro, or a singleton with actual scheduled
attachment PC.  The bad branches retain their true parent folds and labels. -/
theorem all_q_actual_active_owner_frame_classification
    (q : ℕ) (w : Blocks) (hq : 8 ≤ q) (hw : Active q w) :
    (∃ p : Blocks,
      (word p).length = q ∧ w = p ++ [1] ∧ actualL1 p = (2355 : Fin 3270) ∧
      ownedCell q w = wordHomeomorph (word p) '' frameUnion bad1NewFrames ∧
      ownedCell q w ∩ actualScheduledPredecessorUnion q w =
        wordHomeomorph (word p) ''
          (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames)) ∨
    (∃ p b : Blocks,
      (word p).length = q ∧ w = p ++ [0] ∧ actualL1 p = (2472 : Fin 3270) ∧
      ActualBad2Helper p b ∧
      ownedCell q w = wordHomeomorph (word p) '' frameUnion bad2NewFrames ∧
      ownedCell q w ∩ actualScheduledPredecessorUnion q w =
        wordHomeomorph (word p) ''
          (frameUnion bad2OldFrames ∩ frameUnion bad2NewFrames)) ∨
    (ownedCell q w = planeCell w ∧
      IsPathConnected (ownedCell q w ∩ actualScheduledPredecessorUnion q w)) := by
  by_cases h1 : ∃ h : Blocks, H1 q w h
  · obtain ⟨h, p, hpq, hfold, hwpc, _⟩ := h1
    apply Or.inl
    refine ⟨p, hpq, hwpc, hfold, ?_, ?_⟩
    · rw [hwpc, ← hpq]
      exact actual_bad1_owned_support_whole_image p hfold
    · rw [hwpc, ← hpq]
      exact actual_bad1_scheduled_whole_attachment_image p hfold
  · by_cases h2 : ∃ h : Blocks, H2 q w h
    · obtain ⟨h, p, b, hpq, hfold, hb, hwpc, _⟩ := h2
      refine Or.inr (Or.inl ?_)
      refine ⟨p, b, hpq, hwpc, hfold, hb, ?_, ?_⟩
      · rw [hwpc, ← hpq]
        exact actual_bad2_owned_support_whole_image p b hfold hb
      · rw [hwpc, ← hpq]
        exact actual_bad2_scheduled_whole_attachment_image p b hfold hb
    · have hnone : ¬ ∃ h : Blocks, RauzyN4.R148ActualHelperOwnerPartition.H q w h := by
        rintro ⟨h, hh⟩
        rcases hh with hh | hh
        · exact h1 ⟨h, hh⟩
        · exact h2 ⟨h, hh⟩
      have hself := ownedCell_eq_self_of_no_outgoing hw hnone
      obtain ⟨p, c, o, hpq, hwpc, hrow, hcolour, hwhole⟩ :=
        active_owner_has_actual_output q w hq hw
      have h187 : outputProfile o ≠ (187 : ProfileId) := by
        intro heq
        have hbad := profile187_output_row_colour o heq
        have hfold : actualL1 p = (2355 : Fin 3270) := hrow.symm.trans hbad.1
        have hc : c = (1 : Coloured.Colour) := hcolour.symm.trans hbad.2
        apply h1
        refine ⟨p ++ [2], p, hpq, hfold, ?_, rfl⟩
        simpa only [hc] using hwpc
      have h195 : outputProfile o ≠ (195 : ProfileId) := by
        intro heq
        have hbad := profile195_output_row_colour o heq
        have hfold : actualL1 p = (2472 : Fin 3270) := hrow.symm.trans hbad.1
        have hc : c = (0 : Coloured.Colour) := hcolour.symm.trans hbad.2
        have hw0 : w = p ++ [0] := by simpa only [hc] using hwpc
        obtain ⟨h, hrequest, _⟩ := actual_bad2_rule_existsUnique p hfold
        apply h2
        exact ⟨h, by simpa only [hpq, ← hw0] using hrequest⟩
      have hpc : IsPathConnected
          (planeCell w ∩ actualOrdinaryPredecessorUnionAt q w) := by
        rw [hwhole]
        exact (wordHomeomorph (word p)).isPathConnected_image.mpr
          (symbolic_profile_attachment_isPathConnected (outputProfile o) h187 h195)
      refine Or.inr (Or.inr ?_)
      refine ⟨hself, ?_⟩
      rw [actual_scheduled_whole_support_attachment_eq_ordinary hw, hself]
      exact hpc

end RauzyN4.R148ActualOwnerProfileClassification
end
end CompilationUnit3

section CompilationUnit4

/-!
  Complete actual active-owner geometry in the genuine q >= 8 range.
  The actual H1/H2 support classification and the exact scheduled whole
  attachment identities are supplied by actual mathematics, not the caller.

  Singleton supports use the actual complete-cell SC/LPC theorems.  Both
  helper supports use their entire common-chart canonical macro and its
  actual SC/LPC.  All attachment PC statements use the complete closed
  scheduled attachment; no further open-cut PC assertion is made.

  Static Lean 4.33.1 candidate. Lean/lake/native/audit/lease NOT RUN.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualActiveOwnerGeometry

open OriginalStopping AffineCylinderInteriors
open R148ActualHelperOwnerPartition R148ActualScheduledAttachment
open R148ActualOwnerProfileClassification R148WholeCutFrameFinite
open R148ActualCanonicalBadMacroGeometry R148ActualClosedSidesSimplyConnected

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem support_simplyConnectedSpace_of_image
    (e : stablePlane ≃ₜ stablePlane) (S T : Set stablePlane)
    (hT : T = e '' S) (hS : SimplyConnectedSpace ↥S) :
    SimplyConnectedSpace ↥T := by
  letI : SimplyConnectedSpace ↥S := hS
  exact ((e.image S).trans (Homeomorph.setCongr hT.symm)).symm.toHomotopyEquiv.simplyConnectedSpace

private theorem support_locallyPathConnectedSpace_of_image
    (e : stablePlane ≃ₜ stablePlane) (S T : Set stablePlane)
    (hT : T = e '' S) (hS : LocallyPathConnectedSpace ↥S) :
    LocallyPathConnectedSpace ↥T := by
  letI : LocallyPathConnectedSpace ↥S := hS
  exact ((e.image S).trans (Homeomorph.setCongr hT.symm)).isQuotientMap.locallyPathConnectedSpace

/-- Every actual active owner's ENTIRE closed scheduled attachment is path
connected in the original growth range, including both fixed helper rules. -/
theorem all_q_actual_active_owned_attachment_isPathConnected
    (q : ℕ) (w : Blocks) (hq : 8 ≤ q) (hw : Active q w) :
    IsPathConnected (ownedCell q w ∩ actualScheduledPredecessorUnion q w) := by
  rcases all_q_actual_active_owner_frame_classification q w hq hw with
      ⟨p, _, _, _, _, hwhole⟩ | ⟨p, b, _, _, _, _, _, hwhole⟩ | ⟨_, hpc⟩
  · rw [hwhole]
    exact canonical_bad1_complete_attachment_isPathConnected.image
      (wordHomeomorph (word p)).continuous
  · rw [hwhole]
    exact canonical_bad2_complete_attachment_isPathConnected.image
      (wordHomeomorph (word p)).continuous
  · exact hpc

/-- Every actual active owner's whole support is simply connected; helpers
are transported together with their requesters as one complete macro. -/
theorem all_q_actual_active_owned_support_simplyConnectedSpace
    (q : ℕ) (w : Blocks) (hq : 8 ≤ q) (hw : Active q w) :
    SimplyConnectedSpace ↥(ownedCell q w) := by
  rcases all_q_actual_active_owner_frame_classification q w hq hw with
      ⟨p, _, _, _, hwhole, _⟩ | ⟨p, b, _, _, _, _, hwhole, _⟩ | ⟨hself, _⟩
  · exact support_simplyConnectedSpace_of_image
      (wordHomeomorph (word p)) (frameUnion bad1NewFrames) (ownedCell q w)
      hwhole canonical_bad1_support_simplyConnectedSpace
  · exact support_simplyConnectedSpace_of_image
      (wordHomeomorph (word p)) (frameUnion bad2NewFrames) (ownedCell q w)
      hwhole canonical_bad2_support_simplyConnectedSpace
  · rw [hself]
    exact originalStoppingCell_simplyConnectedSpace w

/-- Every actual active owner's whole support is locally path connected,
with no caller local-topology hypothesis. -/
theorem all_q_actual_active_owned_support_locallyPathConnectedSpace
    (q : ℕ) (w : Blocks) (hq : 8 ≤ q) (hw : Active q w) :
    LocallyPathConnectedSpace ↥(ownedCell q w) := by
  rcases all_q_actual_active_owner_frame_classification q w hq hw with
      ⟨p, _, _, _, hwhole, _⟩ | ⟨p, b, _, _, _, _, hwhole, _⟩ | ⟨hself, _⟩
  · exact support_locallyPathConnectedSpace_of_image
      (wordHomeomorph (word p)) (frameUnion bad1NewFrames) (ownedCell q w)
      hwhole canonical_bad1_support_locallyPathConnectedSpace
  · exact support_locallyPathConnectedSpace_of_image
      (wordHomeomorph (word p)) (frameUnion bad2NewFrames) (ownedCell q w)
      hwhole canonical_bad2_support_locallyPathConnectedSpace
  · rw [hself]
    have h := (R148AllStoppingPairModelsLPC.actual_stopping_pair_compact_locallyPathConnected
      (q + 1) w w hw.1.1 hw.1.1).2
    change LocallyPathConnectedSpace ↥(planeCell w ∩ planeCell w) at h
    rw [Set.inter_self] at h
    exact h

end RauzyN4.R148ActualActiveOwnerGeometry
end
end CompilationUnit4

section CompilationUnit5

/-!
UNCOMPILED workspace candidate, 2026-10-22. No Lean/lake/native/audit/lease
or N write. Enumerates the ENTIRE actual Active family, internally finite
because Active implies actual primitiveNew and hence actual StopsAt(q+1).
The ordering is the genuine actualPairWordLT on complete original words.
No caller list, completeness, rank, or representative-word input is used.
-/
noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualActiveOwnerEnumeration
open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open R148ActualStoppingSourceSeed R148ActualOriginalPredecessorOrder
open R148ActualHelperOwnerPartition

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem boolBitLT_trans_local
    {a b c : Bool} (hab : boolBitLT a b) (hbc : boolBitLT b c) :
    boolBitLT a c := by
  rcases hab with ⟨_, hb⟩
  rcases hbc with ⟨hb', _⟩
  have hfalse : (true : Bool) = false := hb.symm.trans hb'
  cases hfalse

private theorem actualPairWordLT_trans_local
    {a b c : PairWord}
    (hab : actualPairWordLT a b) (hbc : actualPairWordLT b c) :
    actualPairWordLT a c := by
  rcases hab with habLen | ⟨habLen, habLex⟩
  · rcases hbc with hbcLen | ⟨hbcLen, _⟩
    · exact Or.inl (Nat.lt_trans habLen hbcLen)
    · exact Or.inl (by omega)
  · rcases hbc with hbcLen | ⟨hbcLen, hbcLex⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨habLen.trans hbcLen,
        List.lex_trans boolBitLT_trans_local habLex hbcLex⟩

private theorem boolLexLT_trichotomy_of_length_eq
    {a b : List Bool} (hlen : a.length = b.length) :
    boolLexLT a b ∨ a = b ∨ boolLexLT b a := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => exact Or.inr (Or.inl rfl)
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          have htail : xs.length = ys.length := Nat.succ.inj hlen
          cases x <;> cases y
          · rcases ih htail with hlt | heq | hgt
            · exact Or.inl (by
                simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using hlt)
            · exact Or.inr (Or.inl (congrArg (List.cons false) heq))
            · exact Or.inr (Or.inr (by
                simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using hgt))
          · exact Or.inl (by
              simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff])
          · exact Or.inr (Or.inr (by
              simp [boolLexLT, boolBitLT, List.cons_lex_cons_iff]))
          · rcases ih htail with hlt | heq | hgt
            · exact Or.inl (by
                simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using hlt)
            · exact Or.inr (Or.inl (congrArg (List.cons true) heq))
            · exact Or.inr (Or.inr (by
                simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using hgt))

private theorem actualOriginalLT_trichotomy (a b : List Bool) :
    actualOriginalLT a b ∨ a = b ∨ actualOriginalLT b a := by
  by_cases hab : a.length < b.length
  · exact Or.inl (Or.inl hab)
  by_cases hba : b.length < a.length
  · exact Or.inr (Or.inr (Or.inl hba))
  have hlen : a.length = b.length := by omega
  rcases boolLexLT_trichotomy_of_length_eq hlen with hlex | heq | hlex
  · exact Or.inr (Or.inr ((actualOriginalLT_of_length_eq_iff hlen.symm).2 hlex))
  · exact Or.inr (Or.inl heq)
  · exact Or.inl ((actualOriginalLT_of_length_eq_iff hlen).2 hlex)

private theorem diagonal_rebuild_right (u : PairWord) :
    DiagonalWord u → (u.map Prod.snd).map (fun a => (a, a)) = u := by
  induction u with
  | nil => intro _; rfl
  | cons a u ih =>
      intro hd
      have ha : a.1 = a.2 := hd a (by simp)
      have hu : DiagonalWord u := fun b hb => hd b (by simp [hb])
      have hhead : (a.2, a.2) = a := Prod.ext ha.symm rfl
      simp only [List.map_cons, hhead, ih hu]

private theorem stopping_label_eq_of_right_address_eq
    {q : ℕ} {a b : Blocks} (ha : StopsAt q a) (hb : StopsAt q b)
    (haddress : pairRightAddress (word a) = pairRightAddress (word b)) : a = b := by
  have hword : word a = word b := by
    calc
      word a = ((word a).map Prod.snd).map (fun bit => (bit, bit)) :=
        (diagonal_rebuild_right (word a) (word_diagonal a)).symm
      _ = ((word b).map Prod.snd).map (fun bit => (bit, bit)) :=
        congrArg (List.map (fun bit : Bool => (bit, bit))) haddress
      _ = word b := diagonal_rebuild_right (word b) (word_diagonal b)
  have hwhole : planeCell a = planeCell b := by
    rw [planeCell_eq_planeCylinder, planeCell_eq_planeCylinder, hword]
  by_contra hne
  obtain ⟨x, hx⟩ := (planeCell_interior_isPathConnected a).nonempty
  have hxb : x ∈ planeCell b := hwhole ▸ interior_subset hx
  exact Set.disjoint_left.mp
    (stopping_layer_non_invasion q a b
      ((mem_stoppingWords q a).mpr ha) ((mem_stoppingWords q b).mpr hb) hne)
    hx hxb

private theorem actual_slot_trichotomy
    {q : ℕ} {a b : Blocks} (ha : StopsAt q a) (hb : StopsAt q b) :
    actualPairWordLT (word a) (word b) ∨ a = b ∨
      actualPairWordLT (word b) (word a) := by
  rcases actualOriginalLT_trichotomy
      (pairRightAddress (word a)) (pairRightAddress (word b)) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (stopping_label_eq_of_right_address_eq ha hb heq))
  · exact Or.inr (Or.inr hgt)

private theorem boolLexLT_not_self (a : List Bool) : ¬ boolLexLT a a := by
  induction a with
  | nil => simp [boolLexLT]
  | cons b a ih =>
    cases b <;>
      simpa [boolLexLT, boolBitLT, List.cons_lex_cons_iff] using ih

private theorem actualPairWordLT_not_self (w : PairWord) :
    ¬ actualPairWordLT w w := by
  intro h
  rcases h with hlen | ⟨_, hlex⟩
  · exact (Nat.lt_irrefl _) hlen
  · exact boolLexLT_not_self _ hlex

/-- All active labels are finite; their actual complete stopping layer is
q+1, independent of the different original helper positions. -/
theorem actual_active_labels_finite (q : ℕ) : {z : Blocks | Active q z}.Finite :=
  (stoppingWords_finite (q + 1)).subset (fun _ hz => hz.1.1)

abbrev ActualOwner (q : ℕ) := {z : Blocks // Active q z}

noncomputable instance (q : ℕ) : Fintype (ActualOwner q) :=
  (actual_active_labels_finite q).fintype

private def ownerLE (q : ℕ) (a b : ActualOwner q) : Prop :=
  a = b ∨ actualPairWordLT (word a.val) (word b.val)

private instance (q : ℕ) : DecidableRel (ownerLE q) := by
  classical
  intro a b
  unfold ownerLE
  infer_instance

private instance (q : ℕ) : IsTrans (ActualOwner q) (ownerLE q) :=
  ⟨fun a b c hab hbc => by
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (actualPairWordLT_trans_local hab hbc)⟩

private instance (q : ℕ) : Std.Antisymm (ownerLE q) :=
  ⟨fun a b hab hba => by
    rcases hab with heq | hab
    · exact heq
    rcases hba with heq | hba
    · exact heq.symm
    · exact (actualPairWordLT_not_self _
        (actualPairWordLT_trans_local hab hba)).elim⟩

private instance (q : ℕ) : Std.Total (ownerLE q) :=
  ⟨fun a b => by
    rcases actual_slot_trichotomy a.property.1.1 b.property.1.1 with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inl (Or.inl (Subtype.ext heq))
    · exact Or.inr (Or.inr hgt)⟩

private def ownerList (q : ℕ) : List (ActualOwner q) :=
  (Finset.univ : Finset (ActualOwner q)).sort (ownerLE q)

def actualOwnerCount (q : ℕ) : ℕ := (ownerList q).length

/-- The complete internal finite permutation of all actual active owners. -/
def actualOwnerAt (q : ℕ) (i : Fin (actualOwnerCount q)) : Blocks :=
  ((ownerList q).get i).val

theorem actual_owner_at_active (q : ℕ) (i : Fin (actualOwnerCount q)) :
    Active q (actualOwnerAt q i) :=
  ((ownerList q).get i).property

theorem actual_owner_at_injective (q : ℕ) : Function.Injective (actualOwnerAt q) := by
  intro i j hij
  have hget : (ownerList q).get i = (ownerList q).get j := Subtype.ext hij
  exact (Finset.sort_nodup (Finset.univ : Finset (ActualOwner q))
    (ownerLE q)).injective_get hget

/-- Exact whole-family coverage. Every actual active label occurs once. -/
theorem actual_active_iff_exists_owner_index (q : ℕ) (z : Blocks) :
    Active q z ↔ ∃ i : Fin (actualOwnerCount q), actualOwnerAt q i = z := by
  constructor
  · intro hz
    have hmem : (⟨z, hz⟩ : ActualOwner q) ∈ ownerList q := by
      exact (Finset.mem_sort (ownerLE q)).2 (Finset.mem_univ _)
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact actual_owner_at_active q i

private theorem actual_owner_at_strict (q : ℕ)
    {i j : Fin (actualOwnerCount q)} (hij : i.val < j.val) :
    actualPairWordLT (word (actualOwnerAt q i)) (word (actualOwnerAt q j)) := by
  have hr := (Finset.pairwise_sort (Finset.univ : Finset (ActualOwner q))
    (ownerLE q)).rel_get_of_lt hij
  rcases hr with heq | hlt
  · have hvalue : actualOwnerAt q i = actualOwnerAt q j := congrArg Subtype.val heq
    have hindex : i = j := actual_owner_at_injective q hvalue
    have heqval := congrArg Fin.val hindex
    omega
  · exact hlt

/-- The finite permutation has precisely the actual original strict order. -/
theorem actual_owner_at_order_iff (q : ℕ) (i j : Fin (actualOwnerCount q)) :
    actualPairWordLT (word (actualOwnerAt q i)) (word (actualOwnerAt q j)) ↔
      i.val < j.val := by
  constructor
  · intro hlt
    rcases Nat.lt_trichotomy i.val j.val with hij | heq | hji
    · exact hij
    · have hij : i = j := Fin.ext heq
      subst j
      exact (actualPairWordLT_not_self _ hlt).elim
    · exact (actualPairWordLT_not_self _
        (actualPairWordLT_trans_local hlt (actual_owner_at_strict q hji))).elim
  · exact actual_owner_at_strict q

/-- No caller supplies the earlier prefix. Earlier actual active owners are
EXACTLY the earlier positions of this full finite permutation. -/
theorem actual_earlier_active_iff_owner_index
    (q : ℕ) (i : Fin (actualOwnerCount q)) (z : Blocks) :
    (Active q z ∧ actualPairWordLT (word z) (word (actualOwnerAt q i))) ↔
      ∃ j : Fin (actualOwnerCount q), j.val < i.val ∧ actualOwnerAt q j = z := by
  constructor
  · rintro ⟨hz, hlt⟩
    obtain ⟨j, hj⟩ := (actual_active_iff_exists_owner_index q z).1 hz
    refine ⟨j, ?_, hj⟩
    apply (actual_owner_at_order_iff q j i).1
    simpa only [hj] using hlt
  · rintro ⟨j, hji, rfl⟩
    exact ⟨actual_owner_at_active q j, (actual_owner_at_order_iff q j i).2 hji⟩

end RauzyN4.R148ActualActiveOwnerEnumeration
end
end CompilationUnit5

section CompilationUnit6

/-!
UNCOMPILED workspace candidate, 2026-10-22. No Lean/lake/native/audit/lease
or N write. The active owner family is enumerated internally and completely.
All old and new finite families use the SAME actual StopsAt(q+1) layer.
Each old prefix is the ENTIRE source seed plus every earlier owned support.
Actual geometry is consumed from the fixed all-q profile theorem, never
requested as caller soundness or list coverage. Ordinary inclusion path
replacement, actual pi1 surjectivity and SC propagation are then constructed.
No local-buffer, outside-side or three-ball conclusion is asserted.
-/

noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualAllQCoreSuccessor
open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open R148ActualStoppingSourceSeed R148ActualOriginalPredecessorOrder
open R148ActualHelperOwnerPartition R148ActualActiveOwnerEnumeration
open R148ActualScheduledAttachment R148ActualActiveOwnerGeometry
open R148ActualFiniteMacroInsertion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 32000000
set_option maxRecDepth 100000

/-- Every owned label, with its whole cell, at the actual successor layer. -/
def actualOwnedWords (q : ℕ) (z : Blocks) : Finset Blocks :=
  (stoppingWords (q + 1)).filter (fun v => v ∈ slotLabels q z)

theorem actual_owned_words_stops (q : ℕ) (z : Blocks) :
    ∀ v ∈ actualOwnedWords q z, StopsAt (q + 1) v := by
  classical
  intro v hv
  exact (mem_stoppingWords (q + 1) v).1 (Finset.mem_filter.mp hv).1

theorem actual_owned_words_cover (q : ℕ) (z : Blocks) :
    selectedLayer (actualOwnedWords q z) = ownedCell q z := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨v, (Finset.mem_filter.mp hv).2, hxv⟩
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    have hstop : StopsAt (q + 1) v :=
      (actual_active_support_primitiveNew hv.1 hv.2).1
    exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_filter.mpr
      ⟨(mem_stoppingWords (q + 1) v).2 hstop, hv⟩, hxv⟩

/-- Literal finite scheduled prefix. The source seed includes ALL old-core
cells after complete refinement, regardless of their own original positions. -/
def actualScheduledWords (q k : ℕ) : Finset Blocks :=
  sourceSeedWords actualU q ∪
    (Finset.univ.filter (fun i : Fin (actualOwnerCount q) => i.val < k)).biUnion
      (fun i => actualOwnedWords q (actualOwnerAt q i))

theorem actual_scheduled_words_stops (q k : ℕ) :
    ∀ v ∈ actualScheduledWords q k, StopsAt (q + 1) v := by
  classical
  intro v hv
  rcases Finset.mem_union.mp hv with hs | ho
  · change v ∈ refinedWords (safeWords actualU q) (q + 1) at hs
    exact (mem_stoppingWords (q + 1) v).1 (Finset.mem_filter.mp hs).1
  · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp ho
    exact actual_owned_words_stops q (actualOwnerAt q i) v hvi

theorem actual_scheduled_words_zero (q : ℕ) :
    actualScheduledWords q 0 = sourceSeedWords actualU q := by
  classical
  simp [actualScheduledWords]

theorem actual_scheduled_words_monotone (q : ℕ) : Monotone (actualScheduledWords q) := by
  classical
  intro k l hkl v hv
  rcases Finset.mem_union.mp hv with hs | ho
  · exact Finset.mem_union.mpr (Or.inl hs)
  · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp ho
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp hi).2).trans_le hkl⟩, hvi⟩))

theorem actual_scheduled_words_step (q k : ℕ) (hk : k < actualOwnerCount q) :
    actualScheduledWords q (k + 1) = actualScheduledWords q k ∪
      actualOwnedWords q (actualOwnerAt q ⟨k, hk⟩) := by
  classical
  ext v
  constructor
  · intro hv
    rcases Finset.mem_union.mp hv with hs | ho
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hs)))
    · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp ho
      have hik : i.val < k + 1 := (Finset.mem_filter.mp hi).2
      by_cases heq : i.val = k
      · have hieq : i = (⟨k, hk⟩ : Fin (actualOwnerCount q)) := Fin.ext heq
        exact Finset.mem_union.mpr (Or.inr (hieq ▸ hvi))
      · apply Finset.mem_union.mpr
        apply Or.inl
        apply Finset.mem_union.mpr
        apply Or.inr
        exact Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hvi⟩
  · intro hv
    rcases Finset.mem_union.mp hv with hp | hn
    · exact actual_scheduled_words_monotone q (Nat.le_succ k) hp
    · apply Finset.mem_union.mpr
      apply Or.inr
      exact Finset.mem_biUnion.mpr ⟨⟨k, hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact Nat.lt_succ_self k⟩, hn⟩

private theorem selectedLayer_union (S T : Finset Blocks) :
    selectedLayer (S ∪ T) = selectedLayer S ∪ selectedLayer T := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    rcases Finset.mem_union.mp hv with hs | ht
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨v, hs, hxv⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨v, ht, hxv⟩)
  · rintro (hx | hx)
    · obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_union.mpr (Or.inl hv), hxv⟩
    · obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_union.mpr (Or.inr hv), hxv⟩

theorem actual_scheduled_carrier_eq (q k : ℕ) :
    selectedLayer (actualScheduledWords q k) = safeCore actualU q ∪
      ⋃ i : Fin (actualOwnerCount q), ⋃ (_hi : i.val < k),
        ownedCell q (actualOwnerAt q i) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    rcases Finset.mem_union.mp hv with hs | ho
    · left
      rw [← actual_source_seed_cover_eq_safeCore q]
      exact Set.mem_iUnion₂.mpr ⟨v, hs, hxv⟩
    · right
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp ho
      apply Set.mem_iUnion₂.mpr
      refine ⟨i, (Finset.mem_filter.mp hi).2, ?_⟩
      rw [← actual_owned_words_cover]
      exact Set.mem_iUnion₂.mpr ⟨v, hvi, hxv⟩
  · rintro (hx | hx)
    · rw [← actual_source_seed_cover_eq_safeCore q] at hx
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_union.mpr (Or.inl hv), hxv⟩
    · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      rw [← actual_owned_words_cover] at hxi
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hxi
      exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_union.mpr (Or.inr
        (Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hv⟩)), hxv⟩

theorem actual_scheduled_carrier_zero (q : ℕ) :
    selectedLayer (actualScheduledWords q 0) = safeCore actualU q := by
  rw [actual_scheduled_words_zero, actual_source_seed_cover_eq_safeCore]

/-- The ENTIRE finite old prefix equals the scheduled whole predecessor at
the current actual slot. All active owners are covered in actual order. -/
theorem actual_scheduled_carrier_at (q : ℕ) (i : Fin (actualOwnerCount q)) :
    selectedLayer (actualScheduledWords q i.val) =
      actualScheduledPredecessorUnion q (actualOwnerAt q i) := by
  rw [actual_scheduled_carrier_eq]
  ext x
  constructor
  · rintro (hx | hx)
    · exact Or.inl hx
    · obtain ⟨j, hji, hxj⟩ := Set.mem_iUnion₂.mp hx
      exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨actualOwnerAt q j, ⟨actual_owner_at_active q j,
          (actual_owner_at_order_iff q j i).2 hji⟩, hxj⟩)
  · rintro (hx | hx)
    · exact Or.inl hx
    · obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨j, hji, hjz⟩ := (actual_earlier_active_iff_owner_index q i z).1 hz
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hji, by simpa only [hjz] using hxz⟩)

/-- All finite slots produce exactly the actual safe successor, including
skipped helper labels and every source-seed label. -/
theorem actual_scheduled_carrier_terminal (q : ℕ) :
    selectedLayer (actualScheduledWords q (actualOwnerCount q)) =
      safeCore actualU (q + 1) := by
  rw [actual_scheduled_carrier_eq, ← actual_owner_terminal_union_eq_safeCore_succ q]
  unfold terminalUnion
  ext x
  constructor
  · rintro (hx | hx)
    · exact Or.inl hx
    · obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp hx
      exact Or.inr (Set.mem_iUnion.mpr ⟨actualOwnerAt q i, hxi⟩)
  · rintro (hx | hx)
    · exact Or.inl hx
    · obtain ⟨z, hxz⟩ := Set.mem_iUnion.mp hx
      obtain ⟨v, hv, _⟩ := Set.mem_iUnion₂.mp hxz
      obtain ⟨i, hiz⟩ := (actual_active_iff_exists_owner_index q z).1 hv.1
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, i.isLt, by simpa only [hiz] using hxz⟩)

private theorem scheduled_carrier_step (q k : ℕ) (hk : k < actualOwnerCount q) :
    selectedLayer (actualScheduledWords q (k + 1)) =
      selectedLayer (actualScheduledWords q k) ∪
        selectedLayer (actualOwnedWords q (actualOwnerAt q ⟨k, hk⟩)) := by
  rw [actual_scheduled_words_step q k hk, selectedLayer_union]

private theorem scheduled_macro_sc (q : ℕ) (hq : 8 ≤ q)
    (i : Fin (actualOwnerCount q)) :
    SimplyConnectedSpace ↥(selectedLayer (actualOwnedWords q (actualOwnerAt q i))) := by
  rw [actual_owned_words_cover]
  exact all_q_actual_active_owned_support_simplyConnectedSpace
    q (actualOwnerAt q i) hq (actual_owner_at_active q i)

private theorem scheduled_macro_attachment_pc (q : ℕ) (hq : 8 ≤ q)
    (i : Fin (actualOwnerCount q)) :
    IsPathConnected (selectedLayer (actualScheduledWords q i.val) ∩
      selectedLayer (actualOwnedWords q (actualOwnerAt q i))) := by
  rw [actual_scheduled_carrier_at, actual_owned_words_cover]
  simpa only [Set.inter_comm] using
    all_q_actual_active_owned_attachment_isPathConnected
      q (actualOwnerAt q i) hq (actual_owner_at_active q i)

def actualPrefixInclusion (q k l : ℕ) (hkl : k ≤ l) :
    C(↥(selectedLayer (actualScheduledWords q k)),
      ↥(selectedLayer (actualScheduledWords q l))) :=
  ContinuousMap.inclusion
    (selectedLayer_mono (actual_scheduled_words_monotone q hkl))

private theorem actual_prefix_step_path_replacement
    (q : ℕ) (hq : 8 ≤ q) (k : ℕ) (hk : k < actualOwnerCount q)
    (x y : ↥(selectedLayer (actualScheduledWords q k)))
    (p : Path (actualPrefixInclusion q k (k + 1) (Nat.le_succ k) x)
      (actualPrefixInclusion q k (k + 1) (Nat.le_succ k) y)) :
    ∃ r : Path x y,
      p.Homotopic (r.map (actualPrefixInclusion q k (k + 1) (Nat.le_succ k)).continuous) := by
  let S := actualScheduledWords q k
  let T := actualOwnedWords q (actualOwnerAt q ⟨k, hk⟩)
  have he : selectedLayer (actualScheduledWords q (k + 1)) =
      selectedLayer S ∪ selectedLayer T := scheduled_carrier_step q k hk
  let f : C(↥(selectedLayer (actualScheduledWords q (k + 1))),
      ↥(selectedLayer S ∪ selectedLayer T)) := {
    toFun := fun z => ⟨z.val, he.subset z.property⟩
    continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let back : C(↥(selectedLayer S ∪ selectedLayer T),
      ↥(selectedLayer (actualScheduledWords q (k + 1)))) := {
    toFun := fun z => ⟨z.val, he.symm.subset z.property⟩
    continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let pU : Path (actualMacroInclusion S T x) (actualMacroInclusion S T y) :=
    p.map f.continuous
  obtain ⟨r, hr⟩ := actual_finite_macro_connected_attachment_path_replacement
    (q + 1) S T (actual_scheduled_words_stops q k)
    (actual_owned_words_stops q (actualOwnerAt q ⟨k, hk⟩))
    (scheduled_macro_sc q hq ⟨k, hk⟩)
    (scheduled_macro_attachment_pc q hq ⟨k, hk⟩) x y pU
  have hm := hr.map back
  have hp : pU.map back.continuous = p := by
    apply Path.ext
    funext t
    rfl
  have hmap : (r.map (actualMacroInclusion S T).continuous).map back.continuous =
      r.map (actualPrefixInclusion q k (k + 1) (Nat.le_succ k)).continuous := by
    apply Path.ext
    funext t
    rfl
  exact ⟨r, by simpa only [hp, hmap] using hm⟩

private theorem actual_prefix_path_replacement
    (q : ℕ) (hq : 8 ≤ q) : ∀ k : ℕ, k ≤ actualOwnerCount q →
    ∀ (x y : ↥(selectedLayer (actualScheduledWords q 0)))
      (p : Path (actualPrefixInclusion q 0 k (Nat.zero_le k) x)
        (actualPrefixInclusion q 0 k (Nat.zero_le k) y)),
      ∃ r : Path x y,
        p.Homotopic (r.map (actualPrefixInclusion q 0 k (Nat.zero_le k)).continuous) := by
  intro k
  induction k with
  | zero =>
    intro _ x y p
    refine ⟨p, ?_⟩
    have he : p.map (actualPrefixInclusion q 0 0 (Nat.zero_le 0)).continuous = p := by
      apply Path.ext
      funext t
      rfl
    rw [he]
  | succ k ih =>
    intro hk x y p
    have hklt : k < actualOwnerCount q := by omega
    let xk := actualPrefixInclusion q 0 k (Nat.zero_le k) x
    let yk := actualPrefixInclusion q 0 k (Nat.zero_le k) y
    obtain ⟨rk, hprk⟩ := actual_prefix_step_path_replacement q hq k hklt xk yk p
    obtain ⟨r, hrk⟩ := ih (by omega) x y rk
    have hm := hrk.map (actualPrefixInclusion q k (k + 1) (Nat.le_succ k))
    have hcomp :
        (r.map (actualPrefixInclusion q 0 k (Nat.zero_le k)).continuous).map
          (actualPrefixInclusion q k (k + 1) (Nat.le_succ k)).continuous =
        r.map (actualPrefixInclusion q 0 (k + 1) (Nat.zero_le (k + 1))).continuous := by
      apply Path.ext
      funext t
      rfl
    exact ⟨r, hprk.trans (by simpa only [hcomp] using hm)⟩

/-- The genuine ordinary inclusion of the actual consecutive whole cores. -/
def actualCoreSuccessorInclusion (q : ℕ) :
    C(↥(safeCore actualU q), ↥(safeCore actualU (q + 1))) :=
  ContinuousMap.inclusion (safeCore_monotone actualU (Nat.le_succ q))

/-- Every actual successor-core path between old endpoints is replaced in
the actual old core, endpoint fixed within the actual successor core. -/
theorem all_q_actual_core_successor_path_replacement
    (q : ℕ) (hq : 8 ≤ q) (x y : ↥(safeCore actualU q))
    (p : Path (actualCoreSuccessorInclusion q x) (actualCoreSuccessorInclusion q y)) :
    ∃ r : Path x y,
      p.Homotopic (r.map (actualCoreSuccessorInclusion q).continuous) := by
  have h0 := actual_scheduled_carrier_zero q
  have hN := actual_scheduled_carrier_terminal q
  let x0 : ↥(selectedLayer (actualScheduledWords q 0)) := ⟨x.val, h0.symm.subset x.property⟩
  let y0 : ↥(selectedLayer (actualScheduledWords q 0)) := ⟨y.val, h0.symm.subset y.property⟩
  let fN : C(↥(safeCore actualU (q + 1)),
      ↥(selectedLayer (actualScheduledWords q (actualOwnerCount q)))) := {
    toFun := fun z => ⟨z.val, hN.symm.subset z.property⟩
    continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let backN : C(↥(selectedLayer (actualScheduledWords q (actualOwnerCount q))),
      ↥(safeCore actualU (q + 1))) := {
    toFun := fun z => ⟨z.val, hN.subset z.property⟩
    continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let back0 : C(↥(selectedLayer (actualScheduledWords q 0)), ↥(safeCore actualU q)) := {
    toFun := fun z => ⟨z.val, h0.subset z.property⟩
    continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let pN : Path
      (actualPrefixInclusion q 0 (actualOwnerCount q) (Nat.zero_le _) x0)
      (actualPrefixInclusion q 0 (actualOwnerCount q) (Nat.zero_le _) y0) :=
    p.map fN.continuous
  obtain ⟨r0, hr0⟩ := actual_prefix_path_replacement q hq (actualOwnerCount q)
    le_rfl x0 y0 pN
  let r : Path x y := r0.map back0.continuous
  have hm := hr0.map backN
  have hp : pN.map backN.continuous = p := by
    apply Path.ext
    funext t
    rfl
  have hr :
      (r0.map (actualPrefixInclusion q 0 (actualOwnerCount q) (Nat.zero_le _)).continuous).map
        backN.continuous = r.map (actualCoreSuccessorInclusion q).continuous := by
    apply Path.ext
    funext t
    rfl
  exact ⟨r, by simpa only [hp, hr] using hm⟩

/-- Full actual pi1 at EVERY old basepoint; no caller geometry or ordering
premise. This is the ordinary same-point core(q)→core(q+1) inclusion. -/
theorem all_q_actual_core_successor_inclusion_pi1_surjective
    (q : ℕ) (hq : 8 ≤ q) (base : ↥(safeCore actualU q)) :
    Function.Surjective
      (FundamentalGroup.mapOfEq (actualCoreSuccessorInclusion q)
        (show actualCoreSuccessorInclusion q base = actualCoreSuccessorInclusion q base from rfl)) := by
  intro g
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨r, hpr⟩ := all_q_actual_core_successor_path_replacement q hq base base p
  refine ⟨Path.Homotopic.Quotient.mk r, ?_⟩
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.cast_rfl_rfl]
  exact Path.Homotopic.Quotient.eq.mpr hpr.symm

/-- Internal SC propagation from an actual old core. The final all-q theorem
supplies its old-core input inductively from actual I8, not from a caller. -/
theorem actual_core_successor_simplyConnectedSpace_of_old
    (q : ℕ) (hq : 8 ≤ q) (hOld : SimplyConnectedSpace ↥(safeCore actualU q)) :
    SimplyConnectedSpace ↥(safeCore actualU (q + 1)) := by
  have hprefix : ∀ k : ℕ, k ≤ actualOwnerCount q →
      SimplyConnectedSpace ↥(selectedLayer (actualScheduledWords q k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [actual_scheduled_carrier_zero]
      exact hOld
    | succ k ih =>
      intro hk
      have hklt : k < actualOwnerCount q := by omega
      have hsc := actual_finite_macro_union_simplyConnectedSpace (q + 1)
        (actualScheduledWords q k) (actualOwnedWords q (actualOwnerAt q ⟨k, hklt⟩))
        (actual_scheduled_words_stops q k)
        (actual_owned_words_stops q (actualOwnerAt q ⟨k, hklt⟩))
        (ih (by omega)) (scheduled_macro_sc q hq ⟨k, hklt⟩)
        (scheduled_macro_attachment_pc q hq ⟨k, hklt⟩)
      rw [← scheduled_carrier_step q k hklt] at hsc
      exact hsc
  have hsc := hprefix (actualOwnerCount q) le_rfl
  rw [actual_scheduled_carrier_terminal] at hsc
  exact hsc

end RauzyN4.R148ActualAllQCoreSuccessor
end
end CompilationUnit6

section CompilationUnit7

/-!
UNCOMPILED workspace candidate, 2026-10-22. No Lean/lake/native/audit/lease
or N write. Actual I8 SC supplies the base. The complete actual active-owner
macro insertion gives SC at EVERY later whole safe core. Compact-loop
capture then contracts EVERY actual original-interior loop in a whole core
still contained in the original open interior. No interior-of-core SC is
assumed, and no local-ball/outside-side zero theorem is asserted.
-/

noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualAllQCoreSimplyConnected
open OriginalStopping AffineCylinderInteriors
open R148ActualSafeStoppingRemainders
open R148ActualHelperOwnerPartition R148ActualAllQCoreSuccessor
open R148ActualCofinalStoppingCores R148ActualCofinalCoreFundamentalGroups

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- The two existing APIs name the SAME complete actual safe core. -/
theorem actual_safeCore_eq_stoppingCore (q : ℕ) :
    safeCore (interior (planeTranslate 0)) q = stoppingCore q := rfl

/-- Every whole actual core from level eight is simply connected. No caller
list, geometry, old-core SC or successor-surjectivity premise remains. -/
theorem all_q_actual_safeCore_simplyConnectedSpace (q : ℕ) (hq : 8 ≤ q) :
    SimplyConnectedSpace ↥(safeCore (interior (planeTranslate 0)) q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  clear hq
  induction n with
  | zero =>
    simpa only [Nat.add_zero] using
      R148ActualSmallCorePi1Zero.actual_I8_safeCore_simplyConnectedSpace
  | succ n ih =>
    have hsc := actual_core_successor_simplyConnectedSpace_of_old
      (8 + n) (by omega) ih
    simpa only [Nat.add_succ, Nat.add_zero, actualU] using hsc

theorem all_q_actual_safeCore_pi1_zero
    (q : ℕ) (hq : 8 ≤ q) (x : ↥(safeCore (interior (planeTranslate 0)) q))
    (g : FundamentalGroup ↥(safeCore (interior (planeTranslate 0)) q) x) : g = 1 := by
  letI := all_q_actual_safeCore_simplyConnectedSpace q hq
  exact Subsingleton.elim _ _

/-- The genuine entire original OPEN interior is simply connected. Its loop
is unchanged at every parameter and its disk homotopy stays in an actual
whole safe core contained in the same original open interior. -/
theorem actual_original_open_interior_simplyConnectedSpace :
    SimplyConnectedSpace ↥(interior (planeTranslate 0)) := by
  letI : PathConnectedSpace ↥(interior (planeTranslate 0)) :=
    isPathConnected_iff_pathConnectedSpace.mp original_interior_isPathConnected
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, ?_⟩
  intro x γ
  obtain ⟨N, hN⟩ := loop_in_all_later_cores x γ
  let q : ℕ := max 8 N
  have hq8 : 8 ≤ q := Nat.le_max_left _ _
  have hqN : N ≤ q := Nat.le_max_right _ _
  obtain ⟨hx, γq, hvalues⟩ := hN q hqN
  let intoClosed : C(CoreInside q, ↥(safeCore (interior (planeTranslate 0)) q)) :=
    ContinuousMap.inclusion (by
      rw [actual_safeCore_eq_stoppingCore]
      exact interior_subset)
  let intoU : C(↥(safeCore (interior (planeTranslate 0)) q), OriginalInside) :=
    ContinuousMap.inclusion (safeCore_subset (interior (planeTranslate 0)) q)
  let γclosed : Path (intoClosed (coreBasepoint q x hx))
      (intoClosed (coreBasepoint q x hx)) := γq.map intoClosed.continuous
  letI := all_q_actual_safeCore_simplyConnectedSpace q hq8
  have H := (SimplyConnectedSpace.paths_homotopic γclosed
    (Path.refl (intoClosed (coreBasepoint q x hx)))).map intoU
  have hγ : γclosed.map intoU.continuous = γ := by
    apply Path.ext
    funext t
    change coreInclusion q (γq t) = γ t
    exact hvalues t
  have hrefl : (Path.refl (intoClosed (coreBasepoint q x hx))).map intoU.continuous =
      Path.refl x := by
    apply Path.ext
    funext t
    rfl
  rw [hγ, hrefl] at H
  exact H

/-- All actual global U basepoints/classes; native fundamental group,
not H1, a graph group, or a chosen set of generators. -/
theorem actual_original_open_interior_pi1_zero
    (x : ↥(interior (planeTranslate 0)))
    (g : FundamentalGroup ↥(interior (planeTranslate 0)) x) : g = 1 := by
  letI := actual_original_open_interior_simplyConnectedSpace
  exact Subsingleton.elim _ _

end RauzyN4.R148ActualAllQCoreSimplyConnected
end
end CompilationUnit7


section OpenDerivationUnit0

/-! Mainline consequences of the all-scale core proof.
No local boundary-point filling or three-ball conclusion is asserted.
All P0 cuts contain the complete cell interior; P0 need not be open. -/
noncomputable section
open Set Topology
namespace RauzyN4.MainlineOpenCellConsequences
open OriginalStopping AffineCylinderInteriors
open R148ActualAllQCoreSimplyConnected
open R148ActualStoppingCellOpenCutPi1Surjection
open R148ActualStoppingCellOpenCutPathControl
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem original_cell_interior_simplyConnected (b : Blocks) :
    SimplyConnectedSpace ↥(interior (planeCell b)) := by
  change IsSimplyConnected (interior (planeCell b))
  rw [planeCell_eq_planeCylinder, planeCylinder_interior_eq_image]
  exact (wordHomeomorph (word b)).isSimplyConnected_image.mpr
    actual_original_open_interior_simplyConnectedSpace

/-- Every point of the retained open cut joins a fixed genuine interior point.
The connector is obtained from the accepted small-path theorem and regular closure. -/
theorem open_cut_pathConnected (b : Blocks) (P0 : Set stablePlane)
    (hCP : planeCell b ⊆ P0) :
    PathConnectedSpace ↥(planeCell b ∩ interior P0) := by
  letI : SimplyConnectedSpace ↥(interior (planeCell b)) :=
    original_cell_interior_simplyConnected b
  let b0 : ↥(interior (planeCell b)) := Classical.choice
    (PathConnectedSpace.nonempty : Nonempty ↥(interior (planeCell b)))
  let inc := originalStopping_planeCell_open_cut_inclusion b P0 hCP
  have hj (x : ↥(planeCell b ∩ interior P0)) : Joined (inc b0) x := by
    obtain ⟨d, hd, hconnect⟩ :=
      originalStopping_planeCell_open_cut_controlled_connectors b P0
        x.val x.property 1 (by norm_num)
    have hxcl : x.val ∈ closure (interior (planeCell b)) := by
      rw [planeCell_regular_closed]
      exact x.property.1
    obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.mp hxcl d hd
    let zi : ↥(interior (planeCell b)) := ⟨z, hz⟩
    obtain ⟨c, _⟩ := hconnect (inc zi) (by change dist z x.val < d; rw [dist_comm]; exact hzx)
    exact ⟨((PathConnectedSpace.somePath b0 zi).map inc.continuous).trans c.symm⟩
  exact { nonempty := ⟨inc b0⟩, joined := fun x y => (hj x).symm.trans (hj y) }

/-- Complete retained open cuts are simply connected at ALL their basepoints.
This consumes the actual all-q interior theorem and the existing actual inclusion surjection. -/
theorem original_cell_open_cut_simplyConnected
    (b : Blocks) (P0 : Set stablePlane) (hCP : planeCell b ⊆ P0) :
    SimplyConnectedSpace ↥(planeCell b ∩ interior P0) := by
  letI : SimplyConnectedSpace ↥(interior (planeCell b)) :=
    original_cell_interior_simplyConnected b
  letI := open_cut_pathConnected b P0 hCP
  let b0 : ↥(interior (planeCell b)) := Classical.choice
    (PathConnectedSpace.nonempty : Nonempty ↥(interior (planeCell b)))
  let inc := originalStopping_planeCell_open_cut_inclusion b P0 hCP
  have hz (g : FundamentalGroup ↥(planeCell b ∩ interior P0) (inc b0)) : g = 1 := by
    obtain ⟨a, rfl⟩ := originalStopping_planeCell_open_cut_pi1_surjective b P0 hCP b0 g
    have ha : a = 1 := Subsingleton.elim _ _
    rw [ha, map_one]
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, ?_⟩
  intro x γ
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (inc b0) x
  have hg : (Path.Homotopic.Quotient.mk γ : FundamentalGroup ↥(planeCell b ∩ interior P0) x) =
      (1 : FundamentalGroup ↥(planeCell b ∩ interior P0) x) := by
    have h := congrArg e (hz (e.symm (Path.Homotopic.Quotient.mk γ)))
    simpa only [e.apply_symm_apply, map_one] using h
  exact Path.Homotopic.Quotient.eq.mp hg

/-- The exact original circle extends in the retained open cut, with no supplied disk. -/
theorem original_cell_open_cut_exact_circle_filling
    (b : Blocks) (P0 : Set stablePlane) (hCP : planeCell b ⊆ P0)
    (f : C(PathDisk.Sphere, ↥(planeCell b ∩ interior P0))) :
    ∃ F : C(PathDisk.Disk, ↥(planeCell b ∩ interior P0)),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f := by
  letI := original_cell_open_cut_simplyConnected b P0 hCP
  let p := ControlledCircle.spherePath f
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl _)
  refine ⟨PathDisk.filling (show p.Homotopic (Path.refl _) from ⟨H⟩), ?_⟩
  rw [PathDisk.filling_boundary, ControlledCircle.boundary_of_spherePath]

end RauzyN4.MainlineOpenCellConsequences
end
end OpenDerivationUnit0

section OpenDerivationUnit1

/-! Generalized finite-port proof, extracted from the existing actual closed-cell
module. The only new use is for retained OPEN pieces. The segmentation input
is an actual endpoint-fixed homotopy, not merely a nerve or H1 certificate. -/
noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.MainlineFinitePortGenerators
set_option backward.isDefEq.respectTransparency false
open R148ActualFinitePairPathComponents
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {X : Type*} [TopologicalSpace X] {J : Type*}
variable {piece : J → Set X} [hSC : ∀ i, SimplyConnectedSpace ↥(piece i)]

private abbrev Whole (S : Set J) := ↥(⋃ b ∈ S, piece b)
private abbrev Member (S : Set J) := {b : J // b ∈ S}

private def center {S : Set J} (b : Member S) : ↥(piece b.val) := by
  letI : SimplyConnectedSpace ↥(piece b.val) :=
    hSC b.val
  exact Classical.choice (PathConnectedSpace.nonempty : Nonempty ↥(piece b.val))

private def cellInclusion {S : Set J} (b : Member S) :
    C(↥(piece b.val), Whole (piece := piece) S) := {
  toFun := fun x => ⟨x.val, mem_iUnion₂.mpr ⟨b.val, b.property, x.property⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _ }

/- Only cells in the ACTUAL base path component are used. No connectedness
of the whole union or classifier for its components is a premise. -/
private abbrev Vertex {S : Set J} (base : Whole (piece := piece) S) :=
  {b : Member S // Joined base (cellInclusion b (center b))}

private def anchor {S : Set J} {base : Whole (piece := piece) S} (b : Vertex base) :
    Path base (cellInclusion b.val (center b.val)) := b.property.somePath

private def cellSpoke {S : Set J} {base : Whole (piece := piece) S} (b : Vertex base)
    (x : Whole (piece := piece) S) (hx : (x : X) ∈ piece b.val.val) :
    Path (center b.val) (⟨x.val, hx⟩ : ↥(piece b.val.val)) := by
  letI : SimplyConnectedSpace ↥(piece b.val.val) :=
    hSC b.val.val
  exact PathConnectedSpace.somePath _ _

private def spoke {S : Set J} {base : Whole (piece := piece) S} (b : Vertex base)
    (x : Whole (piece := piece) S) (hx : (x : X) ∈ piece b.val.val) :
    Path (cellInclusion b.val (center b.val)) x :=
  (cellSpoke b x hx).map (cellInclusion b.val).continuous

private def travel {S : Set J} {base : Whole (piece := piece) S} (b : Vertex base)
    (x : Whole (piece := piece) S) (hx : (x : X) ∈ piece b.val.val) : Path base x :=
  (anchor b).trans (spoke b x hx)

private abbrev Pair {S : Set J} {base : Whole (piece := piece) S} (b c : Vertex base) :=
  ↥(piece b.val.val ∩ piece c.val.val)

private abbrev Edge {S : Set J} (base : Whole (piece := piece) S) :=
  Σ b : Vertex base, Σ c : Vertex base, ZerothHomotopy (Pair b c)

private def pairRepresentative {S : Set J} {base : Whole (piece := piece) S}
    (b c : Vertex base) (k : ZerothHomotopy (Pair b c)) : Pair b c :=
  componentRepresentative k

private def pairInclusion {S : Set J} {base : Whole (piece := piece) S}
    (b c : Vertex base) : C(Pair b c, Whole (piece := piece) S) := {
  toFun := fun x => ⟨x.val,
    mem_iUnion₂.mpr ⟨b.val.val, b.val.property, x.property.1⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _ }

private def edgeLoop {S : Set J} {base : Whole (piece := piece) S} (e : Edge base) : Path base base :=
  let x := pairRepresentative e.1 e.2.1 e.2.2
  let xY := pairInclusion e.1 e.2.1 x
  (travel e.1 xY x.property.1).trans (travel e.2.1 xY x.property.2).symm

private abbrev BaseVertex {S : Set J} (base : Whole (piece := piece) S) :=
  {b : Vertex base // (base : X) ∈ piece b.val.val}

private abbrev Generator {S : Set J} (base : Whole (piece := piece) S) :=
  BaseVertex base ⊕ Edge base

private def generatorLoop {S : Set J} {base : Whole (piece := piece) S} :
    Generator base → Path base base
  | .inl b => travel b.val base b.property
  | .inr e => edgeLoop e

private def generatorMap {S : Set J} {base : Whole (piece := piece) S} :
    FreeGroup (Generator base) →* FundamentalGroup (Whole (piece := piece) S) base :=
  FreeGroup.lift (fun j => Path.Homotopic.Quotient.mk (generatorLoop j))

private def generated {S : Set J} {base : Whole (piece := piece) S} :
    Subgroup (FundamentalGroup (Whole (piece := piece) S) base) := (generatorMap (base := base)).range

private theorem generator_mem {S : Set J} {base : Whole (piece := piece) S} (j : Generator base) :
    Path.Homotopic.Quotient.mk (generatorLoop j) ∈ generated (base := base) := by
  exact ⟨FreeGroup.of j, FreeGroup.lift_apply_of⟩

/-! Actual path-quotient algebra. Multiplication in FundamentalGroup is
reverse path composition, so its order is kept explicit. -/
private theorem subgroup_trans_mem {X : Type*} [TopologicalSpace X] {base : X}
    (H : Subgroup (FundamentalGroup X base))
    {p q : FundamentalGroup X base} (hp : p ∈ H) (hq : q ∈ H) : p.trans q ∈ H :=
  H.mul_mem hq hp

private theorem quotient_reverse_trans {X : Type*} [TopologicalSpace X]
    {a b c : X} (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]
  rfl

private theorem quotient_cancel_middle {X : Type*} [TopologicalSpace X]
    {a b c d : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) (r : Path.Homotopic.Quotient b d) :
    (p.trans q).trans (q.symm.trans r) = p.trans r := by
  calc
    _ = p.trans ((q.trans q.symm).trans r) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = p.trans r := by
      rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

private theorem quotient_cancel_back {X : Type*} [TopologicalSpace X]
    {a b c d : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient c b) (r : Path.Homotopic.Quotient b d) :
    (p.trans q.symm).trans (q.trans r) = p.trans r := by
  calc
    _ = p.trans ((q.symm.trans q).trans r) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = p.trans r := by
      rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

private theorem cell_path_spokes {S : Set J} {base : Whole (piece := piece) S}
    (b : Vertex base) {x y : Whole (piece := piece) S}
    (hx : (x : X) ∈ piece b.val.val)
    (hy : (y : X) ∈ piece b.val.val)
    (p : Path x y) (hp : ∀ t : I, (p t : X) ∈ piece b.val.val) :
    Path.Homotopic.Quotient.mk p =
      (Path.Homotopic.Quotient.mk (spoke b x hx)).symm.trans
        (Path.Homotopic.Quotient.mk (spoke b y hy)) := by
  letI : SimplyConnectedSpace ↥(piece b.val.val) :=
    hSC b.val.val
  let pc : Path (⟨x.val, hx⟩ : ↥(piece b.val.val)) ⟨y.val, hy⟩ := {
    toFun := fun t => ⟨(p t).val, hp t⟩
    continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun z : Whole (piece := piece) S => z.val) p.source)
    target' := Subtype.ext (congrArg (fun z : Whole (piece := piece) S => z.val) p.target) }
  let pm : Path x y := pc.map (cellInclusion b.val).continuous
  let qm : Path x y :=
    ((cellSpoke b x hx).symm.trans (cellSpoke b y hy)).map
      (cellInclusion b.val).continuous
  have hmapped : pm.Homotopic qm :=
    (SimplyConnectedSpace.paths_homotopic pc
      ((cellSpoke b x hx).symm.trans (cellSpoke b y hy))).map (cellInclusion b.val)
  have hpm : pm = p := by
    apply Path.ext
    funext t
    rfl
  have htrans : qm =
      ((cellSpoke b x hx).symm.map (cellInclusion b.val).continuous).trans
        (spoke b y hy) :=
    Path.map_trans (cellSpoke b x hx).symm (cellSpoke b y hy)
      (cellInclusion b.val).continuous
  have hsymm : (cellSpoke b x hx).symm.map (cellInclusion b.val).continuous =
      (spoke b x hx).symm :=
    (Path.map_symm (cellSpoke b x hx) (cellInclusion b.val).continuous).symm
  have hqm : qm = (spoke b x hx).symm.trans (spoke b y hy) :=
    htrans.trans (congrArg
      (fun r : Path x (cellInclusion b.val (center b.val)) =>
        r.trans (spoke b y hy)) hsymm)
  calc
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk pm :=
      congrArg (fun r : Path x y => Path.Homotopic.Quotient.mk r) hpm.symm
    _ = Path.Homotopic.Quotient.mk qm := Path.Homotopic.Quotient.eq.mpr hmapped
    _ = Path.Homotopic.Quotient.mk ((spoke b x hx).symm.trans (spoke b y hy)) :=
      congrArg (fun r : Path x y => Path.Homotopic.Quotient.mk r) hqm
    _ = (Path.Homotopic.Quotient.mk (spoke b x hx)).symm.trans
        (Path.Homotopic.Quotient.mk (spoke b y hy)) := by
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]

private theorem cell_path_travel {S : Set J} {base : Whole (piece := piece) S}
    (b : Vertex base) {x y : Whole (piece := piece) S}
    (hx : (x : X) ∈ piece b.val.val)
    (hy : (y : X) ∈ piece b.val.val)
    (p : Path x y) (hp : ∀ t : I, (p t : X) ∈ piece b.val.val) :
    Path.Homotopic.Quotient.mk p =
      (Path.Homotopic.Quotient.mk (travel b x hx)).symm.trans
        (Path.Homotopic.Quotient.mk (travel b y hy)) := by
  rw [cell_path_spokes b hx hy p hp]
  simp only [travel, Path.Homotopic.Quotient.mk_trans]
  rw [quotient_reverse_trans, quotient_cancel_back]

private def transition {S : Set J} {base : Whole (piece := piece) S} (b c : Vertex base)
    (x : Whole (piece := piece) S) (hb : (x : X) ∈ piece b.val.val)
    (hc : (x : X) ∈ piece c.val.val) : FundamentalGroup (Whole (piece := piece) S) base :=
  (Path.Homotopic.Quotient.mk (travel b x hb)).trans
    (Path.Homotopic.Quotient.mk (travel c x hc)).symm

/- A transition at ANY actual contact point has the same based class as
the generator at its real whole-pair path component representative. -/
private theorem transition_mem {S : Set J} {base : Whole (piece := piece) S}
    (b c : Vertex base) (x : Whole (piece := piece) S)
    (hb : (x : X) ∈ piece b.val.val)
    (hc : (x : X) ∈ piece c.val.val) :
    transition b c x hb hc ∈ generated (base := base) := by
  let xc : Pair b c := ⟨x.val, hb, hc⟩
  let k : ZerothHomotopy (Pair b c) := ZerothHomotopy.mk xc
  let r : Pair b c := pairRepresentative b c k
  have hr : Joined r xc :=
    (joined_to_componentRepresentative k xc rfl).symm
  let connector : Path (pairInclusion b c r) x :=
    hr.somePath.map (pairInclusion b c).continuous
  have hcb (t : I) : (connector t : X) ∈ piece b.val.val :=
    (hr.somePath t).property.1
  have hcc (t : I) : (connector t : X) ∈ piece c.val.val :=
    (hr.somePath t).property.2
  have tb : Path.Homotopic.Quotient.mk (travel b x hb) =
      (Path.Homotopic.Quotient.mk (travel b (pairInclusion b c r) r.property.1)).trans
        (Path.Homotopic.Quotient.mk connector) := by
    have h := cell_path_travel b r.property.1 hb connector hcb
    calc
      _ = (Path.Homotopic.Quotient.mk (travel b (pairInclusion b c r) r.property.1)).trans
            ((Path.Homotopic.Quotient.mk (travel b (pairInclusion b c r) r.property.1)).symm.trans
              (Path.Homotopic.Quotient.mk (travel b x hb))) := by
        rw [← Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      _ = _ := by rw [← h]
  have tc : Path.Homotopic.Quotient.mk (travel c x hc) =
      (Path.Homotopic.Quotient.mk (travel c (pairInclusion b c r) r.property.2)).trans
        (Path.Homotopic.Quotient.mk connector) := by
    have h := cell_path_travel c r.property.2 hc connector hcc
    calc
      _ = (Path.Homotopic.Quotient.mk (travel c (pairInclusion b c r) r.property.2)).trans
            ((Path.Homotopic.Quotient.mk (travel c (pairInclusion b c r) r.property.2)).symm.trans
              (Path.Homotopic.Quotient.mk (travel c x hc))) := by
        rw [← Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      _ = _ := by rw [← h]
  have he : transition b c x hb hc =
      Path.Homotopic.Quotient.mk (edgeLoop ⟨b, c, k⟩) := by
    change (Path.Homotopic.Quotient.mk (travel b x hb)).trans
        (Path.Homotopic.Quotient.mk (travel c x hc)).symm = _
    rw [tb, tc, quotient_reverse_trans, quotient_cancel_middle]
    rfl
  rw [he]
  exact generator_mem (.inr ⟨b, c, k⟩)

private def normalized {S : Set J} {base : Whole (piece := piece) S}
    {x y : Whole (piece := piece) S} (b c : Vertex base)
    (hx : (x : X) ∈ piece b.val.val)
    (hy : (y : X) ∈ piece c.val.val) (p : Path x y) :
    FundamentalGroup (Whole (piece := piece) S) base :=
  ((Path.Homotopic.Quotient.mk (travel b x hx)).trans
    (Path.Homotopic.Quotient.mk p)).trans
      (Path.Homotopic.Quotient.mk (travel c y hy)).symm

private theorem normalized_cell_mem {S : Set J} {base : Whole (piece := piece) S}
    {x y : Whole (piece := piece) S} (b c d : Vertex base)
    (hx : (x : X) ∈ piece b.val.val)
    (hy : (y : X) ∈ piece c.val.val)
    (px : (x : X) ∈ piece d.val.val)
    (py : (y : X) ∈ piece d.val.val)
    (p : Path x y) (hp : ∀ t : I, (p t : X) ∈ piece d.val.val) :
    normalized b c hx hy p ∈ generated (base := base) := by
  have he : normalized b c hx hy p =
      (transition b d x hx px).trans (transition d c y py hy) := by
    unfold normalized transition
    rw [cell_path_travel d px py p hp]
    simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [he]
  exact subgroup_trans_mem _ (transition_mem b d x hx px) (transition_mem d c y py hy)

private theorem normalized_trans {S : Set J} {base : Whole (piece := piece) S}
    {x y z : Whole (piece := piece) S} (b c d : Vertex base)
    (hx : (x : X) ∈ piece b.val.val)
    (hy : (y : X) ∈ piece c.val.val)
    (hz : (z : X) ∈ piece d.val.val)
    (p : Path x y) (q : Path y z) :
    normalized b d hx hz (p.trans q) =
      (normalized b c hx hy p).trans (normalized c d hy hz q) := by
  unfold normalized
  rw [Path.Homotopic.Quotient.mk_trans]
  symm
  calc
    _ = ((Path.Homotopic.Quotient.mk (travel b x hx)).trans
          (Path.Homotopic.Quotient.mk p)).trans
        ((Path.Homotopic.Quotient.mk (travel c y hy)).symm.trans
          ((Path.Homotopic.Quotient.mk (travel c y hy)).trans
            ((Path.Homotopic.Quotient.mk q).trans
              (Path.Homotopic.Quotient.mk (travel d z hz)).symm))) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = _ := by
      rw [← Path.Homotopic.Quotient.trans_assoc
          (Path.Homotopic.Quotient.mk (travel c y hy)).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      simp only [Path.Homotopic.Quotient.trans_assoc]

private theorem normalized_concat_mem {S : Set J} {base : Whole (piece := piece) S} {n : ℕ}
    (v : Fin (n + 1) → Whole (piece := piece) S)
    (P : (j : Fin n) → Path (v j.castSucc) (v j.succ))
    (owners : Fin n → Vertex base)
    (hp : ∀ j, ∀ t : I, (P j t : X) ∈ piece (owners j).val.val)
    (b c : Vertex base)
    (hb : (v 0 : X) ∈ piece b.val.val)
    (hc : (v (Fin.last n) : X) ∈ piece c.val.val) :
    normalized b c hb hc (Path.concat v P) ∈ generated (base := base) := by
  induction n generalizing b c with
  | zero =>
      rw [Path.concat_zero]
      simp only [normalized, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl]
      change transition b c (v 0) hb hc ∈ generated (base := base)
      exact transition_mem b c (v 0) hb hc
  | succ n ih =>
      let d : Vertex base := owners (Fin.last n)
      have hd : (v (Fin.last n).castSucc : X) ∈ piece d.val.val := by
        have h := hp (Fin.last n) 0
        rw [(P (Fin.last n)).source] at h
        exact h
      have hd' : (v (Fin.last n).succ : X) ∈ piece d.val.val := by
        have h := hp (Fin.last n) 1
        rw [(P (Fin.last n)).target] at h
        exact h
      rw [Path.concat_succ, normalized_trans b d c hb hd hc]
      apply subgroup_trans_mem
      · exact ih (v := v ∘ Fin.castSucc) (P := fun j => P j.castSucc)
          (owners := fun j => owners j.castSucc) (hp := fun j t => hp j.castSucc t)
          (b := b) (c := d) (hb := hb) (hc := hd)
      · exact normalized_cell_mem d c d hd hc hd hd' (P (Fin.last n))
          (hp (Fin.last n))

private def vertexOfPoint {S : Set J} {base x : Whole (piece := piece) S}
    (b : Member S) (hx : (x : X) ∈ piece b.val)
    (hj : Joined base x) : Vertex base := by
  letI : SimplyConnectedSpace ↥(piece b.val) :=
    hSC b.val
  let p : Path x (cellInclusion b (center b)) :=
    (PathConnectedSpace.somePath (⟨x.val, hx⟩ : ↥(piece b.val)) (center b)).map
      (cellInclusion b).continuous
  exact ⟨b, hj.trans ⟨p⟩⟩

private theorem normalized_pathCast {S : Set J} {base : Whole (piece := piece) S}
    {x y x' y' : Whole (piece := piece) S} (b c : Vertex base)
    (hx : (x : X) ∈ piece b.val.val)
    (hy : (y : X) ∈ piece c.val.val)
    (hx' : (x' : X) ∈ piece b.val.val)
    (hy' : (y' : X) ∈ piece c.val.val)
    (p : Path x y) (h0 : x' = x) (h1 : y' = y) :
    normalized b c hx' hy' (p.cast h0 h1) = normalized b c hx hy p := by
  subst x'
  subst y'
  rfl

private theorem segmented_loop_mem {S : Set J} {base : Whole (piece := piece) S}
    (p : Path base base) (n : ℕ) (s : Fin (n + 2) → I)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (n + 1)) = 1)
    (hsegments : ∀ j : Fin (n + 1), ∃ b ∈ S,
      ∀ t : I, (p.subpath (s j.castSucc) (s j.succ) t : X) ∈ piece b) :
    Path.Homotopic.Quotient.mk p ∈ generated (base := base) := by
  classical
  obtain ⟨b0, hb0, hbase0⟩ := mem_iUnion₂.mp base.property
  let v0 : Vertex base := vertexOfPoint ⟨b0, hb0⟩ hbase0 (Joined.refl base)
  let v : Fin (n + 2) → Whole (piece := piece) S := fun j => p (s j)
  let P : (j : Fin (n + 1)) → Path (v j.castSucc) (v j.succ) :=
    fun j => p.subpath (s j.castSucc) (s j.succ)
  have howners (j : Fin (n + 1)) :
      ∃ b : Vertex base, ∀ t : I, (P j t : X) ∈ piece b.val.val := by
    obtain ⟨b, hb, hP⟩ := hsegments j
    have hx : (v j.castSucc : X) ∈ piece b := by
      have ht := hP 0
      rw [(P j).source] at ht
      exact ht
    have hj : Joined base (v j.castSucc) :=
      ⟨(p.subpath 0 (s j.castSucc)).cast p.source.symm rfl⟩
    exact ⟨vertexOfPoint ⟨b, hb⟩ hx hj, hP⟩
  let owners (j : Fin (n + 1)) : Vertex base := Classical.choose (howners j)
  have hp (j : Fin (n + 1)) (t : I) :
      (P j t : X) ∈ piece (owners j).val.val :=
    Classical.choose_spec (howners j) t
  have h0 : base = v 0 := by
    change base = p (s 0)
    rw [hs0, p.source]
  have h1 : base = v (Fin.last (n + 1)) := by
    change base = p (s (Fin.last (n + 1)))
    rw [hs1, p.target]
  have hx : (v 0 : X) ∈ piece v0.val.val := by rw [← h0]; exact hbase0
  have hy : (v (Fin.last (n + 1)) : X) ∈ piece v0.val.val := by
    rw [← h1]
    exact hbase0
  let cat : Path (v 0) (v (Fin.last (n + 1))) := Path.concat v P
  let cat' : Path base base := cat.cast h0 h1
  have hn := normalized_concat_mem v P owners hp v0 v0 hx hy
  have hn' : normalized v0 v0 hbase0 hbase0 cat' ∈ generated (base := base) := by
    change normalized v0 v0 hbase0 hbase0 (cat.cast h0 h1) ∈ generated (base := base)
    rw [normalized_pathCast v0 v0 hx hy hbase0 hbase0 cat h0 h1]
    exact hn
  have htotal : (p.subpath (s 0) (s (Fin.last (n + 1)))).cast h0 h1 = p := by
    apply Path.ext
    funext t
    change p.subpath (s 0) (s (Fin.last (n + 1))) t = p t
    rw [hs0, hs1]
    exact congrArg (fun q : Path (p 0) (p 1) => q t) (Path.subpath_zero_one p)
  let Hcat : cat'.Homotopy p :=
    ((Path.Homotopy.concatSubpath p s).pathCast h0 h1).cast rfl htotal
  have hcat : Path.Homotopic.Quotient.mk cat' = Path.Homotopic.Quotient.mk p :=
    Path.Homotopic.Quotient.eq.mpr ⟨Hcat⟩
  have hnP : normalized v0 v0 hbase0 hbase0 p ∈ generated (base := base) := by
    unfold normalized at hn' ⊢
    rw [hcat] at hn'
    exact hn'
  let g : FundamentalGroup (Whole (piece := piece) S) base :=
    Path.Homotopic.Quotient.mk (travel v0 base hbase0)
  have hg : g ∈ generated (base := base) := generator_mem (.inl ⟨v0, hbase0⟩)
  have hm := subgroup_trans_mem (generated (base := base))
    (subgroup_trans_mem (generated (base := base))
      ((generated (base := base)).inv_mem hg) hnP) hg
  have he : (g.symm.trans (normalized v0 v0 hbase0 hbase0 p)).trans g =
      Path.Homotopic.Quotient.mk p := by
    unfold normalized
    change (g.symm.trans ((g.trans (Path.Homotopic.Quotient.mk p)).trans g.symm)).trans g = _
    calc
      _ = (g.symm.trans g).trans
            ((Path.Homotopic.Quotient.mk p).trans (g.symm.trans g)) := by
        simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = _ := by
        rw [Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  have hm' : (g.symm.trans (normalized v0 v0 hbase0 hbase0 p)).trans g ∈
      generated (base := base) := by
    simpa only [FundamentalGroup.inv_def] using hm
  rw [he] at hm'
  exact hm'


/-- Finite indexing and actual pair path-component finiteness suffice. -/
private theorem generators_finite [Finite J]
    [hPair : ∀ i j : J, Finite (ZerothHomotopy ↥(piece i ∩ piece j))]
    (S : Set J) (base : Whole (piece := piece) S) : Finite (Generator base) := by
  letI : ∀ b c : Vertex base, Finite (ZerothHomotopy (Pair b c)) :=
    fun b c => hPair b.val.val c.val.val
  infer_instance

/-- The actual fundamental group is a quotient of a finitely generated free group.
No open-cover theorem is substituted for the supplied closed-cover segmentation. -/
theorem finite_port_generators_surjective [Finite J]
    [hPair : ∀ i j : J, Finite (ZerothHomotopy ↥(piece i ∩ piece j))]
    (S : Set J) (base : ↥(⋃ i ∈ S, piece i))
    (hseg : ∀ p : Path base base,
      ∃ q : Path base base, p.Homotopic q ∧
        ∃ n : ℕ, ∃ s : Fin (n + 2) → I,
          s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
          ∀ j : Fin (n + 1), ∃ i ∈ S,
            ∀ t : I, (q.subpath (s j.castSucc) (s j.succ) t : X) ∈ piece i) :
    ∃ (n : ℕ) (loops : Fin n → Path base base),
      Function.Surjective
        (FreeGroup.lift (β := FundamentalGroup (↥(⋃ i ∈ S, piece i)) base)
          (fun j => (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥(⋃ i ∈ S, piece i) base))) := by
  classical
  have hsurj : Function.Surjective (generatorMap (base := base)) := by
    intro g
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    obtain ⟨q, hpq, n, s, hs0, hs1, hs⟩ := hseg p
    have hq := segmented_loop_mem q n s hs0 hs1 hs
    have he := Path.Homotopic.Quotient.eq.mpr hpq
    rw [he]
    exact hq
  letI : Finite (Generator base) := generators_finite S base
  letI : Fintype (Generator base) := Fintype.ofFinite (Generator base)
  let n : ℕ := Fintype.card (Generator base)
  let e : Fin n ≃ Generator base := (Fintype.equivFin (Generator base)).symm
  let loops : Fin n → Path base base := fun j => generatorLoop (e j)
  let f : FreeGroup (Fin n) →* FundamentalGroup (Whole (piece := piece) S) base :=
    FreeGroup.lift (fun j => Path.Homotopic.Quotient.mk (loops j))
  have he : f.comp (FreeGroup.map e.symm) = generatorMap (base := base) := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of,
      f, generatorMap, loops, e.apply_symm_apply]
  refine ⟨n, loops, ?_⟩
  intro g
  obtain ⟨w, hw⟩ := hsurj g
  refine ⟨FreeGroup.map e.symm w, ?_⟩
  exact (DFunLike.congr_fun he w).trans hw

end RauzyN4.MainlineFinitePortGenerators
end
end OpenDerivationUnit1

section OpenDerivationUnit2

/-! Actual finite OPEN unions, not the earlier closed-union theorem.
Scope: any finite subfamily of the complete stopping cells of the original
central tile at one threshold. Arbitrary translated full-space families
require their own source-binding theorem and are not silently included. -/
noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.MainlineActualOpenUnion
open OriginalStopping
open MainlineOpenCellConsequences MainlineFinitePortGenerators
open R148AllActualOpenPortComponents R148AllThresholdSingleCellPathSegmentation
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem finite_stopping_open_union_pi1_generators
    (level : ℕ) (S : Finset Blocks) (hS : ∀ b ∈ S, StopsAt level b)
    (base : ↥(interior (⋃ b ∈ S, planeCell b))) :
    ∃ (n : ℕ) (loops : Fin n → Path base base),
      Function.Surjective
        (FreeGroup.lift
          (β := FundamentalGroup ↥(interior (⋃ b ∈ S, planeCell b)) base)
          (fun j => (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥(interior (⋃ b ∈ S, planeCell b)) base))) := by
  classical
  let P0 : Set stablePlane := ⋃ b ∈ S, planeCell b
  let piece : ↥S → Set stablePlane := fun b => planeCell b.val ∩ interior P0
  have hCP (b : ↥S) : planeCell b.val ⊆ P0 := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨b.val, b.property, hx⟩
  letI : ∀ b : ↥S, SimplyConnectedSpace ↥(piece b) := fun b =>
    original_cell_open_cut_simplyConnected b.val P0 (hCP b)
  letI : ∀ b c : ↥S, Finite (ZerothHomotopy ↥(piece b ∩ piece c)) := by
    intro b c
    have hf := (all_threshold_actual_open_pair_components_finite level b.val c.val
      (hS b.val b.property) (hS c.val c.property) P0
      (Set.union_subset (hCP b) (hCP c))).1
    have he : piece b ∩ piece c =
        (planeCell b.val ∩ planeCell c.val) ∩ interior P0 := by
      ext x
      simp only [piece, Set.mem_inter_iff]
      tauto
    rw [he]
    exact hf
  have hcover : (⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b) =
      interior P0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, _, hb⟩ := Set.mem_iUnion₂.mp hx
      exact hb.2
    · intro hx
      obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (interior_subset hx)
      exact Set.mem_iUnion₂.mpr ⟨⟨b, hb⟩, Set.mem_univ _, ⟨hxb, hx⟩⟩
  have hseg (b0 : ↥(⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b))
      (γ : Path b0 b0) :
      ∃ q : Path b0 b0, γ.Homotopic q ∧
        ∃ n : ℕ, ∃ s : Fin (n + 2) → I,
          s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
          ∀ j : Fin (n + 1), ∃ b ∈ (Set.univ : Set ↥S),
            ∀ t : I, (q.subpath (s j.castSucc) (s j.succ) t : stablePlane) ∈ piece b := by
    let Y : Set stablePlane := ⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b
    let inc : C(↥Y, ↥P0) := {
      toFun := fun x => ⟨x.val, interior_subset (hcover.subset x.property)⟩
      continuous_toFun := continuous_subtype_val.subtype_mk _ }
    let p : Path (inc b0) (inc b0) := γ.map inc.continuous
    obtain ⟨q, H, n, s, _hs, hs0, hs1, hpieces, hH⟩ :=
      all_threshold_finite_cell_open_region_path_segmentation level S hS
        (interior P0) isOpen_interior (inc b0) (inc b0) p
        (fun t => hcover.subset (γ t).property)
    have hqY (t : I) : q t ∈ Y := by
      have h := (hH (1,t)).2
      rw [H.apply_one] at h
      exact hcover.symm.subset h
    let qY : Path b0 b0 := {
      toFun := fun t => ⟨q t, hqY t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
    let HY : γ.Homotopy qY := {
      toFun := fun z => ⟨H z, hcover.symm.subset (hH z).2⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (H.apply_zero t)
      map_one_left := fun t => Subtype.ext (H.apply_one t)
      prop' := fun u t ht => Subtype.ext (H.prop' u t ht) }
    refine ⟨qY, ⟨HY⟩, n, s, hs0, hs1, ?_⟩
    intro j
    obtain ⟨b, hb, hp⟩ := hpieces j
    refine ⟨⟨b, hb⟩, Set.mem_univ _, ?_⟩
    intro t
    exact hp ⟨t, rfl⟩
  have hmain : ∀ b0 : ↥(⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b),
      ∃ (n : ℕ) (loops : Fin n → Path b0 b0),
        Function.Surjective
          (FreeGroup.lift
            (β := FundamentalGroup
              ↥(⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b) b0)
            (fun j => (Path.Homotopic.Quotient.mk (loops j) :
              FundamentalGroup
                ↥(⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b) b0))) := by
    intro b0
    exact finite_port_generators_surjective (piece := piece) Set.univ b0 (hseg b0)
  rw [hcover] at hmain
  exact hmain base

end RauzyN4.MainlineActualOpenUnion
end
end OpenDerivationUnit2

section OriginalGTFixture
/-!
GT stage 02: anonymous full-Pi acceptance fixture for every public theorem
in the frozen 17-module R148GT actual all-q core/open-interior DAG.
Generated statically; no Lean, lake, native, audit, lease, or N-tree action
was performed by this author. Data has zero public theorems but remains imported.
-/

noncomputable section
open RauzyN4
open Set Topology
open scoped Classical
namespace RauzyN4.R148GTActualAllPublicTargets02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

section R148WholeCutFrameData
open R148GIOrderedHistoryData R148WholeCutFrameFinite

end R148WholeCutFrameData

section R148WholeCutFrameCertificates
open _root_.RauzyN4.R148WholeCutFrameCertificates
open OriginalStopping R148GIOrderedHistoryData R148OrderedContextStep
open R148EqualityTailData R148WholeCutFrameFinite R148WholeCutFrameData

-- 01: RauzyN4.R148WholeCutFrameCertificates.raw_rows_checked_all
example :
  ∀ (i : OrderedContextId), rawRowCheck i
  := @RauzyN4.R148WholeCutFrameCertificates.raw_rows_checked_all

-- 02: RauzyN4.R148WholeCutFrameCertificates.saturated_next
example :
  ∀ (i : OrderedContextId) (a : Bool)
    (hi : saturated i), saturated (orderedContextNext i a)
  := @RauzyN4.R148WholeCutFrameCertificates.saturated_next

-- 03: RauzyN4.R148WholeCutFrameCertificates.cutGuard_has_cutId
example :
  ∀ (i : OrderedContextId) (hi : cutGuard i), ∃ k : CutId, cutRow k = i
  := @RauzyN4.R148WholeCutFrameCertificates.cutGuard_has_cutId

-- 04: RauzyN4.R148WholeCutFrameCertificates.outputGuard_has_outputId
example :
  ∀ (i : OrderedContextId) (c : Fin 4)
    (hi : outputGuard i c), ∃ o : OutputId, outputRow o = i ∧ outputColour o = c
  := @RauzyN4.R148WholeCutFrameCertificates.outputGuard_has_outputId

-- 05: RauzyN4.R148WholeCutFrameCertificates.saturated_eight_bits
example :
  ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool,
    saturated (rawRead [a0,a1,a2,a3,a4,a5,a6,a7])
  := @RauzyN4.R148WholeCutFrameCertificates.saturated_eight_bits

-- 06: RauzyN4.R148WholeCutFrameCertificates.saturated_length_eight
example :
  ∀ (w : List Bool) (h : w.length = 8), saturated (rawRead w)
  := @RauzyN4.R148WholeCutFrameCertificates.saturated_length_eight

-- 07: RauzyN4.R148WholeCutFrameCertificates.saturated_fold
example :
  ∀ (w : List Bool) (i : OrderedContextId)
    (hi : saturated i), saturated (w.foldl orderedContextNext i)
  := @RauzyN4.R148WholeCutFrameCertificates.saturated_fold

-- 08: RauzyN4.R148WholeCutFrameCertificates.saturated_of_length_ge_eight
example :
  ∀ (w : List Bool) (h : 8 ≤ w.length), saturated (rawRead w)
  := @RauzyN4.R148WholeCutFrameCertificates.saturated_of_length_ge_eight

-- 09: RauzyN4.R148WholeCutFrameCertificates.output_frames_checked_all
example :
  ∀ (i : OutputId), outputFrameCheck i
  := @RauzyN4.R148WholeCutFrameCertificates.output_frames_checked_all

-- 10: RauzyN4.R148WholeCutFrameCertificates.output_whole_family_exact
example :
  ∀ (o : OutputId), cutFrameFinset (outputRow o) (outputColour o) =
      profileOldFrames (outputProfile o)
  := @RauzyN4.R148WholeCutFrameCertificates.output_whole_family_exact

-- 11: RauzyN4.R148WholeCutFrameCertificates.guarded_whole_family_exact
example :
  ∀ (i : OrderedContextId) (c : Fin 4)
    (hi : outputGuard i c), ∃ p : ProfileId, cutFrameFinset i c = profileOldFrames p ∧
      c = profileColour p
  := @RauzyN4.R148WholeCutFrameCertificates.guarded_whole_family_exact

-- 12: RauzyN4.R148WholeCutFrameCertificates.arbitrary_history_whole_family_exact
example :
  ∀ (w : List Bool) (c : Fin 4) (hlen : 8 ≤ w.length)
    (hdiag : ∃ t ∈ orderedContextFinset (rawRead w),
      diagonalCutEndpoint t ∧
        R148EPActualPredicateBridge.wholeSafe t.boundaryId
          (R148ActualSecondMacroStoppingCompletion.rightReturnTail c.val)), ∃ p : ProfileId, cutFrameFinset (rawRead w) c = profileOldFrames p ∧
      c = profileColour p
  := @RauzyN4.R148WholeCutFrameCertificates.arbitrary_history_whole_family_exact

-- 13: RauzyN4.R148WholeCutFrameCertificates.arbitrary_history_whole_union_exact
example :
  ∀ (w : List Bool) (c : Fin 4) (hlen : 8 ≤ w.length)
    (hdiag : ∃ t ∈ orderedContextFinset (rawRead w),
      diagonalCutEndpoint t ∧
        R148EPActualPredicateBridge.wholeSafe t.boundaryId
          (R148ActualSecondMacroStoppingCompletion.rightReturnTail c.val)), ∃ p : ProfileId,
      frameUnion (cutFrameFinset (rawRead w) c) = frameUnion (profileOldFrames p)
  := @RauzyN4.R148WholeCutFrameCertificates.arbitrary_history_whole_union_exact

end R148WholeCutFrameCertificates

section R148ActualAdmittedWholeFrameAtlas
open Set Topology
open OriginalStopping AffineCylinderInteriors
open R148GIOrderedHistoryData R148OrderedContextStep
open _root_.RauzyN4.R148ActualRecursivePortAffine R148ActualMacroPredecessorNormalization
open R148ActualStoppingSourceSeed R148ActualOrderedEndpointWholeCell
open R148ActualAllQPredecessorCutAtlas R148WholeCutFrameFinite
open RauzyN4

-- 14: RauzyN4.R148ActualAdmittedWholeFrameAtlas.actual_ordinary_attachment_eq_admitted_whole_frames
example :
    ∀ (p : RauzyN4.OriginalStopping.Blocks) (c : RauzyN4.Coloured.Colour),
    RauzyN4.OriginalStopping.planeCell (p ++ [c]) ∩
      RauzyN4.R148ActualAllQPredecessorCutAtlas.actualOrdinaryPredecessorUnion p c =
    RauzyN4.AffineCylinderInteriors.wordHomeomorph
      (RauzyN4.OriginalStopping.word p) ''
      (RauzyN4.R148WholeCutFrameFinite.frameCarrier
        (RauzyN4.R148WholeCutFrameFinite.childCutFrame c.val) ∩
        RauzyN4.R148WholeCutFrameFinite.frameUnion
          (RauzyN4.R148WholeCutFrameFinite.cutFrameFinset
            (((RauzyN4.OriginalStopping.word p).map Prod.fst).foldl
              RauzyN4.R148GIOrderedHistoryData.orderedContextNext
              RauzyN4.R148GIOrderedHistoryData.orderedInitialContextId) c))
  := @RauzyN4.R148ActualAdmittedWholeFrameAtlas.actual_ordinary_attachment_eq_admitted_whole_frames

-- 15: RauzyN4.R148ActualAdmittedWholeFrameAtlas.all_q_actual_primitive_new_attachment_eq_admitted_whole_frames
example :
    ∀ (q : ℕ) (a : RauzyN4.OriginalStopping.Blocks),
    RauzyN4.R148ActualStoppingSourceSeed.primitiveNew
      (interior (RauzyN4.planeTranslate 0)) q a →
    ∃ p : RauzyN4.OriginalStopping.Blocks, ∃ c : RauzyN4.Coloured.Colour,
      (RauzyN4.OriginalStopping.word p).length = q ∧ a = p ++ [c] ∧
      RauzyN4.OriginalStopping.planeCell a ∩
        RauzyN4.R148ActualAllQPredecessorCutAtlas.actualOrdinaryPredecessorUnionAt q a =
    RauzyN4.AffineCylinderInteriors.wordHomeomorph
      (RauzyN4.OriginalStopping.word p) ''
      (RauzyN4.R148WholeCutFrameFinite.frameCarrier
        (RauzyN4.R148WholeCutFrameFinite.childCutFrame c.val) ∩
        RauzyN4.R148WholeCutFrameFinite.frameUnion
          (RauzyN4.R148WholeCutFrameFinite.cutFrameFinset
            (((RauzyN4.OriginalStopping.word p).map Prod.fst).foldl
              RauzyN4.R148GIOrderedHistoryData.orderedContextNext
              RauzyN4.R148GIOrderedHistoryData.orderedInitialContextId) c))
  := @RauzyN4.R148ActualAdmittedWholeFrameAtlas.all_q_actual_primitive_new_attachment_eq_admitted_whole_frames

end R148ActualAdmittedWholeFrameAtlas

section R148ActualPrimitiveNewProfileEntrance
open Set Topology
open OriginalStopping OriginalContextCandidateGeometry AffineCylinderInteriors
open R148EqualityTailData R148EqualityTailRealization
open R148AllHistoryContextSemantics R148BoundaryObserver R148BoundarySubsetData
open R148BoundarySubsetSemantics R148OrderedHistorySemantics
open R148OrderedContextStep R148GIOrderedHistoryData
open R148ActualWholeCellSafety R148ActualStoppingSourceSeed
open R148ActualSecondMacroStoppingCompletion R148CompleteStoppingClock
open R148ActualAllQPredecessorCutAtlas R148WholeCutFrameFinite
open R148WholeCutFrameData R148WholeCutFrameCertificates
open R148ActualAdmittedWholeFrameAtlas
open RauzyN4

-- 16: RauzyN4.R148ActualPrimitiveNewProfileEntrance.actual_primitive_new_has_diagonal_cut_guard
example :
    ∀ (p : RauzyN4.OriginalStopping.Blocks) (c : RauzyN4.Coloured.Colour),
    RauzyN4.R148ActualStoppingSourceSeed.primitiveNew
      (interior (RauzyN4.planeTranslate 0))
      (RauzyN4.OriginalStopping.word p).length (p ++ [c]) →
    ∃ t ∈ RauzyN4.R148OrderedContextStep.orderedContextFinset
      (((RauzyN4.OriginalStopping.word p).map Prod.fst).foldl
        RauzyN4.R148GIOrderedHistoryData.orderedContextNext
        RauzyN4.R148GIOrderedHistoryData.orderedInitialContextId),
      RauzyN4.R148WholeCutFrameCertificates.diagonalCutEndpoint t ∧
        RauzyN4.R148EPActualPredicateBridge.wholeSafe t.boundaryId
          (RauzyN4.R148ActualSecondMacroStoppingCompletion.rightReturnTail c.val)
  := @RauzyN4.R148ActualPrimitiveNewProfileEntrance.actual_primitive_new_has_diagonal_cut_guard

-- 17: RauzyN4.R148ActualPrimitiveNewProfileEntrance.actual_primitive_new_attachment_has_symbolic_profile
example :
    ∀ (q : ℕ) (a : RauzyN4.OriginalStopping.Blocks),
    8 ≤ q →
    RauzyN4.R148ActualStoppingSourceSeed.primitiveNew
      (interior (RauzyN4.planeTranslate 0)) q a →
    ∃ p : RauzyN4.OriginalStopping.Blocks, ∃ c : RauzyN4.Coloured.Colour,
    ∃ i : RauzyN4.R148WholeCutFrameData.ProfileId,
      (RauzyN4.OriginalStopping.word p).length = q ∧ a = p ++ [c] ∧
      c = RauzyN4.R148WholeCutFrameData.profileColour i ∧
      RauzyN4.OriginalStopping.planeCell a ∩
        RauzyN4.R148ActualAllQPredecessorCutAtlas.actualOrdinaryPredecessorUnionAt q a =
        RauzyN4.AffineCylinderInteriors.wordHomeomorph
          (RauzyN4.OriginalStopping.word p) ''
          (RauzyN4.R148WholeCutFrameFinite.frameCarrier
            (RauzyN4.R148WholeCutFrameFinite.childCutFrame
              (RauzyN4.R148WholeCutFrameData.profileColour i).val) ∩
            RauzyN4.R148WholeCutFrameFinite.frameUnion
              (RauzyN4.R148WholeCutFrameData.profileOldFrames i))
  := @RauzyN4.R148ActualPrimitiveNewProfileEntrance.actual_primitive_new_attachment_has_symbolic_profile

end R148ActualPrimitiveNewProfileEntrance

section R148ActualGoodSymbolicProfileBinding
open Set Topology
open OriginalStopping AffineCylinderInteriors
open _root_.RauzyN4.R148ActualRecursivePortAffine R148ActualMacroPredecessorNormalization
open R148WholeCutFrameFinite R148WholeCutFrameData
open R148ActualGoodProfileTreeWitnessData R148ActualGoodProfileTreeWitness
open R148ActualGoodProfilePortGeometry R148ActualPrimitiveNewProfileEntrance
open R148ActualStoppingSourceSeed R148ActualAllQPredecessorCutAtlas
open RauzyN4

-- 18: RauzyN4.R148ActualGoodSymbolicProfileBinding.good_full_word_attachment_eq_symbolic_profile
example :
    ∀ k : RauzyN4.R148ActualGoodProfileTreeWitnessData.GoodProfileId,
    RauzyN4.R148ActualGoodProfileTreeWitness.goodProfileAttachment k =
      RauzyN4.AffineCylinderInteriors.wordHomeomorph
        (RauzyN4.OriginalStopping.word
          ((RauzyN4.R148ActualGoodProfileTreeWitnessData.goodCompleteCell
            (RauzyN4.R148ActualGoodProfileTreeWitnessData.goodProfileCentre k)).dropLast)) ''
        RauzyN4.R148ActualGoodSymbolicProfileBinding.symbolicProfileAttachment
          (RauzyN4.R148ActualGoodProfileTreeWitnessData.goodProfileArchiveId k)
  := @RauzyN4.R148ActualGoodSymbolicProfileBinding.good_full_word_attachment_eq_symbolic_profile

-- 19: RauzyN4.R148ActualGoodSymbolicProfileBinding.symbolic_profile_attachment_isPathConnected
example :
    ∀ i : RauzyN4.R148WholeCutFrameData.ProfileId,
    i ≠ (187 : RauzyN4.R148WholeCutFrameData.ProfileId) →
    i ≠ (195 : RauzyN4.R148WholeCutFrameData.ProfileId) →
    IsPathConnected
      (RauzyN4.R148ActualGoodSymbolicProfileBinding.symbolicProfileAttachment i)
  := @RauzyN4.R148ActualGoodSymbolicProfileBinding.symbolic_profile_attachment_isPathConnected

-- 20: RauzyN4.R148ActualGoodSymbolicProfileBinding.actual_primitive_new_ordinary_attachment_pc_or_bad_profile
example :
    ∀ (q : ℕ) (a : RauzyN4.OriginalStopping.Blocks),
    8 ≤ q →
    RauzyN4.R148ActualStoppingSourceSeed.primitiveNew
      (interior (RauzyN4.planeTranslate 0)) q a →
    IsPathConnected
      (RauzyN4.OriginalStopping.planeCell a ∩
        RauzyN4.R148ActualAllQPredecessorCutAtlas.actualOrdinaryPredecessorUnionAt q a) ∨
      ∃ p : RauzyN4.OriginalStopping.Blocks, ∃ c : RauzyN4.Coloured.Colour,
      ∃ i : RauzyN4.R148WholeCutFrameData.ProfileId,
        (i = (187 : RauzyN4.R148WholeCutFrameData.ProfileId) ∨
          i = (195 : RauzyN4.R148WholeCutFrameData.ProfileId)) ∧
        (RauzyN4.OriginalStopping.word p).length = q ∧ a = p ++ [c] ∧
        c = RauzyN4.R148WholeCutFrameData.profileColour i ∧
        RauzyN4.OriginalStopping.planeCell a ∩
          RauzyN4.R148ActualAllQPredecessorCutAtlas.actualOrdinaryPredecessorUnionAt q a =
          RauzyN4.AffineCylinderInteriors.wordHomeomorph
            (RauzyN4.OriginalStopping.word p) ''
            RauzyN4.R148ActualGoodSymbolicProfileBinding.symbolicProfileAttachment i
  := @RauzyN4.R148ActualGoodSymbolicProfileBinding.actual_primitive_new_ordinary_attachment_pc_or_bad_profile

end R148ActualGoodSymbolicProfileBinding

section R148ActualScheduledAttachment
open Set Topology
open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open R148ActualStoppingSourceSeed R148ActualOriginalPredecessorOrder
open R148ActualHelperOwnerPartition R148ActualHelperIntervalNoninterference
open R148ActualOrderedEndpointWholeCell R148ActualAllQPredecessorCutAtlas
open R148EqualityTailData
open R148ActualStoppingSourceSeed R148ActualSafeStoppingRemainders
open R148ActualOriginalPredecessorOrder R148ActualHelperOwnerPartition
open R148ActualScheduledAttachment

-- 21: RauzyN4.R148ActualScheduledAttachment.actual_ordinary_predecessor_union_eq_prefix
example : ∀ (q : ℕ) (w : Blocks),
    actualOrdinaryPredecessorUnionAt q w = actualOrdinaryPrefix q w
  := @RauzyN4.R148ActualScheduledAttachment.actual_ordinary_predecessor_union_eq_prefix

-- 22: RauzyN4.R148ActualScheduledAttachment.actual_scheduled_predecessor_union_eq_prefix_union_advanced
example : ∀ (q : ℕ) (w : Blocks), Active q w →
    actualScheduledPredecessorUnion q w =
      actualOrdinaryPrefix q w ∪ actualAdvancedHelperUnion q w
  := @RauzyN4.R148ActualScheduledAttachment.actual_scheduled_predecessor_union_eq_prefix_union_advanced

-- 23: RauzyN4.R148ActualScheduledAttachment.actual_advanced_helpers_inter_ownedCell_eq_empty
example : ∀ (q : ℕ) (w : Blocks), Active q w →
    actualAdvancedHelperUnion q w ∩ ownedCell q w = ∅
  := @RauzyN4.R148ActualScheduledAttachment.actual_advanced_helpers_inter_ownedCell_eq_empty

-- 24: RauzyN4.R148ActualScheduledAttachment.actual_scheduled_whole_support_attachment_eq_ordinary
example : ∀ (q : ℕ) (w : Blocks), Active q w →
    ownedCell q w ∩ actualScheduledPredecessorUnion q w =
      ownedCell q w ∩ actualOrdinaryPredecessorUnionAt q w
  := @RauzyN4.R148ActualScheduledAttachment.actual_scheduled_whole_support_attachment_eq_ordinary

-- 25: RauzyN4.R148ActualScheduledAttachment.finiteCutOrdinaryAtlasBefore_self_eq
example : ∀ (p : Blocks) (c : Coloured.Colour),
    finiteCutOrdinaryAtlasBefore p (p ++ [c]) = finiteCutOrdinaryAtlas p c
  := @RauzyN4.R148ActualScheduledAttachment.finiteCutOrdinaryAtlasBefore_self_eq

-- 26: RauzyN4.R148ActualScheduledAttachment.actual_ordinary_before_attachment_eq_cut_atlas
example : ∀ (p : Blocks) (c : Coloured.Colour) (w : Blocks),
    planeCell (p ++ [c]) ∩ actualOrdinaryPredecessorUnionAt (word p).length w =
      wordHomeomorph (word p) ''
        (planeCell [c] ∩ finiteCutOrdinaryAtlasBefore p w)
  := @RauzyN4.R148ActualScheduledAttachment.actual_ordinary_before_attachment_eq_cut_atlas

-- 27: RauzyN4.R148ActualScheduledAttachment.actual_scheduled_whole_support_attachment_eq_cut_atlas
example : ∀ (q : ℕ) (w : Blocks), Active q w →
    ownedCell q w ∩ actualScheduledPredecessorUnion q w =
      actualOwnedOrdinaryCutAtlas q w
  := @RauzyN4.R148ActualScheduledAttachment.actual_scheduled_whole_support_attachment_eq_cut_atlas

end R148ActualScheduledAttachment

section R148ActualFiniteMacroInsertion
open Set Topology
open scoped Classical unitInterval
open OriginalStopping R148ActualStoppingLayerHit
open R148AllThresholdSingleCellPathSegmentation
open Set Topology RauzyN4
open RauzyN4.OriginalStopping
open RauzyN4.R148ActualStoppingLayerHit
open RauzyN4.R148ActualFiniteMacroInsertion

-- 28: RauzyN4.R148ActualFiniteMacroInsertion.actual_finite_macro_connected_attachment_path_replacement
example (level : ℕ) (S T : Finset Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (hT : ∀ b ∈ T, StopsAt level b)
    (hNew : SimplyConnectedSpace ↥(selectedLayer T))
    (hJ : IsPathConnected (selectedLayer S ∩ selectedLayer T))
    (x y : ↥(selectedLayer S))
    (p : Path (actualMacroInclusion S T x) (actualMacroInclusion S T y)) :
    ∃ r : Path x y,
      p.Homotopic (r.map (actualMacroInclusion S T).continuous)
  := RauzyN4.R148ActualFiniteMacroInsertion.actual_finite_macro_connected_attachment_path_replacement
      level S T hS hT hNew hJ x y p

-- 29: RauzyN4.R148ActualFiniteMacroInsertion.actual_finite_macro_connected_attachment_inclusion_pi1_surjective
example (level : ℕ) (S T : Finset Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (hT : ∀ b ∈ T, StopsAt level b)
    (hNew : SimplyConnectedSpace ↥(selectedLayer T))
    (hJ : IsPathConnected (selectedLayer S ∩ selectedLayer T))
    (base : ↥(selectedLayer S)) :
    Function.Surjective
      (FundamentalGroup.mapOfEq (actualMacroInclusion S T)
        (show actualMacroInclusion S T base = actualMacroInclusion S T base from rfl))
  := RauzyN4.R148ActualFiniteMacroInsertion.actual_finite_macro_connected_attachment_inclusion_pi1_surjective
      level S T hS hT hNew hJ base

-- 30: RauzyN4.R148ActualFiniteMacroInsertion.actual_finite_macro_union_simplyConnectedSpace
example (level : ℕ) (S T : Finset Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (hT : ∀ b ∈ T, StopsAt level b)
    (hOld : SimplyConnectedSpace ↥(selectedLayer S))
    (hNew : SimplyConnectedSpace ↥(selectedLayer T))
    (hJ : IsPathConnected (selectedLayer S ∩ selectedLayer T)) :
    SimplyConnectedSpace ↥(selectedLayer S ∪ selectedLayer T)
  := RauzyN4.R148ActualFiniteMacroInsertion.actual_finite_macro_union_simplyConnectedSpace
      level S T hS hT hOld hNew hJ

end R148ActualFiniteMacroInsertion

section R148ActualBadMacroFrameBinding
open Set Topology
open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization R148WholeCutFrameFinite
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroCompleteContacts
open R148ActualFirstMacroNineDiskTraces
open R148ActualSecondMacroLiteralCells R148ActualSecondMacroWholePredecessorContacts
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroNineDiskTraces
open R148ActualBadMacroFrameBinding R148ActualBad1ClosedAttachmentConnectivity
open R148ActualCanonicalBadMacroGeometry

-- 31: RauzyN4.R148ActualBadMacroFrameBinding.first_cell_eq_canonical_frame_image
example : ∀ i : Fin 10, planeCell (firstCutCell i) =
    wordHomeomorph (word firstMacroPrefix) '' frameCarrier (firstCanonicalFrame i)
  := @RauzyN4.R148ActualBadMacroFrameBinding.first_cell_eq_canonical_frame_image

-- 32: RauzyN4.R148ActualBadMacroFrameBinding.second_cell_eq_canonical_frame_image
example : ∀ i : Fin 14, planeCell (secondCutCell i) =
    wordHomeomorph (word secondCanonicalPrefix) '' frameCarrier (secondCanonicalFrame i)
  := @RauzyN4.R148ActualBadMacroFrameBinding.second_cell_eq_canonical_frame_image

-- 33: RauzyN4.R148ActualBadMacroFrameBinding.bad1_new_whole_image
example : wordHomeomorph (word firstMacroPrefix) '' frameUnion bad1NewFrames =
    firstMacroNewUnion
  := @RauzyN4.R148ActualBadMacroFrameBinding.bad1_new_whole_image

-- 34: RauzyN4.R148ActualBadMacroFrameBinding.bad1_old_whole_image
example : wordHomeomorph (word firstMacroPrefix) '' frameUnion bad1OldFrames =
    firstMacroOldUnion
  := @RauzyN4.R148ActualBadMacroFrameBinding.bad1_old_whole_image

-- 35: RauzyN4.R148ActualBadMacroFrameBinding.bad2_new_whole_image
example : wordHomeomorph (word secondCanonicalPrefix) '' frameUnion bad2NewFrames =
    secondNewSupport
  := @RauzyN4.R148ActualBadMacroFrameBinding.bad2_new_whole_image

-- 36: RauzyN4.R148ActualBadMacroFrameBinding.bad2_old_whole_image
example : wordHomeomorph (word secondCanonicalPrefix) '' frameUnion bad2OldFrames =
    secondOldSupport
  := @RauzyN4.R148ActualBadMacroFrameBinding.bad2_old_whole_image

-- 37: RauzyN4.R148ActualBadMacroFrameBinding.bad1_attachment_whole_image
example : wordHomeomorph (word firstMacroPrefix) ''
    (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames) = firstMacroClosedAttachment
  := @RauzyN4.R148ActualBadMacroFrameBinding.bad1_attachment_whole_image

-- 38: RauzyN4.R148ActualBadMacroFrameBinding.bad2_attachment_whole_image
example : wordHomeomorph (word secondCanonicalPrefix) ''
    (frameUnion bad2OldFrames ∩ frameUnion bad2NewFrames) = secondWhole12Attachment
  := @RauzyN4.R148ActualBadMacroFrameBinding.bad2_attachment_whole_image

-- 39: RauzyN4.R148ActualBadMacroFrameBinding.bad1_open_attachment_exact_cut
example : (wordHomeomorph (word firstMacroPrefix) ''
    (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames)) ∩ firstMacroU0 =
      firstMacroOpenAttachment
  := @RauzyN4.R148ActualBadMacroFrameBinding.bad1_open_attachment_exact_cut

-- 40: RauzyN4.R148ActualBadMacroFrameBinding.bad2_later_context_cell_eq_same_canonical_frame_image
example : ∀ i : Fin 14, planeCell (bad2LaterContextCell i) =
    wordHomeomorph (word bad2LaterContextPrefix) '' frameCarrier (secondCanonicalFrame i)
  := @RauzyN4.R148ActualBadMacroFrameBinding.bad2_later_context_cell_eq_same_canonical_frame_image

-- 41: RauzyN4.R148ActualBadMacroFrameBinding.bad2_later_context_attachment_whole_image
example : wordHomeomorph (word bad2LaterContextPrefix) ''
    (frameUnion bad2OldFrames ∩ frameUnion bad2NewFrames) =
    (⋃ k : Fin 12, planeCell (bad2LaterContextCell (secondOldIndex k))) ∩
      (⋃ i : Fin 2, planeCell (bad2LaterContextCell (secondNewIndex i)))
  := @RauzyN4.R148ActualBadMacroFrameBinding.bad2_later_context_attachment_whole_image

end R148ActualBadMacroFrameBinding

section R148ActualBad1ClosedAttachmentConnectivity
open Set Topology
open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroOpenRetention
open R148ActualFirstMacroCompleteContacts R148ActualFirstMacroNineDiskTraces
open R148ActualStoppingPairAdmissionBridge R148ActualSmallCorePairGeometry
open R148ActualRecursivePortDecomposition
open R148ActualMacroPredecessorNormalization R148WholeCutFrameFinite
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroNineDiskTraces
open R148ActualSecondMacroLiteralCells R148ActualSecondMacroWholePredecessorContacts
open R148ActualBadMacroFrameBinding R148ActualBad1ClosedAttachmentConnectivity
open R148ActualCanonicalBadMacroGeometry

-- 42: RauzyN4.R148ActualBad1ClosedAttachmentConnectivity.first_closed_tree_whole_memberships
example : ∀ e : Fin 11, ∀ k : Fin 3, firstClosedTreePoint e ∈
    planeCell (firstCutCell (firstClosedTreeCells e k))
  := @RauzyN4.R148ActualBad1ClosedAttachmentConnectivity.first_closed_tree_whole_memberships

-- 43: RauzyN4.R148ActualBad1ClosedAttachmentConnectivity.first_closed_attachment_isPathConnected
example : IsPathConnected firstMacroClosedAttachment
  := @RauzyN4.R148ActualBad1ClosedAttachmentConnectivity.first_closed_attachment_isPathConnected

end R148ActualBad1ClosedAttachmentConnectivity

section R148ActualCanonicalBadMacroGeometry
open Set Topology
open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingLayerHit R148ActualCofinalStoppingCores
open R148ActualMacroPredecessorNormalization R148WholeCutFrameFinite
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroNineDiskTraces
open R148ActualRecursivePortRootIdentifications
open R148ActualClosedSidesSimplyConnected R148ActualFiniteMacroInsertion
open R148ActualBadMacroFrameBinding R148ActualBad1ClosedAttachmentConnectivity
open R148ActualSecondMacroLiteralCells R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroPredecessorFiltering R148ActualSecondMacroAttachmentConnectivity
open R148ActualSecondMacroSupportCoreZero
open R148ActualCanonicalBadMacroGeometry

-- 44: RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad1_support_simplyConnectedSpace
example : SimplyConnectedSpace ↥(frameUnion bad1NewFrames)
  := @RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad1_support_simplyConnectedSpace

-- 45: RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad2_support_simplyConnectedSpace
example : SimplyConnectedSpace ↥(frameUnion bad2NewFrames)
  := @RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad2_support_simplyConnectedSpace

-- 46: RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad1_support_locallyPathConnectedSpace
example : LocallyPathConnectedSpace ↥(frameUnion bad1NewFrames)
  := @RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad1_support_locallyPathConnectedSpace

-- 47: RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad2_support_locallyPathConnectedSpace
example : LocallyPathConnectedSpace ↥(frameUnion bad2NewFrames)
  := @RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad2_support_locallyPathConnectedSpace

-- 48: RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad1_complete_attachment_isPathConnected
example : IsPathConnected (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames)
  := @RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad1_complete_attachment_isPathConnected

-- 49: RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad2_complete_attachment_isPathConnected
example : IsPathConnected (frameUnion bad2OldFrames ∩ frameUnion bad2NewFrames)
  := @RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad2_complete_attachment_isPathConnected

-- 50: RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad1_further_open_cut_not_preconnected
example : ¬ IsPreconnected
    ((wordHomeomorph (word firstMacroPrefix) ''
      (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames)) ∩ firstMacroU0)
  := @RauzyN4.R148ActualCanonicalBadMacroGeometry.canonical_bad1_further_open_cut_not_preconnected

end R148ActualCanonicalBadMacroGeometry

section R148ActualBad1OwnerFrameBinding
open Set Topology
open OriginalStopping AffineCylinderInteriors
open _root_.RauzyN4.R148ActualRecursivePortAffine hiding Blocks
open R148ActualMacroPredecessorNormalization
open R148GIOrderedHistoryData R148OrderedContextStep R148EqualityTailData
open R148ActualHelperOwnerPartition R148ActualScheduledAttachment
open R148ActualOrderedEndpointWholeCell R148ActualAllQPredecessorCutAtlas
open R148WholeCutFrameFinite
open R148WholeCutFrameFinite R148ActualBad1OwnerFrameBinding

-- 51: RauzyN4.R148ActualBad1OwnerFrameBinding.actual_bad1_owned_support_whole_image
example : ∀ (p : Blocks), actualL1 p = (2355 : Fin 3270) →
    ownedCell (word p).length (p ++ [1]) =
      wordHomeomorph (word p) '' frameUnion bad1NewFrames
  := @RauzyN4.R148ActualBad1OwnerFrameBinding.actual_bad1_owned_support_whole_image

-- 52: RauzyN4.R148ActualBad1OwnerFrameBinding.actual_bad1_scheduled_whole_attachment_image
example : ∀ (p : Blocks), actualL1 p = (2355 : Fin 3270) →
    ownedCell (word p).length (p ++ [1]) ∩
        actualScheduledPredecessorUnion (word p).length (p ++ [1]) =
      wordHomeomorph (word p) ''
        (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames)
  := @RauzyN4.R148ActualBad1OwnerFrameBinding.actual_bad1_scheduled_whole_attachment_image

end R148ActualBad1OwnerFrameBinding

section R148ActualBad2OwnerFrameBinding
open Set Topology
open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open R148ActualStoppingSourceSeed R148ActualOriginalPredecessorOrder
open R148ActualHelperOwnerPartition R148ActualScheduledAttachment
open R148ActualBad2HelperRealization R148ActualBad2ShortestNewContact
open R148ActualMacroPredecessorNormalization R148CarryCoordinates
open R148EqualityTailData R148GIOrderedHistoryData R148OrderedContextStep
open R148ActualOrderedEndpointWholeCell R148ActualAllQPredecessorCutAtlas
open R148WholeCutFrameFinite
open R148ActualBad2HelperRealization R148WholeCutFrameFinite
open R148ActualBad2OwnerFrameBinding

-- 53: RauzyN4.R148ActualBad2OwnerFrameBinding.actual_bad2_owned_support_whole_image
example : ∀ (p b : Blocks), actualL1 p = (2472 : Fin 3270) →
    ActualBad2Helper p b →
    ownedCell (word p).length (p ++ [0]) =
      wordHomeomorph (word p) '' frameUnion bad2NewFrames
  := @RauzyN4.R148ActualBad2OwnerFrameBinding.actual_bad2_owned_support_whole_image

-- 54: RauzyN4.R148ActualBad2OwnerFrameBinding.actual_bad2_scheduled_whole_attachment_image
example : ∀ (p b : Blocks), actualL1 p = (2472 : Fin 3270) →
    ActualBad2Helper p b →
    ownedCell (word p).length (p ++ [0]) ∩
        actualScheduledPredecessorUnion (word p).length (p ++ [0]) =
      wordHomeomorph (word p) ''
        (frameUnion bad2OldFrames ∩ frameUnion bad2NewFrames)
  := @RauzyN4.R148ActualBad2OwnerFrameBinding.actual_bad2_scheduled_whole_attachment_image

end R148ActualBad2OwnerFrameBinding

section R148ActualOwnerProfileClassification
open Set Topology
open OriginalStopping AffineCylinderInteriors
open R148GIOrderedHistoryData R148OrderedContextStep
open R148ActualHelperOwnerPartition R148ActualScheduledAttachment
open R148ActualStoppingSourceSeed R148ActualAllQPredecessorCutAtlas
open R148WholeCutFrameFinite R148WholeCutFrameData R148WholeCutFrameCertificates
open R148ActualAdmittedWholeFrameAtlas R148ActualPrimitiveNewProfileEntrance
open R148ActualGoodSymbolicProfileBinding R148ActualBad2HelperRealization
open R148ActualBad1OwnerFrameBinding R148ActualBad2OwnerFrameBinding
open R148WholeCutFrameFinite R148ActualBad2HelperRealization
open R148ActualOwnerProfileClassification

-- 55: RauzyN4.R148ActualOwnerProfileClassification.all_q_actual_active_owner_frame_classification
example : ∀ (q : ℕ) (w : Blocks), 8 ≤ q → Active q w →
    (∃ p : Blocks,
      (word p).length = q ∧ w = p ++ [1] ∧ actualL1 p = (2355 : Fin 3270) ∧
      ownedCell q w = wordHomeomorph (word p) '' frameUnion bad1NewFrames ∧
      ownedCell q w ∩ actualScheduledPredecessorUnion q w =
        wordHomeomorph (word p) ''
          (frameUnion bad1OldFrames ∩ frameUnion bad1NewFrames)) ∨
    (∃ p b : Blocks,
      (word p).length = q ∧ w = p ++ [0] ∧ actualL1 p = (2472 : Fin 3270) ∧
      ActualBad2Helper p b ∧
      ownedCell q w = wordHomeomorph (word p) '' frameUnion bad2NewFrames ∧
      ownedCell q w ∩ actualScheduledPredecessorUnion q w =
        wordHomeomorph (word p) ''
          (frameUnion bad2OldFrames ∩ frameUnion bad2NewFrames)) ∨
    (ownedCell q w = planeCell w ∧
      IsPathConnected (ownedCell q w ∩ actualScheduledPredecessorUnion q w))
  := @RauzyN4.R148ActualOwnerProfileClassification.all_q_actual_active_owner_frame_classification

end R148ActualOwnerProfileClassification

section R148ActualActiveOwnerGeometry
open Set Topology
open OriginalStopping AffineCylinderInteriors
open R148ActualHelperOwnerPartition R148ActualScheduledAttachment
open R148ActualOwnerProfileClassification R148WholeCutFrameFinite
open R148ActualCanonicalBadMacroGeometry R148ActualClosedSidesSimplyConnected
open R148ActualActiveOwnerGeometry

-- 56: RauzyN4.R148ActualActiveOwnerGeometry.all_q_actual_active_owned_attachment_isPathConnected
example : ∀ (q : ℕ) (w : Blocks), 8 ≤ q → Active q w →
    IsPathConnected (ownedCell q w ∩ actualScheduledPredecessorUnion q w)
  := @RauzyN4.R148ActualActiveOwnerGeometry.all_q_actual_active_owned_attachment_isPathConnected

-- 57: RauzyN4.R148ActualActiveOwnerGeometry.all_q_actual_active_owned_support_simplyConnectedSpace
example : ∀ (q : ℕ) (w : Blocks), 8 ≤ q → Active q w →
    SimplyConnectedSpace ↥(ownedCell q w)
  := @RauzyN4.R148ActualActiveOwnerGeometry.all_q_actual_active_owned_support_simplyConnectedSpace

-- 58: RauzyN4.R148ActualActiveOwnerGeometry.all_q_actual_active_owned_support_locallyPathConnectedSpace
example : ∀ (q : ℕ) (w : Blocks), 8 ≤ q → Active q w →
    LocallyPathConnectedSpace ↥(ownedCell q w)
  := @RauzyN4.R148ActualActiveOwnerGeometry.all_q_actual_active_owned_support_locallyPathConnectedSpace

end R148ActualActiveOwnerGeometry

section R148ActualActiveOwnerEnumeration
open Set Topology
open scoped Classical
open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open R148ActualStoppingSourceSeed R148ActualOriginalPredecessorOrder
open R148ActualHelperOwnerPartition
open R148ActualHelperOwnerPartition R148ActualActiveOwnerEnumeration
open R148ActualScheduledAttachment R148ActualAllQCoreSuccessor
open R148ActualAllQCoreSimplyConnected R148ActualCofinalStoppingCores

-- 59: RauzyN4.R148ActualActiveOwnerEnumeration.actual_active_labels_finite
example :
  ∀ (q : ℕ),
  {z : Blocks | Active q z}.Finite
  := @RauzyN4.R148ActualActiveOwnerEnumeration.actual_active_labels_finite

-- 60: RauzyN4.R148ActualActiveOwnerEnumeration.actual_owner_at_active
example :
  ∀ (q : ℕ) (i : Fin (actualOwnerCount q)),
  Active q (actualOwnerAt q i)
  := @RauzyN4.R148ActualActiveOwnerEnumeration.actual_owner_at_active

-- 61: RauzyN4.R148ActualActiveOwnerEnumeration.actual_owner_at_injective
example :
  ∀ (q : ℕ),
  Function.Injective (actualOwnerAt q)
  := @RauzyN4.R148ActualActiveOwnerEnumeration.actual_owner_at_injective

-- 62: RauzyN4.R148ActualActiveOwnerEnumeration.actual_active_iff_exists_owner_index
example :
  ∀ (q : ℕ) (z : Blocks),
  Active q z ↔ ∃ i : Fin (actualOwnerCount q), actualOwnerAt q i = z
  := @RauzyN4.R148ActualActiveOwnerEnumeration.actual_active_iff_exists_owner_index

-- 63: RauzyN4.R148ActualActiveOwnerEnumeration.actual_owner_at_order_iff
example :
  ∀ (q : ℕ) (i j : Fin (actualOwnerCount q)),
  actualPairWordLT (word (actualOwnerAt q i)) (word (actualOwnerAt q j)) ↔
        i.val < j.val
  := @RauzyN4.R148ActualActiveOwnerEnumeration.actual_owner_at_order_iff

-- 64: RauzyN4.R148ActualActiveOwnerEnumeration.actual_earlier_active_iff_owner_index
example :
  ∀ (q : ℕ) (i : Fin (actualOwnerCount q)) (z : Blocks),
  (Active q z ∧ actualPairWordLT (word z) (word (actualOwnerAt q i))) ↔
        ∃ j : Fin (actualOwnerCount q), j.val < i.val ∧ actualOwnerAt q j = z
  := @RauzyN4.R148ActualActiveOwnerEnumeration.actual_earlier_active_iff_owner_index

end R148ActualActiveOwnerEnumeration

section R148ActualAllQCoreSuccessor
open Set Topology
open scoped Classical
open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open R148ActualStoppingSourceSeed R148ActualOriginalPredecessorOrder
open R148ActualHelperOwnerPartition R148ActualActiveOwnerEnumeration
open R148ActualScheduledAttachment R148ActualActiveOwnerGeometry
open R148ActualFiniteMacroInsertion
open R148ActualScheduledAttachment R148ActualAllQCoreSuccessor
open R148ActualAllQCoreSimplyConnected R148ActualCofinalStoppingCores

-- 65: RauzyN4.R148ActualAllQCoreSuccessor.actual_owned_words_stops
example :
  ∀ (q : ℕ) (z : Blocks),
  ∀ v ∈ actualOwnedWords q z, StopsAt (q + 1) v
  := @RauzyN4.R148ActualAllQCoreSuccessor.actual_owned_words_stops

-- 66: RauzyN4.R148ActualAllQCoreSuccessor.actual_owned_words_cover
example :
  ∀ (q : ℕ) (z : Blocks),
  selectedLayer (actualOwnedWords q z) = ownedCell q z
  := @RauzyN4.R148ActualAllQCoreSuccessor.actual_owned_words_cover

-- 67: RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_words_stops
example :
  ∀ (q k : ℕ),
  ∀ v ∈ actualScheduledWords q k, StopsAt (q + 1) v
  := @RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_words_stops

-- 68: RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_words_zero
example :
  ∀ (q : ℕ),
  actualScheduledWords q 0 = sourceSeedWords actualU q
  := @RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_words_zero

-- 69: RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_words_monotone
example :
  ∀ (q : ℕ),
  Monotone (actualScheduledWords q)
  := @RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_words_monotone

-- 70: RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_words_step
example :
  ∀ (q k : ℕ) (hk : k < actualOwnerCount q),
  actualScheduledWords q (k + 1) = actualScheduledWords q k ∪
        actualOwnedWords q (actualOwnerAt q ⟨k, hk⟩)
  := @RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_words_step

-- 71: RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_carrier_eq
example :
  ∀ (q k : ℕ),
  selectedLayer (actualScheduledWords q k) = safeCore actualU q ∪
        ⋃ i : Fin (actualOwnerCount q), ⋃ (_hi : i.val < k),
          ownedCell q (actualOwnerAt q i)
  := @RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_carrier_eq

-- 72: RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_carrier_zero
example :
  ∀ (q : ℕ),
  selectedLayer (actualScheduledWords q 0) = safeCore actualU q
  := @RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_carrier_zero

-- 73: RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_carrier_at
example :
  ∀ (q : ℕ) (i : Fin (actualOwnerCount q)),
  selectedLayer (actualScheduledWords q i.val) =
        actualScheduledPredecessorUnion q (actualOwnerAt q i)
  := @RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_carrier_at

-- 74: RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_carrier_terminal
example :
  ∀ (q : ℕ),
  selectedLayer (actualScheduledWords q (actualOwnerCount q)) =
        safeCore actualU (q + 1)
  := @RauzyN4.R148ActualAllQCoreSuccessor.actual_scheduled_carrier_terminal

-- 75: RauzyN4.R148ActualAllQCoreSuccessor.all_q_actual_core_successor_path_replacement
example :
  ∀ (q : ℕ) (hq : 8 ≤ q) (x y : ↥(safeCore actualU q))
      (p : Path (actualCoreSuccessorInclusion q x) (actualCoreSuccessorInclusion q y)),
  ∃ r : Path x y,
        p.Homotopic (r.map (actualCoreSuccessorInclusion q).continuous)
  := @RauzyN4.R148ActualAllQCoreSuccessor.all_q_actual_core_successor_path_replacement

-- 76: RauzyN4.R148ActualAllQCoreSuccessor.all_q_actual_core_successor_inclusion_pi1_surjective
example :
  ∀ (q : ℕ) (hq : 8 ≤ q) (base : ↥(safeCore actualU q)),
  Function.Surjective
        (FundamentalGroup.mapOfEq (actualCoreSuccessorInclusion q)
          (show actualCoreSuccessorInclusion q base = actualCoreSuccessorInclusion q base from rfl))
  := @RauzyN4.R148ActualAllQCoreSuccessor.all_q_actual_core_successor_inclusion_pi1_surjective

-- 77: RauzyN4.R148ActualAllQCoreSuccessor.actual_core_successor_simplyConnectedSpace_of_old
example :
  ∀ (q : ℕ) (hq : 8 ≤ q) (hOld : SimplyConnectedSpace ↥(safeCore actualU q)),
  SimplyConnectedSpace ↥(safeCore actualU (q + 1))
  := @RauzyN4.R148ActualAllQCoreSuccessor.actual_core_successor_simplyConnectedSpace_of_old

end R148ActualAllQCoreSuccessor

section R148ActualAllQCoreSimplyConnected
open Set Topology
open scoped Classical
open OriginalStopping AffineCylinderInteriors
open R148ActualSafeStoppingRemainders
open R148ActualHelperOwnerPartition R148ActualAllQCoreSuccessor
open R148ActualCofinalStoppingCores R148ActualCofinalCoreFundamentalGroups
open R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open R148ActualStoppingSourceSeed R148ActualOriginalPredecessorOrder
open R148ActualHelperOwnerPartition R148ActualActiveOwnerEnumeration
open R148ActualScheduledAttachment R148ActualAllQCoreSuccessor
open R148ActualAllQCoreSimplyConnected R148ActualCofinalStoppingCores

-- 78: RauzyN4.R148ActualAllQCoreSimplyConnected.actual_safeCore_eq_stoppingCore
example :
  ∀ (q : ℕ),
  safeCore (interior (planeTranslate 0)) q = stoppingCore q
  := @RauzyN4.R148ActualAllQCoreSimplyConnected.actual_safeCore_eq_stoppingCore

-- 79: RauzyN4.R148ActualAllQCoreSimplyConnected.all_q_actual_safeCore_simplyConnectedSpace
example :
  ∀ (q : ℕ) (hq : 8 ≤ q),
  SimplyConnectedSpace ↥(safeCore (interior (planeTranslate 0)) q)
  := @RauzyN4.R148ActualAllQCoreSimplyConnected.all_q_actual_safeCore_simplyConnectedSpace

-- 80: RauzyN4.R148ActualAllQCoreSimplyConnected.all_q_actual_safeCore_pi1_zero
example :
  ∀ (q : ℕ) (hq : 8 ≤ q) (x : ↥(safeCore (interior (planeTranslate 0)) q))
      (g : FundamentalGroup ↥(safeCore (interior (planeTranslate 0)) q) x),
  g = 1
  := @RauzyN4.R148ActualAllQCoreSimplyConnected.all_q_actual_safeCore_pi1_zero

-- 81: RauzyN4.R148ActualAllQCoreSimplyConnected.actual_original_open_interior_simplyConnectedSpace
example :
  SimplyConnectedSpace ↥(interior (planeTranslate 0))
  := @RauzyN4.R148ActualAllQCoreSimplyConnected.actual_original_open_interior_simplyConnectedSpace

-- 82: RauzyN4.R148ActualAllQCoreSimplyConnected.actual_original_open_interior_pi1_zero
example :
  ∀ (x : ↥(interior (planeTranslate 0)))
      (g : FundamentalGroup ↥(interior (planeTranslate 0)) x),
  g = 1
  := @RauzyN4.R148ActualAllQCoreSimplyConnected.actual_original_open_interior_pi1_zero

end R148ActualAllQCoreSimplyConnected

end RauzyN4.R148GTActualAllPublicTargets02
end
end OriginalGTFixture

/-! Exact original-object consumers: no caller geometry or local-zero hypothesis. -/
example : RauzyN4.Goals.RelativeBoundarySphere :=
  RauzyN4.R148BoundarySphereGluing.relative_boundary_sphere
example : RauzyN4.Goals.TwelveRootDisks :=
  RauzyN4.R148OriginalRootCellDisks.twelve_root_disks
example (q : ℕ) (hq : 8 ≤ q) :
    SimplyConnectedSpace ↥(RauzyN4.R148ActualSafeStoppingRemainders.safeCore
      (interior (RauzyN4.planeTranslate 0)) q) :=
  RauzyN4.R148ActualAllQCoreSimplyConnected.all_q_actual_safeCore_simplyConnectedSpace q hq
example : SimplyConnectedSpace ↥(interior (RauzyN4.planeTranslate 0)) :=
  RauzyN4.R148ActualAllQCoreSimplyConnected.actual_original_open_interior_simplyConnectedSpace


section CompleteSourceUnit3

/-! Every actual safe remainder of a finite CENTRAL stopping patch has
finitely generated based fundamental group. This is not yet the full-space
mixed-source theorem or Tucker compactification. -/
noncomputable section
open Set Topology
namespace RauzyN4.MainlineActualSafeRemainder
open OriginalStopping R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open MainlineActualOpenUnion
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem safe_remainder_pi1_generators
    (q r : ℕ) (hqr : q ≤ r) (A : Finset Blocks)
    (hA : A ⊆ stoppingWords q)
    (base : ↥(interior (selectedLayer A) \ safeCore (interior (selectedLayer A)) r)) :
    ∃ (n : ℕ) (loops : Fin n → Path base base),
      Function.Surjective
        (FreeGroup.lift
          (β := FundamentalGroup
            ↥(interior (selectedLayer A) \ safeCore (interior (selectedLayer A)) r) base)
          (fun j => (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup
              ↥(interior (selectedLayer A) \ safeCore (interior (selectedLayer A)) r) base))) := by
  classical
  have hR : ∀ b ∈ remainderWords A r, StopsAt r b := by
    intro b hb
    have hbRef := (Finset.mem_sdiff.mp hb).1
    exact (mem_stoppingWords r b).mp (Finset.mem_filter.mp hbRef).1
  have hall := finite_stopping_open_union_pi1_generators r (remainderWords A r) hR
  change ∀ z : ↥(interior (selectedLayer (remainderWords A r))),
    ∃ (n : ℕ) (loops : Fin n → Path z z),
      Function.Surjective
        (FreeGroup.lift
          (β := FundamentalGroup ↥(interior (selectedLayer (remainderWords A r))) z)
          (fun j => (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥(interior (selectedLayer (remainderWords A r))) z))) at hall
  rw [← actual_safe_remainder_eq q r hqr A hA] at hall
  exact hall base

end RauzyN4.MainlineActualSafeRemainder
end
end CompleteSourceUnit3

/-! Verify the final newly composed target and fail on every extra axiom. -/
set_option Elab.async false
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let names : List Name := [
    `RauzyN4.R148BoundarySphereGluing.relative_boundary_sphere,
    `RauzyN4.R148OriginalRootCellDisks.twelve_root_disks,
    `RauzyN4.R148TwoSidedM0.original_two_sided_M0,
    `RauzyN4.R148ActualAllQCoreSuccessor.all_q_actual_core_successor_inclusion_pi1_surjective,
    `RauzyN4.R148ActualAllQCoreSimplyConnected.all_q_actual_safeCore_simplyConnectedSpace,
    `RauzyN4.R148ActualAllQCoreSimplyConnected.actual_original_open_interior_simplyConnectedSpace,
    `RauzyN4.MainlineOpenCellConsequences.original_cell_open_cut_simplyConnected,
    `RauzyN4.MainlineOpenCellConsequences.original_cell_open_cut_exact_circle_filling,
    `RauzyN4.MainlineActualOpenUnion.finite_stopping_open_union_pi1_generators,
    `RauzyN4.MainlineActualSafeRemainder.safe_remainder_pi1_generators]
  let env ← getEnv
  for name in names do
    let some ci := env.find? name | throwError "MISSING_ACTUAL_TARGET {name}"
    unless ci.isTheorem do throwError "TARGET_NOT_THEOREM {name}"
    if ci.isUnsafe then throwError "UNSAFE_TARGET {name}"
    let axs ← Lean.collectAxioms name
    for ax in axs do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "UNPAID_AXIOM {name}: {ax}"
    logInfo m!"REELABORATED_TARGET {name} :: {axs.toList}"
  logInfo m!"REELABORATED_TARGET_TOTAL {names.length}"
