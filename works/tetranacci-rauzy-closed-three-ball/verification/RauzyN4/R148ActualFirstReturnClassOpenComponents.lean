import RauzyN4.R148ActualStoppingPairAdmissionBridge
import RauzyN4.R148ActualNineOpenDiskRetention
import RauzyN4.R148SelectedMacroFrameTiles
import Mathlib.Topology.Connected.PathConnected

/-!
Six further mixed stopping-pair classes have finitely many actual open path
components in every ambient set containing the two whole cells.  The old
nine-disk neighbourhood proof is sharpened here to the host and neighbour
cells of EACH disk, including the complete child and the raw binary suffix.
Its intrinsic root interior is transported into INTERIOR P0 before any disk
trace contraction is used.  Closed inclusion alone is never sufficient.

Whole first-macro contacts identify five single disks and one two-disk union.
Both complete cells and the arbitrary open cut then travel by the same
ambient homeomorphism to every actual matching frame.  The all-threshold
classifier preserves both orientations, infinite tails and all aliases.

This proves finite real ZerothHomotopy and ConnectedComponents, not local
open-side fundamental-group vanishing or full predecessor pi1 surjectivity.
-/
noncomputable section
open Set Topology

namespace RauzyN4.R148ActualFirstReturnClassOpenComponents
open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization R148ActualStoppingPairAdmissionBridge
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroCompleteContacts
open R148ActualFirstMacroNineDiskTraces R148ActualNineDiskFrames
open R148ActualNineOpenDiskRetention R148SelectedMacroFrameTiles
open R148ActualRecursivePortAffine R148ActualRecursivePortRootIdentifications
open R148ActualRecursiveOpenDiskPorts R148ActualRecursiveOpenPortPieceContractions
open R148RootBoundaryPunctureHomology R148DiskTraceContractions

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Five single-disk classes and the whole two-disk class, in atlas order. -/
def firstReturnModel : Fin 6 → Fin 28 := ![5,6,7,14,20,21]

private def referenceNew : Fin 6 → Fin 2 := ![0,0,1,1,1,1]
private def referenceOld : Fin 6 → Fin 8 := ![6,5,4,2,6,5]
private def referenceShort (i : Fin 6) : OriginalStopping.Blocks :=
  firstCutCell (oldIndex (referenceOld i))
private def referenceLong (i : Fin 6) : OriginalStopping.Blocks :=
  firstCutCell (newIndex (referenceNew i))
private def referencePiece : Fin 6 → Fin 2 → Fin 9 :=
  ![![4,4],![3,3],![5,5],![2,2],![8,8],![6,7]]

private theorem reference_frame_binding (i : Fin 6) :
    (word (referenceShort i)).length ≤ (word (referenceLong i)).length ∧
    (word (referenceLong i)).length - (word (referenceShort i)).length =
      modelGap (.inr (firstReturnModel i)) ∧
    normalizedOffset (word (referenceShort i)) (word (referenceLong i)) =
      modelOffset (.inr (firstReturnModel i)) := by
  fin_cases i <;> decide +kernel

/-- The literal two whole cells attached to the i-th nine-disk frame.
For i=6 the neighbor is the complete child `firstCutCell 7 ++ [0,1]`;
this records the accepted zero-colour/raw-suffix support rather than silently
replacing it by the parent old7 cell. -/
private def pairWholeSupport (i : Fin 9) : Set stablePlane :=
  planeCell (firstCutCell (frameHost i)) ∪ planeCell (neighborBlocks i)

/-- The retained whole neighbourhood transported by the disk frame. -/
private def diskWholePair (i : Fin 9) : Set stablePlane :=
  diskFrame i '' retainedNeighborhood i

/-- Proposed sharpened support statement.  This is the existing proof body of
`whole_neighborhood_image_subset`, with the two broad `firstCutUnion` branches
replaced by the actual host and neighbor cells. -/
private theorem diskWholePair_subset_pairWholeSupport (i : Fin 9) :
    diskWholePair i ⊆ pairWholeSupport i := by
  rintro x ⟨y, hy, rfl⟩
  rw [diskFrame_eq_word]
  by_cases hz : requiresZero i = true
  · change y ∈ (if requiresZero i then _ else _) at hy
    rw [if_pos hz] at hy
    rcases hy with hy0 | hyr
    · left
      exact descendant_whole_tile (frameHost i) (frameSuffix i)
        ⟨y, hy0, rfl⟩
    · obtain ⟨z, hzK, hzy⟩ := hyr
      let zp : stablePlane := ⟨z, originalTile_subset_plane hzK⟩
      have hp : y = planeBranch (rootAt (diskRoot i)) zp := by
        apply Subtype.ext
        change (y : R4) = proj (rootAt (diskRoot i)) + H z
        rw [proj_on_a3 (rootAt_a3 (diskRoot i))]
        change H z = (y : R4) - latticeVec (rootAt (diskRoot i)) at hzy
        rw [hzy]
        abel
      rw [hp,
        ← wordHomeomorph_comp_planeBranch (frameWord i)
          (word (neighborBlocks i)) (rootAt (diskRoot i))
          (by simpa only [hz, ite_true] using neighbor_length i)
          (neighbor_shift i)]
      right
      rw [planeCell_eq_homeomorph_image]
      refine ⟨zp, ?_, rfl⟩
      simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using hzK
  · change y ∈ (if requiresZero i then _ else _) at hy
    rw [if_neg hz] at hy
    rcases hy with hy0 | hyr
    · left
      exact descendant_whole_tile (frameHost i) (frameSuffix i)
        ⟨y, hy0, rfl⟩
    · rw [← planeLatticeShift_tile (rootAt_a3 (diskRoot i))] at hyr
      obtain ⟨z, hzK, rfl⟩ := hyr
      rw [← wordHomeomorph_comp_planeLatticeShift (frameWord i)
        (word (neighborBlocks i)) (rootAt (diskRoot i))
        (by simpa [hz] using neighbor_length i) (neighbor_shift i)]
      right
      rw [planeCell_eq_homeomorph_image]
      exact ⟨z, hzK, rfl⟩

/-- For an intrinsic root-interior point, the sharpened whole-neighbourhood
image gives an actual interior point of the pair support.  The `image_interior`
step is essential: a closed-cell inclusion alone is insufficient for the open
trace target. -/
private theorem nine_intrinsic_interior_mem_interior_pair
    (i : Fin 9) (P0 : Set stablePlane)
    (hP0 : pairWholeSupport i ⊆ P0)
    (x : rootContact (diskRoot i))
    (hx : x ∈ rootIntrinsicInterior (diskRoot i)) :
    diskFrame i (rootPointPlane (diskRoot i) x) ∈
      interior P0 := by
  have hi : diskFrame i (rootPointPlane (diskRoot i) x) ∈
      diskFrame i '' interior (retainedNeighborhood i) :=
    ⟨_,intrinsic_in_retained_neighborhood i x hx,rfl⟩
  rw [(diskFrame i).image_interior] at hi
  exact interior_mono ((diskWholePair_subset_pairWholeSupport i).trans hP0) hi

/-- The open model disk is retained in the actual open target.  The model-ball
conversion uses the existing boundary-fixed root certificate. -/
private theorem modelOpenDisk_subset_traceDomain_of_pairWholeSupport
    (i : Fin 9) (P0 : Set stablePlane)
    (hP0 : pairWholeSupport i ⊆ P0) :
    modelOpenDisk ⊆ traceDomain (wholeDiskMap i) (interior P0) := by
  intro u hu
  change (wholeDiskMap i u : stablePlane) ∈ interior P0
  rw [wholeDiskMap_value]
  apply nine_intrinsic_interior_mem_interior_pair i P0 hP0
  change (rootBoundaryFaceHomeomorph (diskRoot i)
    ((boundaryFixedModel (diskRoot i)).homeomorph.symm u) : BoundarySpace) ∈
      interior (boundaryFace (diskRoot i))
  apply (boundaryFixedModel_mem_ball_iff (diskRoot i) _).mp
  have hu' : (u : ModelPlane) ∈ Metric.ball (0 : ModelPlane) 1 := hu
  simpa only [Homeomorph.apply_symm_apply] using hu'

/-- The resulting trace is the genuinely open trace in `interior P0`. -/
private theorem pair_trace_contractible_of_pairWholeSupport
    (i : Fin 9) (P0 : Set stablePlane)
    (hP0 : pairWholeSupport i ⊆ P0) :
    ContractibleSpace ↥(diskPiece i ∩ interior P0) :=
  trace_contractible (wholeDiskMap i) (interior P0)
    (modelOpenDisk_subset_traceDomain_of_pairWholeSupport i P0 hP0)

private theorem finite_components_of_finite_pc_cover
    {X : Type} [TopologicalSpace X] {ι : Type} [Finite ι]
    (U : Set X) (K : ι → Set X) (hcover : U = ⋃ i, K i)
    (hpc : ∀ i, (K i).Nonempty → IsPathConnected (K i)) :
    Finite (ZerothHomotopy ↥U) ∧ Finite (ConnectedComponents ↥U) := by
  have hsub (i : ι) : K i ⊆ U :=
    fun x hx => hcover.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)
  let I := {i : ι // (K i).Nonempty}
  let p : I → ↥U := fun i =>
    ⟨i.property.choose, hsub i.val i.property.choose_spec⟩
  let q : I → ZerothHomotopy ↥U := fun i => ZerothHomotopy.mk (p i)
  have hq : Function.Surjective q := by
    intro c
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.subset x.property)
    let j : I := ⟨i, ⟨(x : X), hi⟩⟩
    refine ⟨j, ?_⟩
    change ZerothHomotopy.mk (p j) = ZerothHomotopy.mk x
    have hj : Joined (p j) x :=
      (((hpc i j.property).joinedIn _ j.property.choose_spec _ hi).mono
        (hsub i)).joined_subtype
    exact Quotient.sound hj
  have hp : Finite (ZerothHomotopy ↥U) := Finite.of_surjective q hq
  letI := hp
  exact ⟨hp, Finite.of_surjective
    (ZerothHomotopy.toConnectedComponents (X := ↥U))
    (ZerothHomotopy.toConnectedComponents_surjective (X := ↥U))⟩

/-! Quotient-level transport.  The homeomorphism of whole pairs must transport
the actual `ZerothHomotopy`, not merely a ContractibleSpace instance. -/
private def zerothMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (e x))
    (fun {x y} p => Quotient.sound ⟨p.map e.continuous⟩)

private def zerothMapEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ZerothHomotopy X ≃ ZerothHomotopy Y where
  toFun := zerothMap e
  invFun := zerothMap e.symm
  left_inv := by
    intro c
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    change ZerothHomotopy.mk (e.symm (e x)) = ZerothHomotopy.mk x
    rw [e.symm_apply_apply]
  right_inv := by
    intro c
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c
    change ZerothHomotopy.mk (e (e.symm y)) = ZerothHomotopy.mk y
    rw [e.apply_symm_apply]

private theorem finite_zeroth_of_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) [Finite (ZerothHomotopy X)] :
    Finite (ZerothHomotopy Y) := by
  exact Finite.of_injective (zerothMapEquiv e).symm
    (zerothMapEquiv e).symm.injective



/-- The selected neighbourhood really uses only the two members of this
contact.  In the one child case, the WHOLE child stays in its old parent. -/
private theorem reference_piece_support (i : Fin 6) (j : Fin 2) :
    pairWholeSupport (referencePiece i j) ⊆
      planeCell (referenceShort i) ∪ planeCell (referenceLong i) := by
  fin_cases i <;> fin_cases j
  all_goals try exact subset_rfl
  change planeCell firstMacroNew1 ∪ planeCell (firstCutCell 7 ++ [0,1]) ⊆
    planeCell (firstCutCell 7) ∪ planeCell firstMacroNew1
  exact union_subset (fun _ hx => Or.inr hx)
    (fun _ hx => Or.inl
      (R148ActualCofinalStoppingCores.planeCell_append_subset (firstCutCell 7) [0,1] hx))

private theorem reference_whole_disks (i : Fin 6) :
    planeCell (referenceShort i) ∩ planeCell (referenceLong i) =
      ⋃ j : Fin 2, diskPiece (referencePiece i j) := by
  rw [referenceShort, referenceLong, inter_comm, all_sixteen_whole_contacts,
    whole_models_as_disks]
  ext x
  fin_cases i <;>
    simp [referenceNew, referenceOld, referencePiece, contactAsDisks, Fin.exists_fin_succ]

private theorem reference_open_components_finite (i : Fin 6) (P0 : Set stablePlane)
    (hP : planeCell (referenceShort i) ∪ planeCell (referenceLong i) ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell (referenceShort i) ∩
      planeCell (referenceLong i)) ∩ interior P0)) ∧
    Finite (ConnectedComponents ↥((planeCell (referenceShort i) ∩
      planeCell (referenceLong i)) ∩ interior P0)) := by
  apply finite_components_of_finite_pc_cover _
    (fun j : Fin 2 => diskPiece (referencePiece i j) ∩ interior P0)
  · rw [reference_whole_disks, iUnion_inter]
  · intro j _
    letI := pair_trace_contractible_of_pairWholeSupport (referencePiece i j) P0
      ((reference_piece_support i j).trans hP)
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

private def wholePairTransport
    (referenceShort short : OriginalStopping.Blocks) : stablePlane ≃ₜ stablePlane :=
  (wordHomeomorph (word referenceShort)).symm.trans (wordHomeomorph (word short))

private theorem wholePairTransport_cells
    (referenceShort referenceLong short long : OriginalStopping.Blocks)
    (hreference : (word referenceShort).length ≤ (word referenceLong).length)
    (htarget : (word short).length ≤ (word long).length)
    (hgap : (word referenceLong).length - (word referenceShort).length =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) =
      normalizedOffset (word referenceShort) (word referenceLong)) :
    wholePairTransport referenceShort short '' planeCell referenceShort =
      planeCell short ∧
    wholePairTransport referenceShort short '' planeCell referenceLong =
      planeCell long := by
  have hn : normalizedCell short long = normalizedCell referenceShort referenceLong := by
    unfold normalizedCell
    rw [← hgap, hoff]
  constructor
  · rw [planeCell_eq_homeomorph_image referenceShort,
      planeCell_eq_homeomorph_image short, image_image]
    congr 1
    funext x
    simp [wholePairTransport]
  · rw [planeCell_eq_normalized_image referenceShort referenceLong hreference,
      planeCell_eq_normalized_image short long htarget, hn, image_image]
    congr 1
    funext x
    simp [wholePairTransport]



private theorem whole_pair_finite_components_transport
    (referenceShort referenceLong short long : OriginalStopping.Blocks)
    (hreference : (word referenceShort).length ≤ (word referenceLong).length)
    (htarget : (word short).length ≤ (word long).length)
    (hgap : (word referenceLong).length - (word referenceShort).length =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) =
      normalizedOffset (word referenceShort) (word referenceLong))
    (hprototype : ∀ (P : Set stablePlane),
      planeCell referenceShort ∪ planeCell referenceLong ⊆ P →
        Finite (ZerothHomotopy ↥((planeCell referenceShort ∩ planeCell referenceLong) ∩ interior P)))
    (P0 : Set stablePlane) (hpair : planeCell short ∪ planeCell long ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) ∧
    Finite (ConnectedComponents ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
  let e := wholePairTransport referenceShort short
  obtain ⟨hshort, hlong⟩ := wholePairTransport_cells
    referenceShort referenceLong short long hreference htarget hgap hoff
  change e '' planeCell referenceShort = planeCell short at hshort
  change e '' planeCell referenceLong = planeCell long at hlong
  have hpull : planeCell referenceShort ∪ planeCell referenceLong ⊆ e ⁻¹' P0 := by
    intro x hx
    rcases hx with hx | hx
    · apply hpair
      left
      rw [← hshort]
      exact mem_image_of_mem e hx
    · apply hpair
      right
      rw [← hlong]
      exact mem_image_of_mem e hx
  have himage : e '' ((planeCell referenceShort ∩ planeCell referenceLong) ∩
      interior (e ⁻¹' P0)) = (planeCell short ∩ planeCell long) ∩ interior P0 := by
    rw [← e.preimage_interior, image_inter e.injective,
      image_inter e.injective, hshort, hlong, image_preimage_eq _ e.surjective]
  letI : Finite (ZerothHomotopy ↥((planeCell referenceShort ∩ planeCell referenceLong) ∩
      interior (e ⁻¹' P0))) := hprototype (e ⁻¹' P0) hpull
  have hp : Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
    rw [← himage]
    exact finite_zeroth_of_homeomorph (e.image _)
  letI := hp
  exact ⟨hp, Finite.of_surjective
    (ZerothHomotopy.toConnectedComponents (X := ↥((planeCell short ∩ planeCell long) ∩ interior P0)))
    (ZerothHomotopy.toConnectedComponents_surjective (X := ↥((planeCell short ∩ planeCell long) ∩ interior P0)))⟩

/-- All actual frames in the six specified classes have finite REAL open
path components and connected components, with only whole-pair containment
as the ambient premise.  No first-macro membership or common prefix remains. -/
theorem actual_first_return_class_open_components_finite
    (i : Fin 6) (short long : OriginalStopping.Blocks)
    (hlen : (word short).length ≤ (word long).length)
    (hgap : modelGap (.inr (firstReturnModel i)) =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) =
      modelOffset (.inr (firstReturnModel i)))
    (P0 : Set stablePlane) (hpair : planeCell short ∪ planeCell long ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) ∧
    Finite (ConnectedComponents ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
  obtain ⟨hr, hg, ho⟩ := reference_frame_binding i
  exact whole_pair_finite_components_transport (referenceShort i) (referenceLong i) short long
    hr hlen (hg.trans hgap) (hoff.trans ho.symm)
    (fun P hP => (reference_open_components_finite i P hP).1) P0 hpair

/-- The actual complete stopping classification supplies the class and both
orientations at every threshold.  Only the six listed branches receive the
new finite open-component conclusion. -/
theorem all_threshold_whole_classification_with_first_return_open_components
    (q : ℕ) (b c : OriginalStopping.Blocks) (hb : StopsAt q b) (hc : StopsAt q c) :
    planeCell b ∩ planeCell c = ∅ ∨
      ∃ (short long : OriginalStopping.Blocks) (m : ModelId),
        ((short = b ∧ long = c) ∨ (short = c ∧ long = b)) ∧
        (word short).length ≤ (word long).length ∧
        modelGap m = (word long).length - (word short).length ∧
        normalizedOffset (word short) (word long) = modelOffset m ∧
        planeCell b ∩ planeCell c = wordHomeomorph (word short) '' modelCarrier m ∧
        (∀ i : Fin 6, m = .inr (firstReturnModel i) →
          ∀ (P0 : Set stablePlane), planeCell b ∪ planeCell c ⊆ P0 →
            Finite (ZerothHomotopy ↥((planeCell b ∩ planeCell c) ∩ interior P0)) ∧
            Finite (ConnectedComponents ↥((planeCell b ∩ planeCell c) ∩ interior P0))) := by
  rcases all_threshold_stopping_pair_whole_classified q b c hb hc with
    hempty | ⟨short, long, m, horient, hlen, hgap, hoff, hwhole⟩
  · exact Or.inl hempty
  · refine Or.inr ⟨short, long, m, horient, hlen, hgap, hoff, hwhole, ?_⟩
    intro i hm P0 hpair
    subst m
    rcases horient with ⟨hs, hl⟩ | ⟨hs, hl⟩
    · have hp : planeCell short ∪ planeCell long ⊆ P0 := by
        rw [hs, hl]
        exact hpair
      have hfinite := actual_first_return_class_open_components_finite
        i short long hlen hgap hoff P0 hp
      rw [hs, hl] at hfinite
      exact hfinite
    · have hp : planeCell short ∪ planeCell long ⊆ P0 := by
        rw [hs, hl, union_comm (planeCell c) (planeCell b)]
        exact hpair
      have hfinite := actual_first_return_class_open_components_finite
        i short long hlen hgap hoff P0 hp
      rw [hs, hl, inter_comm (planeCell c) (planeCell b)] at hfinite
      exact hfinite

end RauzyN4.R148ActualFirstReturnClassOpenComponents
