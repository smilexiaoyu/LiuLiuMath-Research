import RauzyN4.R148ActualSeventhCellRegrouping

/-! Cross-member fillings in the ENTIRE regrouped actual trace. The three
old pieces are replaced by one proved whole-root trace; no good-cover or
intersection-connectivity assumption is supplied. The full attachment stays
disconnected by EB. This is not a local-side uniform filling theorem. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualRegroupedTraceContraction
open OriginalStopping AffineCylinderInteriors
open R148ActualFirstMacroOpenRetention R148ActualMacroPredecessorNormalization
open R148ActualFirstMacroNineDiskTraces R148ActualNineTraceContractions
open R148ActualRecursiveOpenPortPieceContractions R148DiskTraceContractions
open R148ActualSeventhCellRegrouping R148ActualFullAttachmentDisconnected
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def groupCentre : ↥groupTrace :=
  traceCentre wholeGroupDiskMap firstMacroU0 whole_group_model_open_disk_retained

def groupContraction : (ContinuousMap.id ↥groupTrace).Homotopy
    (ContinuousMap.const ↥groupTrace groupCentre) :=
  traceContraction wholeGroupDiskMap firstMacroU0 whole_group_model_open_disk_retained

@[simp] theorem groupContraction_zero (x : ↥groupTrace) :
    groupContraction (0,x) = x := groupContraction.map_zero_left x

@[simp] theorem groupContraction_one (x : ↥groupTrace) :
    groupContraction (1,x) = groupCentre := groupContraction.map_one_left x

theorem groupContraction_fixed (t : unitInterval) :
    groupContraction (t,groupCentre) = groupCentre :=
  traceContraction_fixed wholeGroupDiskMap firstMacroU0 whole_group_model_open_disk_retained t

theorem groupContraction_positive (t : unitInterval) (ht : 0 < (t : ℝ))
    (x : ↥groupTrace) : (groupContraction (t,x) : stablePlane) ∈
      (fun u : ↥ModelDisk => (wholeGroupDiskMap u : stablePlane)) '' modelOpenDisk :=
  traceContraction_positive wholeGroupDiskMap firstMacroU0
    whole_group_model_open_disk_retained t ht x

theorem groupTrace_contractible : ContractibleSpace ↥groupTrace :=
  trace_contractible wholeGroupDiskMap firstMacroU0 whole_group_model_open_disk_retained

theorem groupTrace_simplyConnected : SimplyConnectedSpace ↥groupTrace := by
  letI := groupTrace_contractible
  infer_instance

theorem groupTrace_isPathConnected : IsPathConnected groupTrace := by
  letI := groupTrace_contractible
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- Literal complete UNION, not a promise about each member separately. -/
theorem actual_three_trace_union_contractible :
    ContractibleSpace ↥(diskTrace 3 ∪ (diskTrace 6 ∪ diskTrace 7)) := by
  rw [←groupTrace_eq_three_traces]
  exact groupTrace_contractible

theorem actual_seventh_old_attachment_contractible :
    ContractibleSpace ↥(((planeCell firstMacroNew0 ∪ planeCell firstMacroNew1) ∩
      planeCell (firstCutCell 7)) ∩ firstMacroU0) := by
  rw [seventh_old_open_attachment_eq_group]
  exact groupTrace_contractible

/-- A circle may pass through all three old traces. It fills in their SAME
entire union, with equality on every boundary parameter. -/
theorem cross_trace_circle_filling (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ diskTrace 3 ∪ (diskTrace 6 ∪ diskTrace 7)) :
    ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ diskTrace 3 ∪ (diskTrace 6 ∪ diskTrace 7) := by
  rw [←groupTrace_eq_three_traces] at hf ⊢
  exact trace_circle_filling wholeGroupDiskMap firstMacroU0
    whole_group_model_open_disk_retained f hf

theorem prefixed_groupTrace_contractible (stem : OriginalStopping.Blocks) :
    ContractibleSpace ↥(wordHomeomorph (word stem) '' groupTrace) := by
  letI := groupTrace_contractible
  exact ((wordHomeomorph (word stem)).image groupTrace).symm.contractibleSpace

theorem prefixed_cross_trace_circle_filling (stem : OriginalStopping.Blocks)
    (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ wordHomeomorph (word stem) '' groupTrace) :
    ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ wordHomeomorph (word stem) '' groupTrace := by
  let e := wordHomeomorph (word stem)
  let g : C(PathDisk.Sphere,stablePlane) :=
    (⟨e.symm,e.symm.continuous⟩ : C(stablePlane,stablePlane)).comp f
  have hg : range g ⊆ groupTrace := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨y,hy,he⟩ := hf ⟨z,rfl⟩
    change e.symm (f z) ∈ groupTrace
    rw [←he,Homeomorph.symm_apply_apply]
    exact hy
  obtain ⟨G,hG,himg⟩ := trace_circle_filling wholeGroupDiskMap firstMacroU0
    whole_group_model_open_disk_retained g hg
  refine ⟨(⟨e,e.continuous⟩ : C(stablePlane,stablePlane)).comp G,?_,?_⟩
  · apply ContinuousMap.ext
    intro z
    have hz := congrArg (fun h : C(PathDisk.Sphere,stablePlane) => h z) hG
    change e (G _) = f z
    change G _ = e.symm (f z) at hz
    exact (congrArg e hz).trans (e.apply_symm_apply (f z))
  · rintro _ ⟨z,rfl⟩
    exact ⟨G z,himg ⟨z,rfl⟩,rfl⟩

theorem member_trace_subset_group (i : Fin 9) (hi : i ∈ ({3,6,7} : Finset (Fin 9))) :
    diskTrace i ⊆ groupTrace := by
  rw [groupTrace_eq_three_traces]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact subset_union_left
  · exact subset_union_left.trans subset_union_right
  · exact subset_union_right.trans subset_union_right

theorem groupTrace_subset_full_attachment : groupTrace ⊆ firstMacroOpenAttachment := by
  rw [groupTrace_eq_three_traces]
  exact union_subset (diskTrace_subset_full_attachment 3)
    (union_subset (diskTrace_subset_full_attachment 6) (diskTrace_subset_full_attachment 7))

theorem group_points_same_component (x y : ↥firstMacroOpenAttachment)
    (hx : (x : stablePlane) ∈ groupTrace) (hy : (y : stablePlane) ∈ groupTrace) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  letI := groupTrace_contractible
  let f : C(↥groupTrace,↥firstMacroOpenAttachment) :=
    ContinuousMap.inclusion groupTrace_subset_full_attachment
  have hc : IsPreconnected (range f) := isPreconnected_range f.continuous
  apply ConnectedComponents.coe_eq_coe'.mpr
  exact hc.subset_connectedComponent ⟨⟨y,hy⟩,rfl⟩ ⟨⟨x,hx⟩,rfl⟩

theorem component_representatives_367_equal (i : Fin 9)
    (hi : i ∈ ({3,6,7} : Finset (Fin 9))) :
    componentRepresentative i = componentRepresentative 3 :=
  group_points_same_component _ _
    (member_trace_subset_group i hi (diskTraceCentre i).property)
    (member_trace_subset_group 3 (by decide) (diskTraceCentre 3).property)

/-- Seven actual contractible members cover the SAME whole attachment. -/
def reducedTrace : Fin 7 → Set stablePlane :=
  ![diskTrace 0,diskTrace 1,diskTrace 2,groupTrace,diskTrace 4,diskTrace 5,diskTrace 8]

theorem reducedTrace_cover : (⋃ i : Fin 7, reducedTrace i) = firstMacroOpenAttachment := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    fin_cases i
    · exact diskTrace_subset_full_attachment 0 hi
    · exact diskTrace_subset_full_attachment 1 hi
    · exact diskTrace_subset_full_attachment 2 hi
    · exact groupTrace_subset_full_attachment hi
    · exact diskTrace_subset_full_attachment 4 hi
    · exact diskTrace_subset_full_attachment 5 hi
    · exact diskTrace_subset_full_attachment 8 hi
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (all_eight_old_open_attachment_eq_nine_disk_traces.subset hx)
    fin_cases i
    · exact mem_iUnion.mpr ⟨0,hi⟩
    · exact mem_iUnion.mpr ⟨1,hi⟩
    · exact mem_iUnion.mpr ⟨2,hi⟩
    · exact mem_iUnion.mpr ⟨3,member_trace_subset_group 3 (by decide) hi⟩
    · exact mem_iUnion.mpr ⟨4,hi⟩
    · exact mem_iUnion.mpr ⟨5,hi⟩
    · exact mem_iUnion.mpr ⟨3,member_trace_subset_group 6 (by decide) hi⟩
    · exact mem_iUnion.mpr ⟨3,member_trace_subset_group 7 (by decide) hi⟩
    · exact mem_iUnion.mpr ⟨6,hi⟩

theorem reducedTrace_contractible (i : Fin 7) : ContractibleSpace ↥(reducedTrace i) := by
  fin_cases i
  · exact all_nine_whole_traces_contractible 0
  · exact all_nine_whole_traces_contractible 1
  · exact all_nine_whole_traces_contractible 2
  · exact groupTrace_contractible
  · exact all_nine_whole_traces_contractible 4
  · exact all_nine_whole_traces_contractible 5
  · exact all_nine_whole_traces_contractible 8

def representativeIndex : Fin 7 → Fin 9 := ![0,1,2,3,4,5,8]
def reducedComponentRepresentative (i : Fin 7) : ConnectedComponents ↥firstMacroOpenAttachment :=
  componentRepresentative (representativeIndex i)

theorem reducedComponentRepresentative_surjective :
    Function.Surjective reducedComponentRepresentative := by
  intro c
  obtain ⟨i,rfl⟩ := componentRepresentative_surjective c
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨3,(component_representatives_367_equal 6 (by decide)).symm⟩
  · exact ⟨3,(component_representatives_367_equal 7 (by decide)).symm⟩
  · exact ⟨6,rfl⟩

theorem actual_full_attachment_components_between_two_and_seven :
    2 ≤ Nat.card (ConnectedComponents ↥firstMacroOpenAttachment) ∧
      Nat.card (ConnectedComponents ↥firstMacroOpenAttachment) ≤ 7 := by
  refine ⟨full_attachment_component_bounds.1,?_⟩
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective
    reducedComponentRepresentative reducedComponentRepresentative_surjective

end RauzyN4.R148ActualRegroupedTraceContraction
