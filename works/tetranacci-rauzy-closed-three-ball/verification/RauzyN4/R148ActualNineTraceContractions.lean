import RauzyN4.R148ActualNineOpenDiskRetention
import Mathlib.SetTheory.Cardinal.Finite

/-! Actual contractions of all nine WHOLE open disk traces, with every
retained rim point preserved at time zero. The ambient firstMacroU0 and DZ
maps are unchanged. The full attachment has at most nine connected
components, by an explicit surjection of actual component representatives;
nine is NOT asserted to be its exact component count. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualNineTraceContractions
open OriginalStopping AffineCylinderInteriors
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroNineDiskTraces
open R148ActualNineOpenDiskRetention
open R148ActualRecursiveOpenPortPieceContractions R148DiskTraceContractions
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def diskTraceCentre (i : Fin 9) : ↥(diskTrace i) :=
  traceCentre (wholeDiskMap i) firstMacroU0 (all_nine_model_open_disks_retained i)

def diskTraceContraction (i : Fin 9) : (ContinuousMap.id ↥(diskTrace i)).Homotopy
    (ContinuousMap.const ↥(diskTrace i) (diskTraceCentre i)) :=
  traceContraction (wholeDiskMap i) firstMacroU0 (all_nine_model_open_disks_retained i)

theorem diskTraceContraction_zero (i : Fin 9) (x : ↥(diskTrace i)) :
    diskTraceContraction i (0,x) = x := (diskTraceContraction i).map_zero_left x

theorem diskTraceContraction_one (i : Fin 9) (x : ↥(diskTrace i)) :
    diskTraceContraction i (1,x) = diskTraceCentre i := (diskTraceContraction i).map_one_left x

theorem diskTraceContraction_fixed (i : Fin 9) (t : unitInterval) :
    diskTraceContraction i (t,diskTraceCentre i) = diskTraceCentre i :=
  traceContraction_fixed (wholeDiskMap i) firstMacroU0 (all_nine_model_open_disks_retained i) t

/-- Every positive time lies in the full original model's open disk. -/
theorem diskTraceContraction_positive (i : Fin 9) (t : unitInterval) (ht : 0 < (t:ℝ))
    (x : ↥(diskTrace i)) : (diskTraceContraction i (t,x) : stablePlane) ∈
      (fun u : ↥ModelDisk => (wholeDiskMap i u : stablePlane)) '' modelOpenDisk :=
  traceContraction_positive (wholeDiskMap i) firstMacroU0
    (all_nine_model_open_disks_retained i) t ht x

theorem all_nine_whole_traces_contractible (i : Fin 9) : ContractibleSpace ↥(diskTrace i) :=
  trace_contractible (wholeDiskMap i) firstMacroU0 (all_nine_model_open_disks_retained i)

theorem all_nine_whole_traces_simplyConnected (i : Fin 9) : SimplyConnectedSpace ↥(diskTrace i) :=
  trace_simplyConnected (wholeDiskMap i) firstMacroU0 (all_nine_model_open_disks_retained i)

theorem diskTrace_isPathConnected (i : Fin 9) : IsPathConnected (diskTrace i) := by
  letI := all_nine_whole_traces_contractible i
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem diskTrace_circle_filling (i : Fin 9) (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ diskTrace i) :
    ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ diskTrace i :=
  trace_circle_filling (wholeDiskMap i) firstMacroU0 (all_nine_model_open_disks_retained i) f hf

/-- Prefix transport preserves the entire actual trace, including rim points.
The filling is for a loop in ONE trace, not for an arbitrary loop in their union. -/
theorem prefixed_trace_circle_filling (stem : OriginalStopping.Blocks) (i : Fin 9)
    (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ wordHomeomorph (word stem) '' diskTrace i) :
    ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ wordHomeomorph (word stem) '' diskTrace i := by
  let e := wordHomeomorph (word stem)
  let g : C(PathDisk.Sphere,stablePlane) := (⟨e.symm,e.symm.continuous⟩ : C(stablePlane,stablePlane)).comp f
  have hg : range g ⊆ diskTrace i := by
    rintro x ⟨z,rfl⟩
    obtain ⟨y,hy,he⟩ := hf ⟨z,rfl⟩
    change e.symm (f z) ∈ diskTrace i
    rw [←he,Homeomorph.symm_apply_apply]
    exact hy
  obtain ⟨G,hG,himg⟩ := diskTrace_circle_filling i g hg
  refine ⟨(⟨e,e.continuous⟩ : C(stablePlane,stablePlane)).comp G,?_,?_⟩
  · apply ContinuousMap.ext
    intro z
    have hz := congrArg (fun h : C(PathDisk.Sphere,stablePlane) => h z) hG
    change e (G _) = f z
    change G _ = e.symm (f z) at hz
    exact (congrArg e hz).trans (e.apply_symm_apply (f z))
  · rintro x ⟨z,rfl⟩
    exact ⟨G z,himg ⟨z,rfl⟩,rfl⟩

theorem diskTrace_subset_full_attachment (i : Fin 9) : diskTrace i ⊆ firstMacroOpenAttachment := by
  rw [all_eight_old_open_attachment_eq_nine_disk_traces]
  intro x hx
  exact mem_iUnion.mpr ⟨i,hx⟩

def traceInclusion (i : Fin 9) : C(↥(diskTrace i),↥firstMacroOpenAttachment) :=
  ContinuousMap.inclusion (diskTrace_subset_full_attachment i)

def componentRepresentative (i : Fin 9) : ConnectedComponents ↥firstMacroOpenAttachment :=
  ConnectedComponents.mk (traceInclusion i (diskTraceCentre i))

/-- Actual components, not components of an assumed good-cover nerve. -/
theorem componentRepresentative_surjective : Function.Surjective componentRepresentative := by
  intro c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  have hx : (x:stablePlane) ∈ ⋃ i : Fin 9, diskTrace i :=
    all_eight_old_open_attachment_eq_nine_disk_traces.subset x.property
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  refine ⟨i,?_⟩
  letI := all_nine_whole_traces_contractible i
  apply ConnectedComponents.coe_eq_coe'.mpr
  have hconn : IsPreconnected (range (traceInclusion i)) :=
    isPreconnected_range (traceInclusion i).continuous
  exact hconn.subset_connectedComponent ⟨⟨x,hi⟩,rfl⟩ ⟨diskTraceCentre i,rfl⟩

theorem full_attachment_components_finite : Finite (ConnectedComponents ↥firstMacroOpenAttachment) :=
  Finite.of_surjective componentRepresentative componentRepresentative_surjective

theorem full_attachment_components_card_le_nine :
    Nat.card (ConnectedComponents ↥firstMacroOpenAttachment) ≤ 9 := by
  simpa only [Nat.card_fin] using
    Nat.card_le_card_of_surjective componentRepresentative componentRepresentative_surjective

end RauzyN4.R148ActualNineTraceContractions
