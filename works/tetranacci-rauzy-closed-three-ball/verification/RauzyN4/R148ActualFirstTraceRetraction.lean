import RauzyN4.R148ActualFirstTraceInterface
import RauzyN4.R148ConvexTraceRelativeHomotopy

/-! The entire retained original first interface is an interval cut,
including exactly the endpoints still present in U0. A same-trace strong
homotopy retracts the entire first disk trace onto that exact seam. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualFirstTraceRetraction
open ReversingZipper OriginalStopping AffineCylinderInteriors
open R148ActualFirstTraceInterface R148ActualFirstMacroOpenRetention
open R148ActualFirstMacroNineDiskTraces R148ActualMacroPredecessorNormalization
open R148ActualRecursiveOpenPortPieceContractions R148DiskTraceContractions
open R148SelectedTripleRootNeighborhoods R148ActualFiveTraceBridges
open R148ActualRootArcExclusiveNeighborhoods R148ReturnColourSaturation
open R148ConvexTraceRelativeHomotopy
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def arcSource (t : Interval) : stablePlane :=
  ⟨(perimeterHomeomorph 4 0 t : R4), originalTile_subset_plane (by
    simpa only [translatedTile_zero] using
      (perimeterHomeomorph 4 0 t).property 0 (rootFamily_zero _))⟩

def arcMap : C(Interval,stablePlane) :=
  ⟨fun t => wordHomeomorph (word firstMacroOld2) (arcSource t),
    (wordHomeomorph _).continuous.comp
      ((continuous_subtype_val.comp (perimeterHomeomorph 4 0).continuous).subtype_mk _)⟩

theorem arcMap_injective : Function.Injective arcMap := by
  intro s t h
  apply (perimeterHomeomorph 4 0).injective
  exact Subtype.ext (congrArg (fun y : stablePlane => (y:R4)) ((wordHomeomorph (word firstMacroOld2)).injective h))

theorem arcMap_closedEmbedding : IsClosedEmbedding arcMap :=
  arcMap.continuous.isClosedEmbedding arcMap_injective

theorem arcMap_range : range arcMap = firstArc := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨arcSource t,(perimeterHomeomorph 4 0 t).property,rfl⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨t,ht⟩ := (perimeterHomeomorph 4 0).surjective ⟨(y:R4),hy⟩
    refine ⟨t,?_⟩
    have hs : arcSource t = y := Subtype.ext (congrArg (fun z : ↥(perimeterPiece 4 0) => (z:R4)) ht)
    change wordHomeomorph (word firstMacroOld2) (arcSource t) = x
    rw [hs]
    exact he

theorem firstArc_isCompact : IsCompact firstArc := by
  rw [←arcMap_range]
  exact isCompact_range arcMap.continuous

/-- Every strict parameter, not only ED's midpoint witness. -/
theorem all_strict_arc_parameters_retained (t : Interval)
    (ht0 : (0:ℝ) < t) (ht1 : (t:ℝ) < 1) : arcMap t ∈ firstMacroU0 := by
  have hf : rootArcFamily (perimeterArc 4 0) = ({4,1} : Finset (Fin 12)) := by decide
  have hr : (arcSource t:R4) ∈ rootContact 4 ∧ (arcSource t:R4) ∈ rootContact 1 := by
    have h := (perimeterHomeomorph 4 0 t).property
    change (arcSource t:R4) ∈ rootJointSet (rootArcFamily (perimeterArc 4 0)) at h
    rw [hf,rootJoint_pair_mem] at h
    exact ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩
  have hl : (arcSource t:R4) ≠ perimeterVertex 4 0 := by
    intro he
    have hh := (perimeterHomeomorph 4 0).injective
      (Subtype.ext (he.trans (perimeter_left 4 0).symm))
    have hval := congrArg (fun z : Interval => (z:ℝ)) hh
    change (t:ℝ) = 0 at hval
    exact (ne_of_gt ht0) hval
  have hh : (arcSource t:R4) ≠ perimeterVertex 4 (FourArcCircle.next 0) := by
    intro he
    have hx := (perimeterHomeomorph 4 0).injective
      (Subtype.ext (he.trans (perimeter_right 4 0).symm))
    have hval := congrArg (fun z : Interval => (z:ℝ)) hx
    change (t:ℝ) = 1 at hval
    exact (ne_of_lt ht1) hval
  have ht : arcSource t ∈ tripleExclusiveRegion 4 1 := by
    intro hbad
    obtain ⟨q,hq,hq0,hq4,hq1,hxq⟩ := (mem_tripleOtherCover_iff 4 1 (arcSource t:R4)).mp hbad
    apply no_other_tile_of_perimeter_interior 4 0
      (perimeterHomeomorph 4 0 t).property hl hh q hq hq0 _ hxq
    rw [hf]
    simpa only [rootFamily,Finset.image_insert,Finset.image_singleton,
      Finset.mem_insert,Finset.mem_singleton,not_or] using ⟨hq0,hq4,hq1⟩
  let N := selectedTripleRegion 4 1 Finset.univ Finset.univ
  have hn : arcSource t ∈ N := ⟨ht,
    root_avoids_excluded 4 Finset.univ (by simp) ⟨_,hr.1⟩,
    root_avoids_excluded 1 Finset.univ (by simp) ⟨_,hr.2⟩⟩
  have hsub : wordHomeomorph (word firstMacroOld2) '' N ⊆ firstCutUnion :=
    (image_mono (selectedTripleRegion_subset 4 1 Finset.univ Finset.univ)).trans (by
      rw [image_union]
      exact union_subset (first_pair_image_subset 0) (second_pair_image_subset 0))
  have ho := (wordHomeomorph (word firstMacroOld2)).isOpenMap N
    (selectedTripleRegion_isOpen 4 1 Finset.univ Finset.univ)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds ⟨_,hn,rfl⟩) hsub)

def parameterDomain : Set Interval := arcMap ⁻¹' firstMacroU0
def realParameters : Set ℝ := Subtype.val '' parameterDomain

theorem parameters_lower : Ioo (0:ℝ) 1 ⊆ realParameters := by
  intro t ht
  exact ⟨⟨t,ht.1.le,ht.2.le⟩,all_strict_arc_parameters_retained _ ht.1 ht.2,rfl⟩

theorem parameters_upper : realParameters ⊆ Icc (0:ℝ) 1 := by
  rintro _ ⟨t,_,rfl⟩
  exact t.property

theorem parameters_ordConnected : OrdConnected realParameters :=
  interval_sandwich_ordConnected realParameters parameters_lower parameters_upper

theorem parameters_nonempty : realParameters.Nonempty :=
  ⟨1/2,parameters_lower (by constructor <;> norm_num)⟩

theorem arc_image_parameters : arcMap '' parameterDomain = firstArcTrace := by
  change arcMap '' (arcMap ⁻¹' firstMacroU0) = firstArc ∩ firstMacroU0
  rw [image_preimage_eq_inter_range,arcMap_range,inter_comm]

def realParameterHomeomorph : ↥realParameters ≃ₜ ↥firstArcTrace :=
  (Topology.IsEmbedding.subtypeVal.homeomorphImage parameterDomain).symm.trans
    ((arcMap_closedEmbedding.isEmbedding.homeomorphImage parameterDomain).trans
      (Homeomorph.setCongr arc_image_parameters))

def seam : Set ↥(diskTrace 0) := Subtype.val ⁻¹' firstArc

theorem seam_closed : IsClosed seam := firstArc_isCompact.isClosed.preimage continuous_subtype_val

def seamHomeomorph : ↥seam ≃ₜ ↥firstArcTrace where
  toFun x := ⟨x.val.val,x.property,x.val.property.2⟩
  invFun x := ⟨⟨x.val,(first_trace_group_exact.symm.subset x.property).1⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem first_arc_trace_contractible : ContractibleSpace ↥firstArcTrace := by
  letI := parameters_ordConnected.convex.contractibleSpace parameters_nonempty
  exact realParameterHomeomorph.symm.contractibleSpace

/-- No unknown retraction or endpoint-retention flags are input. -/
theorem exists_first_trace_retraction :
    ∃ r : C(↥(diskTrace 0),↥seam), ∀ a : ↥seam, r a.val = a :=
  interval_seam_retraction seam seam_closed realParameters parameters_ordConnected
    parameters_nonempty (realParameterHomeomorph.trans seamHomeomorph.symm)

/-- The entire actual seam is fixed for the entire homotopy. -/
theorem exists_first_trace_seam_fixed_homotopy :
    ∃ r : C(↥(diskTrace 0),↥(diskTrace 0)),
      ∃ H : (ContinuousMap.id ↥(diskTrace 0)).Homotopy r,
        (∀ x, r x ∈ seam) ∧
        (∀ x ∈ seam, ∀ t : unitInterval, H (t,x) = x) := by
  obtain ⟨r,hr⟩ := exists_first_trace_retraction
  let R : C(↥(diskTrace 0),↥(diskTrace 0)) :=
    ⟨fun x => (r x).val,continuous_subtype_val.comp r.continuous⟩
  let D := flatDomain (traceDomain (wholeDiskMap 0) firstMacroU0)
  have hD : Convex ℝ D := flatDomain_convex _
    (R148ActualNineOpenDiskRetention.all_nine_model_open_disks_retained 0)
  let e := flatTraceHomeomorph (diskPiece 0) firstMacroU0 (wholeDiskMap 0)
  refine ⟨R,coordinateHomotopy D hD e R,fun x => (r x).property,?_⟩
  intro x hx t
  have hR : R x = x := congrArg (fun a : ↥seam => a.val) (hr ⟨x,hx⟩)
  exact coordinateHomotopy_fixed D hD e R x hR t

end RauzyN4.R148ActualFirstTraceRetraction
