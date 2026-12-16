import RauzyN4.R148ActualSecondMacroSharedArcRetention
import RauzyN4.R148ArcTraceRelativeCollapse
import RauzyN4.R148ActualFirstTraceCollapse
import RauzyN4.R148ActualSecondMacroCompleteContactAtlas
import Mathlib.Tactic

/-!
The entire actual mixed21/1 open contact strongly collapses to its second
whole disk trace. The first trace is retracted onto the actual retained
shared arc using real interval coordinates and the already proved convex
root-disk trace coordinates. The homotopy fixes every retained seam point.
Two relatively closed pieces permit pasting this homotopy with the identity
on the second trace. Its existing contraction then contracts the entire
actual union and gives exact continuous circle fillings there.

No open-cover argument, unproved neighbourhood, or ambient fundamental-group
zero map is used. Author staging candidate: this worker has not run Lean.
-/
noncomputable section
open Set Topology
open scoped ContinuousMap

namespace RauzyN4.R148ActualSecondMacroMixedOpenCollapse
open OriginalStopping AffineCylinderInteriors ReversingZipper
open R148ActualSecondMacroLiteralCells R148ActualSecondMacroReturnOpenPorts
open R148ActualSecondMacroSharedArcRetention
open R148ActualRecursiveOpenDiskPorts
open R148ActualRecursiveOpenPortPieceContractions R148DiskTraceContractions
open R148ArcTraceRelativeCollapse R148ActualFirstTraceCollapse
open R148ActualSecondMacroCompleteContactAtlas

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def sharedArcMap : C(unitInterval,stablePlane) :=
  ⟨sharedArcPoint,continuous_subtype_val.comp sharedArcIntervalHomeomorph.continuous⟩

theorem sharedArcMap_injective : Function.Injective sharedArcMap := by
  intro t s h
  apply sharedArcIntervalHomeomorph.injective
  exact Subtype.ext h

theorem sharedArcMap_range : range sharedArcMap = sharedArc := shared_arc_eq_range.symm

theorem sharedArcMap_strict_retained (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) (t : unitInterval)
    (ht0 : (0 : ℝ) < t) (ht1 : (t : ℝ) < 1) : sharedArcMap t ∈ interior P0 := by
  apply strict_shared_arc_retained P0 hP0 t
  · intro he
    have hv := congrArg (fun s : unitInterval => (s : ℝ)) he
    change (t : ℝ) = 0 at hv
    linarith
  · intro he
    have hv := congrArg (fun s : unitInterval => (s : ℝ)) he
    change (t : ℝ) = 1 at hv
    linarith

/-- A real retraction and homotopy in the entire trace4, fixed on the whole
retained common arc. Every premise is the actual geometric result above. -/
theorem exists_actual_first_trace_seam_fixed_homotopy (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) :
    ∃ r : C(↥(returnOpenPort 4 P0),↥(returnOpenPort 4 P0)),
      ∃ H : (ContinuousMap.id ↥(returnOpenPort 4 P0)).Homotopy r,
        (∀ x, (r x : stablePlane) ∈ sharedArc) ∧
        (∀ x : ↥(returnOpenPort 4 P0), (x : stablePlane) ∈ sharedArc →
          ∀ t : unitInterval, H (t,x) = x) := by
  have hs : range sharedArcMap ∩ interior P0 ⊆ returnPortCarrier 4 := by
    rintro x ⟨hx,_⟩
    rw [sharedArcMap_range] at hx
    exact hx.1
  obtain ⟨r,H,hr,hfix⟩ := arc_trace_seam_fixed
    (returnPortCarrier 4) (interior P0) (returnPortDiskMap 4)
    (return_port_model_open_disk_retained 4 P0 hP0)
    sharedArcMap sharedArcMap_injective (sharedArcMap_strict_retained P0 hP0) hs
  rw [sharedArcMap_range] at hr hfix
  exact ⟨r,H,hr,hfix⟩

/-- Compactness is derived from the whole actual disk parametrization. -/
theorem actual_return_carrier_isCompact (i : Fin 6) : IsCompact (returnPortCarrier i) := by
  letI : CompactSpace ↥ModelDisk := isCompact_iff_compactSpace.mp
    (isCompact_closedBall (0 : ModelPlane) 1)
  have h := isCompact_range (continuous_subtype_val.comp (returnPortDiskMap i).continuous)
  change IsCompact (range (fun u : ↥ModelDisk =>
    (returnPortDiskMap i u : stablePlane))) at h
  have hr : range (fun u : ↥ModelDisk => (returnPortDiskMap i u : stablePlane)) =
      returnPortCarrier i := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact (returnPortDiskMap i u).property
    · intro hx
      obtain ⟨u,hu⟩ := (returnPortDiskMap i).surjective ⟨x,hx⟩
      exact ⟨u,congrArg Subtype.val hu⟩
  rwa [hr] at h

theorem first_trace_subset_actual_mixed_union (P0 : Set stablePlane) :
    returnOpenPort 4 P0 ⊆ mixed21OneOpenPort P0 := by
  rw [mixed21_one_open_port_eq_two_traces]
  exact subset_union_left

theorem second_trace_subset_actual_mixed_union (P0 : Set stablePlane) :
    returnOpenPort 5 P0 ⊆ mixed21OneOpenPort P0 := by
  rw [mixed21_one_open_port_eq_two_traces]
  exact subset_union_right

def mixedLeftPart (P0 : Set stablePlane) : Set ↥(mixed21OneOpenPort P0) :=
  Subtype.val ⁻¹' returnPortCarrier 4

def mixedRightPart (P0 : Set stablePlane) : Set ↥(mixed21OneOpenPort P0) :=
  Subtype.val ⁻¹' returnPortCarrier 5

theorem mixed_left_part_isClosed (P0 : Set stablePlane) : IsClosed (mixedLeftPart P0) :=
  (actual_return_carrier_isCompact 4).isClosed.preimage continuous_subtype_val

theorem mixed_right_part_isClosed (P0 : Set stablePlane) : IsClosed (mixedRightPart P0) :=
  (actual_return_carrier_isCompact 5).isClosed.preimage continuous_subtype_val

theorem mixed_left_part_mem_iff (P0 : Set stablePlane) (x : ↥(mixed21OneOpenPort P0)) :
    x ∈ mixedLeftPart P0 ↔ (x : stablePlane) ∈ returnOpenPort 4 P0 :=
  ⟨fun h => ⟨h,x.property.2⟩,fun h => h.1⟩

theorem mixed_right_part_mem_iff (P0 : Set stablePlane) (x : ↥(mixed21OneOpenPort P0)) :
    x ∈ mixedRightPart P0 ↔ (x : stablePlane) ∈ returnOpenPort 5 P0 :=
  ⟨fun h => ⟨h,x.property.2⟩,fun h => h.1⟩

theorem mixed_parts_cover (P0 : Set stablePlane) :
    mixedLeftPart P0 ∪ mixedRightPart P0 = univ := by
  apply eq_univ_of_forall
  intro x
  have hx := (mixed21_one_open_port_eq_two_traces P0).subset x.property
  rcases hx with hx | hx
  · exact Or.inl hx.1
  · exact Or.inr hx.1

def mixedLeftPartHomeomorph (P0 : Set stablePlane) :
    ↥(mixedLeftPart P0) ≃ₜ ↥(returnOpenPort 4 P0) where
  toFun x := ⟨x.val.val,x.property,x.val.property.2⟩
  invFun x := ⟨⟨x.val,first_trace_subset_actual_mixed_union P0 x.property⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Strong collapse of the complete actual mixed open contact to its second
disk trace. The second trace is pointwise fixed at every time. -/
theorem exists_actual_mixed_relative_collapse (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) :
    ∃ f : C(↥(mixed21OneOpenPort P0),↥(mixed21OneOpenPort P0)),
      ∃ H : (ContinuousMap.id ↥(mixed21OneOpenPort P0)).Homotopy f,
        (∀ x, (f x : stablePlane) ∈ returnOpenPort 5 P0) ∧
        (∀ x : ↥(mixed21OneOpenPort P0), (x : stablePlane) ∈ returnOpenPort 5 P0 →
          ∀ t : unitInterval, H (t,x) = x) := by
  obtain ⟨r,H,hr,hfix⟩ := exists_actual_first_trace_seam_fixed_homotopy P0 hP0
  let e := mixedLeftPartHomeomorph P0
  let rL : C(↥(mixedLeftPart P0),↥(mixedLeftPart P0)) :=
    ⟨fun x => e.symm (r (e x)),e.symm.continuous.comp (r.continuous.comp e.continuous)⟩
  let HL : (ContinuousMap.id ↥(mixedLeftPart P0)).Homotopy rL := {
    toFun := fun tx => e.symm (H (tx.1,e tx.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun x =>
      (congrArg e.symm (H.map_zero_left (e x))).trans (e.symm_apply_apply x)
    map_one_left := fun x => congrArg e.symm (H.map_one_left (e x)) }
  have hend (x : ↥(mixedLeftPart P0)) :
      (rL x : ↥(mixed21OneOpenPort P0)) ∈ mixedRightPart P0 := by
    change (r (e x) : stablePlane) ∈ returnPortCarrier 5
    exact (hr (e x)).2
  have hfixed (x : ↥(mixedLeftPart P0))
      (hx : (x : ↥(mixed21OneOpenPort P0)) ∈ mixedRightPart P0)
      (t : unitInterval) : HL (t,x) = x := by
    have hs : (e x : stablePlane) ∈ sharedArc := ⟨(e x).property.1,hx⟩
    exact (congrArg e.symm (hfix (e x) hs t)).trans (e.symm_apply_apply x)
  obtain ⟨f,K,hendK,hfixK⟩ := closed_leaf_collapse
    (mixedLeftPart P0) (mixedRightPart P0)
    (mixed_left_part_isClosed P0) (mixed_right_part_isClosed P0)
    (mixed_parts_cover P0) rL HL hend hfixed
  exact ⟨f,K,fun x => (mixed_right_part_mem_iff P0 _).mp (hendK x),
    fun x hx t => hfixK x ((mixed_right_part_mem_iff P0 x).mpr hx) t⟩

def secondTraceInclusion (P0 : Set stablePlane) :
    C(↥(returnOpenPort 5 P0),↥(mixed21OneOpenPort P0)) :=
  ContinuousMap.inclusion (second_trace_subset_actual_mixed_union P0)

/-- A genuine constructed contraction of the full actual mixed open union. -/
theorem exists_actual_mixed_open_contraction (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) :
    ∃ c : ↥(mixed21OneOpenPort P0),
      Nonempty ((ContinuousMap.id ↥(mixed21OneOpenPort P0)).Homotopy
        (ContinuousMap.const _ c)) := by
  obtain ⟨f,H,hf,_⟩ := exists_actual_mixed_relative_collapse P0 hP0
  let r : C(↥(mixed21OneOpenPort P0),↥(returnOpenPort 5 P0)) :=
    ⟨fun x => ⟨(f x : stablePlane),hf x⟩,
      (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  let inc := secondTraceInclusion P0
  let c := inc (returnOpenPortCentre 5 P0 hP0)
  let H5 := returnOpenPortContraction 5 P0 hP0
  let K : f.Homotopy (ContinuousMap.const _ c) := {
    toFun := fun tx => inc (H5 (tx.1,r tx.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun x => congrArg inc (H5.map_zero_left (r x))
    map_one_left := fun x => congrArg inc (H5.map_one_left (r x)) }
  exact ⟨c,⟨H.trans K⟩⟩

theorem actual_mixed_open_contact_contractible (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) : ContractibleSpace ↥(mixed21OneOpenPort P0) :=
  (contractible_iff_id_nullhomotopic ↥(mixed21OneOpenPort P0)).mpr
    (exists_actual_mixed_open_contraction P0 hP0)

theorem actual_mixed_open_contact_simplyConnected (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) : SimplyConnectedSpace ↥(mixed21OneOpenPort P0) := by
  letI := actual_mixed_open_contact_contractible P0 hP0
  infer_instance

/-- Every supplied complete circle is filled with exactly the same boundary
map, entirely in the original mixed21/1 open contact. -/
theorem actual_mixed_open_contact_exact_circle_filling (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ mixed21OneOpenPort P0) :
    ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ mixed21OneOpenPort P0 := by
  let fc : C(PathDisk.Sphere,↥(mixed21OneOpenPort P0)) :=
    ⟨fun z => ⟨f z,hf ⟨z,rfl⟩⟩,f.continuous.subtype_mk _⟩
  obtain ⟨c,⟨H⟩⟩ := exists_actual_mixed_open_contraction P0 hP0
  let J : fc.Homotopy (ContinuousMap.const _ c) := {
    toFun := fun tz => H (tz.1,fc tz.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (fc.continuous.comp continuous_snd))
    map_zero_left := fun z => H.map_zero_left (fc z)
    map_one_left := fun z => H.map_one_left (fc z) }
  obtain ⟨g,hg⟩ := DifferentialGeometry.Topology.exists_continuous_closedBall_of_nullhomotopic
    (E := ℂ) (show fc.Nullhomotopic from ⟨c,⟨J⟩⟩)
  let F : C(PathDisk.Disk,stablePlane) :=
    ⟨fun z => (g z : stablePlane),continuous_subtype_val.comp g.continuous⟩
  refine ⟨F,?_,?_⟩
  · apply ContinuousMap.ext
    intro z
    exact congrArg (fun k : C(PathDisk.Sphere,↥(mixed21OneOpenPort P0)) =>
      (k z : stablePlane)) hg
  · rintro x ⟨z,rfl⟩
    exact (g z).property

theorem literal_actual_mixed_open_contact_contractible :
    ContractibleSpace ↥(mixed21OneOpenPort secondCutUnion) :=
  actual_mixed_open_contact_contractible secondCutUnion (return_port_support_subset_literal 4)

theorem whole63_actual_mixed_open_contact_contractible :
    ContractibleSpace ↥(mixed21OneOpenPort secondWholePredecessorUnion) :=
  actual_mixed_open_contact_contractible secondWholePredecessorUnion
    ((return_port_support_subset_literal 4).trans second_cut_union_subset_whole_predecessor_union)

theorem literal_actual_mixed_open_contact_exact_circle_filling
    (f : C(PathDisk.Sphere,stablePlane)) (hf : range f ⊆ mixed21OneOpenPort secondCutUnion) :
    ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ mixed21OneOpenPort secondCutUnion :=
  actual_mixed_open_contact_exact_circle_filling secondCutUnion
    (return_port_support_subset_literal 4) f hf

theorem whole63_actual_mixed_open_contact_exact_circle_filling
    (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ mixed21OneOpenPort secondWholePredecessorUnion) :
    ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ mixed21OneOpenPort secondWholePredecessorUnion :=
  actual_mixed_open_contact_exact_circle_filling secondWholePredecessorUnion
    ((return_port_support_subset_literal 4).trans second_cut_union_subset_whole_predecessor_union) f hf

theorem literal_actual_mixed_open_contact_inside :
    mixed21OneOpenPort secondCutUnion ⊆ interior (planeTranslate 0) := by
  intro x hx
  exact second_whole63_union_inside
    (second_cut_union_subset_whole_predecessor_union (interior_subset hx.2))

theorem whole63_actual_mixed_open_contact_inside :
    mixed21OneOpenPort secondWholePredecessorUnion ⊆ interior (planeTranslate 0) := by
  intro x hx
  exact second_whole63_union_inside (interior_subset hx.2)

/-- Exact circle filling in the same original open inside, with range still
in the entire actual literal14 mixed contact. -/
theorem literal_actual_mixed_open_contact_exact_circle_filling_inside
    (f : C(PathDisk.Sphere,stablePlane)) (hf : range f ⊆ mixed21OneOpenPort secondCutUnion) :
    ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ mixed21OneOpenPort secondCutUnion ∧
      range F ⊆ interior (planeTranslate 0) := by
  obtain ⟨F,hboundary,hcontact⟩ := literal_actual_mixed_open_contact_exact_circle_filling f hf
  exact ⟨F,hboundary,hcontact,hcontact.trans literal_actual_mixed_open_contact_inside⟩

/-- Exact circle filling in the same original open inside, with range still
in the entire actual whole63 mixed contact. -/
theorem whole63_actual_mixed_open_contact_exact_circle_filling_inside
    (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ mixed21OneOpenPort secondWholePredecessorUnion) :
    ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ mixed21OneOpenPort secondWholePredecessorUnion ∧
      range F ⊆ interior (planeTranslate 0) := by
  obtain ⟨F,hboundary,hcontact⟩ := whole63_actual_mixed_open_contact_exact_circle_filling f hf
  exact ⟨F,hboundary,hcontact,hcontact.trans whole63_actual_mixed_open_contact_inside⟩

end RauzyN4.R148ActualSecondMacroMixedOpenCollapse
