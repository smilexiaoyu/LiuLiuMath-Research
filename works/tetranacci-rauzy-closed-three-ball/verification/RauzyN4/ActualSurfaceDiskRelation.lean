import RauzyN4.FrozenActualSurfaceRelationGoal

/-! The all-surface map is exactly the inclusion of the actual complete core.
The one normal generator is the actual parametrized attaching boundary,
transported along any actual chosen connector in that core. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ActualSurfaceDiskRelation
open SurfaceDiskGoal ActualSurfaceDiskGeometry ActualSurfaceClosedCell SurfaceDiskRelationGoal
open ExteriorHandleCellAttachment
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {S : Type} [TopologicalSpace S] [T2Space S] (d : ChartDisk S)

def unionToSurface : C(↥(core d ∪ disk d),S) := ⟨Subtype.val,continuous_subtype_val⟩
theorem union_contains (x : S) : x ∈ core d ∪ disk d := by
  rw [core_union_disk d]
  exact mem_univ x

def surfaceToUnion : C(S,↥(core d ∪ disk d)) :=
  ⟨fun x => ⟨x,union_contains d x⟩,continuous_id.subtype_mk (union_contains d)⟩

theorem union_pi1_bijective (a : ↥(core d ∪ disk d)) :
    Function.Bijective (FundamentalGroup.map (unionToSurface d) a) := by
  constructor
  · intro g h he
    have hl (v : FundamentalGroup ↥(core d ∪ disk d) a) :
        FundamentalGroup.map (surfaceToUnion d) a.val
          (FundamentalGroup.map (unionToSurface d) a v) = v := by
      induction v using Path.Homotopic.Quotient.ind with
      | mk q => rfl
    exact (hl g).symm.trans ((congrArg (FundamentalGroup.map (surfaceToUnion d) a.val) he).trans (hl h))
  · intro g
    refine ⟨FundamentalGroup.map (surfaceToUnion d) a.val g,?_⟩
    induction g using Path.Homotopic.Quotient.ind with
    | mk q => rfl

theorem boundaryLoop_range :
    range (fun t => ((boundaryLoop d t : ↥(core d)) : S)) = rim d := by
  change range (fun t => ((attachedTwoCellBoundaryLoop (diskHomeomorph d)
    (core_closed d) (disk_closed d) (disk_boundary_exact d)
    (attachedTwoCellOverlapPoint (diskHomeomorph d) (disk_boundary_exact d)).1
    (attachedTwoCellOverlapPoint (diskHomeomorph d) (disk_boundary_exact d)).2 t : ↥(core d)) : S)) = _
  rw [attachedTwoCellBoundaryLoop_range_eq_inter]
  exact core_inter_disk d

theorem actual_pi1_surjective [ChartedSpace SurfaceDiskGoal.Plane S] [PathConnectedSpace S]
    (a : ↥(core d)) : Function.Surjective (FundamentalGroup.map (coreInclusion d) a) := by
  letI : PathConnectedSpace ↥(core d) := isPathConnected_iff_pathConnectedSpace.mp (core_pathConnected d)
  have hfirst := surjective_actual_inclusion (diskHomeomorph d) (core_closed d)
    (disk_closed d) (disk_boundary_exact d) a
  have hlast := (union_pi1_bijective d (⟨a.val,Or.inl a.property⟩)).2
  have hcomp : (FundamentalGroup.map (unionToSurface d) ⟨a.val,Or.inl a.property⟩).comp
      (FundamentalGroup.map (attachedCellUnionInclusion (X := core d) (D := disk d)) a) =
      FundamentalGroup.map (coreInclusion d) a := by
    ext g
    induction g using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  rw [← hcomp]
  exact hlast.comp hfirst

theorem actual_kernel_exact [ChartedSpace SurfaceDiskGoal.Plane S] [PathConnectedSpace S]
    (a : ↥(core d)) (q : Path a (boundaryLoop d 0)) :
    (FundamentalGroup.map (coreInclusion d) a).ker =
      Subgroup.normalClosure {meridian d a q} := by
  letI : PathConnectedSpace ↥(core d) := isPathConnected_iff_pathConnectedSpace.mp (core_pathConnected d)
  have hker := ker_actual_inclusion_eq_normalClosure_boundary_meridian
    (diskHomeomorph d) (core_closed d) (disk_closed d) (disk_boundary_exact d) a q
  have he : (FundamentalGroup.map (coreInclusion d) a).ker =
      (FundamentalGroup.map (attachedCellUnionInclusion (X := core d) (D := disk d)) a).ker := by
    ext g
    change FundamentalGroup.map (coreInclusion d) a g = 1 ↔
      FundamentalGroup.map (attachedCellUnionInclusion (X := core d) (D := disk d)) a g = 1
    have hc : FundamentalGroup.map (unionToSurface d) ⟨a.val,Or.inl a.property⟩
        (FundamentalGroup.map (attachedCellUnionInclusion (X := core d) (D := disk d)) a g) =
        FundamentalGroup.map (coreInclusion d) a g := by
      induction g using Path.Homotopic.Quotient.ind with
      | mk p => rfl
    rw [← hc]
    constructor
    · intro h
      exact (union_pi1_bijective d ⟨a.val,Or.inl a.property⟩).1 (h.trans (map_one _).symm)
    · intro h
      rw [h,map_one]
  exact he.trans hker

theorem actual_quotient_equivalence [ChartedSpace SurfaceDiskGoal.Plane S] [PathConnectedSpace S]
    (a : ↥(core d)) (q : Path a (boundaryLoop d 0)) :
    ∃ E : (FundamentalGroup ↥(core d) a ⧸ Subgroup.normalClosure {meridian d a q}) ≃*
        FundamentalGroup S a.val,
      ∀ g, E (QuotientGroup.mk g) = FundamentalGroup.map (coreInclusion d) a g := by
  let f := FundamentalGroup.map (coreInclusion d) a
  let Q := QuotientGroup.quotientMulEquivOfEq (actual_kernel_exact d a q).symm
  let E := QuotientGroup.quotientKerEquivOfSurjective f (actual_pi1_surjective d a)
  refine ⟨Q.trans E,?_⟩
  intro g
  rfl

theorem exact_relation [ChartedSpace SurfaceDiskGoal.Plane S] [PathConnectedSpace S] :
    ExactDiskRelation d := by
  refine ⟨boundaryLoop_range d,?_⟩
  intro a q
  exact ⟨actual_pi1_surjective d a,actual_kernel_exact d a q,actual_quotient_equivalence d a q⟩

end RauzyN4.ActualSurfaceDiskRelation
