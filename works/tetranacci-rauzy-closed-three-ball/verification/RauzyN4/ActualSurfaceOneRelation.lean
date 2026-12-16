import RauzyN4.SurfaceDiskUniversalProperty
import RauzyN4.SurfaceChartNontrivial

/-! Genuine closed-surface producer. The small chart disk, the complete
connected compact core, and its exact original inclusion presentation are
constructed internally. No source presentation or free-core premise is input. -/
noncomputable section
open Set Topology
open scoped ContinuousMap Manifold
open DifferentialGeometry.Topology
namespace RauzyN4.ActualSurfaceOneRelation
open SurfaceDiskGoal ActualSurfaceChartDisk ActualSurfaceDiskGeometry
open SurfaceDiskRelationGoal ActualSurfaceDiskRelation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- The output disk may be arbitrarily localized away from the original basepoint. -/
theorem localized_surface_relation
    {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceDiskGoal.Plane S] [CompactSpace S] [PathConnectedSpace S]
    (p b : S) (hpb : p ≠ b) (N : Set S) (hN : IsOpen N) (hpN : p ∈ N) :
    ∃ d : ChartDisk S, d.chart 0 = p ∧ disk d ⊆ N ∩ {b}ᶜ ∧ b ∈ core d ∧
      IsCompact (core d) ∧ IsPathConnected (core d) ∧
      core d ∪ disk d = univ ∧ core d ∩ disk d = rim d ∧
      frontier (hole d) = rim d ∧ ExactDiskRelation d := by
  obtain ⟨d,hp,hd⟩ := exists_centered_chart_disk p b hpb N hN hpN
  have hb : b ∈ core d := by
    intro hh
    exact (hd (hole_subset_disk d hh)).2 rfl
  exact ⟨d,hp,hd,hb,core_compact d,core_pathConnected d,core_union_disk d,
    core_inter_disk d,frontier_hole d,exact_relation d⟩

/-- The puncture center too is produced; caller supplies only the original basepoint. -/
theorem original_frozen_goal : FrozenActualSurfaceRelationGoal := by
  intro S _ _ _ _ _ b
  obtain ⟨p,hpb⟩ := SurfaceChartNontrivial.exists_other_point b
  obtain ⟨d,_,_,hb,hc,hp,hu,_,hf,hrel⟩ :=
    localized_surface_relation p b hpb univ isOpen_univ (mem_univ p)
  exact ⟨d,hb,hc,hp,hu,hf,hrel⟩

/-- A path to the ACTUAL attaching-circle basepoint is also available in the
complete core; no changed ambient basepoint is silently introduced. -/
theorem original_based_quotient
    (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceDiskGoal.Plane S] [CompactSpace S] [PathConnectedSpace S]
    (b : S) :
    ∃ (d : ChartDisk S) (hb : b ∈ core d),
      ∃ q : Path (⟨b,hb⟩ : ↥(core d)) (boundaryLoop d 0),
        ∃ E : (FundamentalGroup ↥(core d) ⟨b,hb⟩ ⧸
            Subgroup.normalClosure {meridian d ⟨b,hb⟩ q}) ≃* FundamentalGroup S b,
          ∀ g, E (QuotientGroup.mk g) =
            FundamentalGroup.map (coreInclusion d) ⟨b,hb⟩ g := by
  obtain ⟨d,hb,_,hpc,_,_,hrel⟩ := original_frozen_goal S b
  letI : PathConnectedSpace ↥(core d) := isPathConnected_iff_pathConnectedSpace.mp hpc
  let q : Path (⟨b,hb⟩ : ↥(core d)) (boundaryLoop d 0) :=
    PathConnectedSpace.somePath _ _
  obtain ⟨E,hE⟩ := (hrel.2 ⟨b,hb⟩ q).2.2
  exact ⟨d,hb,q,E,hE⟩

end RauzyN4.ActualSurfaceOneRelation
