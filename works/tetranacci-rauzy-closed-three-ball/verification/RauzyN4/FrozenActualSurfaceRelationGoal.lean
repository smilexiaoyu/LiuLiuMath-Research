import RauzyN4.ActualSurfaceClosedCell

/-! Freeze exact original maps and actual attaching-circle parameterization.
No kernel identity, free basis, disk datum or quotient equivalence is an input
to the final surface producer. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.SurfaceDiskRelationGoal
open SurfaceDiskGoal ActualSurfaceDiskGeometry ActualSurfaceClosedCell
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

def boundaryLoop {S : Type} [TopologicalSpace S] [T2Space S] (d : ChartDisk S) :
    freeLoop ↥(core d) :=
  attachedTwoCellBoundaryFreeLoop (diskHomeomorph d) (core_closed d) (disk_closed d)
    (disk_boundary_exact d)

def meridian {S : Type} [TopologicalSpace S] [T2Space S] (d : ChartDisk S)
    (a : ↥(core d)) (q : Path a (boundaryLoop d 0)) : FundamentalGroup ↥(core d) a :=
  loopRepresentativeAlong q (⟨boundaryLoop d,rfl⟩ : basedCircleLoop (boundaryLoop d 0))

/-- The precise based quotient, with the original inclusion as its evaluation. -/
def ExactDiskRelation {S : Type} [TopologicalSpace S] [T2Space S] (d : ChartDisk S) : Prop :=
  (range (fun t => ((boundaryLoop d t : ↥(core d)) : S)) = rim d) ∧
  ∀ (a : ↥(core d)) (q : Path a (boundaryLoop d 0)),
    Function.Surjective (FundamentalGroup.map (coreInclusion d) a) ∧
    (FundamentalGroup.map (coreInclusion d) a).ker = Subgroup.normalClosure {meridian d a q} ∧
    ∃ E : (FundamentalGroup ↥(core d) a ⧸ Subgroup.normalClosure {meridian d a q}) ≃*
        FundamentalGroup S a.val,
      ∀ g, E (QuotientGroup.mk g) = FundamentalGroup.map (coreInclusion d) a g

def FrozenActualSurfaceRelationGoal : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceDiskGoal.Plane S] [CompactSpace S] [PathConnectedSpace S],
    ∀ b : S, ∃ d : ChartDisk S, b ∈ core d ∧
      IsCompact (core d) ∧ IsPathConnected (core d) ∧
      core d ∪ disk d = univ ∧ frontier (hole d) = rim d ∧ ExactDiskRelation d

end RauzyN4.SurfaceDiskRelationGoal
