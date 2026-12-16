import RauzyN4.CompactWholeMapHomotopy

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalDiskReplacement
open R148ActualEuclideanBoundarySphere R148ActualClosedSideANE
open SameKernelHomotopyGoal CompactWholeMapHomotopy
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The actual original closed sides supply the retractions internally. -/
theorem closedSide_retraction (inside : Bool) :
    ANR.NeighborhoodRetraction (subspaceInclusion (closedSide inside)) := by
  cases inside with
  | false => exact closureOutside_neighborhoodRetraction
  | true => exact euclideanTile_neighborhoodRetraction

/-- A literal disk map, not an assumed nullhomotopy, supplies the contraction. -/
theorem disk_map_nullhomotopic {Y : Type} [TopologicalSpace Y]
    (D : C(PathDisk.Disk, Y)) : D.Nullhomotopic := by
  let o : PathDisk.Disk := ⟨0, by simp⟩
  let L : C(unitInterval × PathDisk.Disk, PathDisk.Disk) :=
    ⟨fun z => ⟨(1 - (z.1 : ℝ)) • (z.2 : ℂ) + (z.1 : ℝ) • (0 : ℂ),
      (convex_closedBall (0 : ℂ) 1) z.2.property o.property
        (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)⟩, by
      apply Continuous.subtype_mk
      fun_prop⟩
  refine ⟨D o, ⟨{
    toContinuousMap := D.comp L
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro z
    change D (L (0,z)) = D z
    congr 1
    apply Subtype.ext
    simp [L]
  · intro z
    change D (L (1,z)) = D o
    congr 1
    apply Subtype.ext
    simp [L, o]

theorem actual_pi1_comp {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) =
      FundamentalGroup.map (g.comp f) x a := by
  induction a using Path.Homotopic.Quotient.ind with
  | mk p => rfl

/-- The compact disk image selects a tolerance BEFORE any replacement space.
The entire replacement is nullhomotopic in the SAME fixed N = closedSide ∩ O.
Consequently all its loop generators land in the SAME original kernel. -/
theorem original_disk_replacement : OriginalDiskReplacementGoal := by
  intro inside O hO D
  let C : Set Space3 := Set.range (fun z => (D z : Space3))
  have hC : IsCompact C := isCompact_range (continuous_subtype_val.comp D.continuous)
  have hCN : C ⊆ closedSide inside ∩ O := by
    rintro _ ⟨z, rfl⟩
    exact (D z).property
  obtain ⟨δ, hδ, hclose⟩ := compact_whole_map_homotopy
    (closedSide inside) (closedSide_retraction inside) O hO C hC hCN
  refine ⟨δ, hδ, ?_⟩
  intro X _ r h hdist
  obtain ⟨H, hfix⟩ := hclose X (D.comp r) ((localInclusion inside O).comp h)
    (fun x => ⟨r x, rfl⟩) hdist
  have hnull : ((localInclusion inside O).comp h).Nullhomotopic := by
    obtain ⟨y, ⟨J⟩⟩ := (disk_map_nullhomotopic D).comp_left r
    exact ⟨y, ⟨H.symm.trans J⟩⟩
  refine ⟨H, hfix, hnull, ?_⟩
  intro x g
  rw [actual_pi1_comp]
  exact fundamentalGroup_map_eq_one_of_nullhomotopic _ hnull x g

theorem original_frozen_goal : OriginalDiskReplacementGoal := original_disk_replacement
end RauzyN4.OriginalDiskReplacement
