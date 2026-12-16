import RauzyN4.OriginalGridBoundary

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.CompactImageSmallLoopKernel
open DifferentialGeometry.Topology
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal ControlledGridGoal
open OriginalDiskReplacement CompactWholeMapHomotopy
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- One radius is chosen from the original WHOLE compact square image before
all centers, loops, and basepoints. The contraction is in the SAME closed-side
local domain N, never claimed to avoid its frontier. -/
theorem uniform_small_loop_kernel (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (D : C(ParameterSquare, ↥(closedSide inside ∩ O))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ParameterSquare,
      ∀ (b : ↥(openSide inside ∩ O)) (q : Path b b),
        (∀ t, dist (q t : Space3) (D z : Space3) < δ) →
        (q.map (localInclusion inside O).continuous).Homotopic
          (Path.refl (localInclusion inside O b)) := by
  let C : Set Space3 := Set.range (fun z => (D z : Space3))
  have hC : IsCompact C := isCompact_range (continuous_subtype_val.comp D.continuous)
  have hCN : C ⊆ closedSide inside ∩ O := by
    rintro _ ⟨z,rfl⟩
    exact (D z).property
  obtain ⟨δ,hδ,hclose⟩ := compact_whole_map_homotopy
    (closedSide inside) (closedSide_retraction inside) O hO C hC hCN
  refine ⟨δ,hδ,?_⟩
  intro z b q hq
  let G := pathToCircle (q.map (localInclusion inside O).continuous)
  have hnear (θ : loopCircle) : dist (G θ : Space3) (D z : Space3) < δ := by
    obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective θ
    change dist (pathToCircle (q.map (localInclusion inside O).continuous)
      (t.val : loopCircle) : Space3) (D z : Space3) < δ
    rw [pathToCircle_coe]
    exact hq t
  obtain ⟨J,_⟩ := hclose loopCircle (ContinuousMap.const loopCircle (D z)) G
    (fun _ => ⟨z,rfl⟩) hnear
  exact (pathToCircle_nullhomotopic_iff _).mp ⟨D z,⟨J.symm⟩⟩

end RauzyN4.CompactImageSmallLoopKernel
