import RauzyN4.FrozenKernelGridGoal
import RauzyN4.ControlledGridReplacement

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.OriginalKernelGrid
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
open SameKernelCommutatorGoal ControlledGridGoal ControlledEdgeGoal KernelGridGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem kernelSquare_bottom {inside : Bool} {O : Set Space3}
    {a : ↥(openSide inside ∩ O)} {p : Path a a}
    (H : (p.map (localInclusion inside O).continuous).Homotopy
      (Path.refl (localInclusion inside O a))) (s : unitInterval) :
    kernelSquare H (s,0) = localInclusion inside O (p s) :=
  H.map_zero_left s

theorem kernelSquare_boundary_open {inside : Bool} {O : Set Space3}
    {a : ↥(openSide inside ∩ O)} {p : Path a a}
    (H : (p.map (localInclusion inside O).continuous).Homotopy
      (Path.refl (localInclusion inside O a))) (z : ParameterSquare)
    (hz : OnBoundary z) : (kernelSquare H z : Space3) ∈ openSide inside := by
  rcases hz with h | h | h | h
  · change (H (z.2,z.1) : Space3) ∈ _
    rw [h, H.source]
    exact a.property.1
  · change (H (z.2,z.1) : Space3) ∈ _
    rw [h, H.target]
    exact a.property.1
  · change (H (z.2,z.1) : Space3) ∈ _
    rw [h]
    have he : H (0,z.1) = localInclusion inside O (p z.1) := H.map_zero_left z.1
    rw [he]
    exact (p z.1).property.1
  · change (H (z.2,z.1) : Space3) ∈ _
    rw [h]
    have he : H (1,z.1) = localInclusion inside O a := H.map_one_left z.1
    rw [he]
    exact a.property.1

/-- For EVERY element of the original fixed local kernel, construct an actual
representative, its full based nullhomotopy, a finite grid and all actual
open-side edge paths. The nullhomotopy, mesh and replacement data are outputs. -/
theorem original_kernel_grid : OriginalKernelGridGoal := by
  intro inside O hO a g hg ε hε
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g
  have hzero := MonoidHom.mem_ker.mp hg
  rw [← hp] at hzero
  have hph : (p.map (localInclusion inside O).continuous).Homotopic
      (Path.refl (localInclusion inside O a)) :=
    Path.Homotopic.Quotient.eq.mp hzero
  obtain ⟨H⟩ := hph
  obtain ⟨n, hn, hc, hR⟩ := ControlledGridReplacement.original_controlled_grid
    inside O hO (kernelSquare H) (kernelSquare_boundary_open H) ε hε
  exact ⟨p, hp, H, n, hn, hc, hR⟩

theorem original_frozen_goal : OriginalKernelGridGoal := original_kernel_grid

end RauzyN4.OriginalKernelGrid
