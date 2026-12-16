import RauzyN4.FrozenSmallKernelGenerationGoal
import RauzyN4.OriginalFiniteKernelRelators

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.SmallLoopKernelCertified
open DifferentialGeometry.Topology
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open OriginalGridBoundary OriginalGridRelators ActualPathGrid
open SmallKernelGenerationGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Equality transport preserves the SAME actual connecting path. -/
theorem idTransport_word {X : Type} [TopologicalSpace X] {a b x : X}
    (h : a = b) (α : Path a x) (q : Path x x) :
    idTransport h (word α q α) =
      fundamentalGroupChangeBasepoint (α.cast h.symm rfl) (Path.Homotopic.Quotient.mk q) := by
  cases h
  rw [idTransport_refl]
  rfl

theorem transported_mem_kernel_iff_null {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (j : C(X,Y))
    {a b : X} (β : Path a b) (q : Path b b) :
    fundamentalGroupChangeBasepoint β (Path.Homotopic.Quotient.mk q) ∈
      (FundamentalGroup.map j a).ker ↔
      (q.map j.continuous).Homotopic (Path.refl (j b)) := by
  constructor
  · intro hk
    change FundamentalGroup.map j a
      (fundamentalGroupChangeBasepoint β (Path.Homotopic.Quotient.mk q)) = 1 at hk
    rw [← fundamentalGroupChangeBasepoint_map] at hk
    have hz := (fundamentalGroupChangeBasepoint (β.map j.continuous)).injective
      (hk.trans (map_one _).symm)
    exact Path.Homotopic.Quotient.eq.mp hz
  · intro hq
    change FundamentalGroup.map j a
      (fundamentalGroupChangeBasepoint β (Path.Homotopic.Quotient.mk q)) = 1
    rw [← fundamentalGroupChangeBasepoint_map]
    have hz : FundamentalGroup.map j b (Path.Homotopic.Quotient.mk q) = 1 :=
      Path.Homotopic.Quotient.eq.mpr hq
    rw [hz, map_one]

/-- The actual fixed kernel is normally generated at EVERY positive scale.
The generating set is defined by actual small loops, not by output grids.
This is NOT finite generation of the whole kernel and NOT its perfection. -/
theorem original_all_scale_normal_generation : AllScaleKernelNormalGenerationGoal := by
  intro inside O hO a ε hε
  letI : (localKernel inside O a).Normal := by unfold localKernel; infer_instance
  apply le_antisymm
  · intro g hg
    obtain ⟨p,hp,H,n,hn,η,hη,R,hgN,hf⟩ :=
      OriginalFiniteKernelRelators.original_finite_kernel_relators inside O hO a g hg ε hε
    have hsub : Set.range (faceRelator H R) ⊆ smallKernelRelators inside O a ε := by
      rintro _ ⟨ij,rfl⟩
      let d := actualGrid H R
      let b := d.point ij.1.castSucc ij.2.castSucc
      let q := d.face ij.1 ij.2
      let β : Path a b := (d.anchors ij.1.castSucc ij.2.castSucc).cast
        (left_point H R 0).symm rfl
      have he : faceRelator H R ij =
          fundamentalGroupChangeBasepoint β (Path.Homotopic.Quotient.mk q) :=
        idTransport_word (left_point H R 0) _ _
      have hk := (hf ij).1
      rw [he] at hk
      have hnull := (transported_mem_kernel_iff_null (localInclusion inside O) β q).mp hk
      exact ⟨b,q,β,KernelGridGoal.kernelSquare H
        (ControlledGridGoal.position (ij.1.castSucc,ij.2.castSucc)),(hf ij).2,hnull,he⟩
    exact (Subgroup.normalClosure_mono hsub) hgN
  · apply Subgroup.normalClosure_le_normal
    rintro g ⟨b,q,β,c,hsmall,hnull,rfl⟩
    exact (transported_mem_kernel_iff_null (localInclusion inside O) β q).mpr hnull

theorem original_frozen_goal : AllScaleKernelNormalGenerationGoal :=
  original_all_scale_normal_generation

theorem finite_relators_retained : OriginalFiniteRelatorsGoal.OriginalFiniteKernelRelatorsGoal :=
  OriginalFiniteKernelRelators.original_frozen_goal

theorem same_kernel_integer_boundary_retained :
    SameKernelCommutatorGoal.OriginalSameKernelCommutatorGoal :=
  SameKernelIntegralBoundary.original_frozen_goal

theorem original_boundary_sphere_retained : Goals.RelativeBoundarySphere :=
  R148BoundarySphereGluing.relative_boundary_sphere

end RauzyN4.SmallLoopKernelCertified
