import RauzyN4.FrozenOriginalSmallSourceKernelGoal
import RauzyN4.SameKernelIntegralBoundary

/-! A genuinely small source maps into the same original local kernel.

The smallness radius is produced by the already proved replacement theorem
for the constant actual disk at the specified closed-side point.  In
particular, no nullhomotopy or kernel membership is requested as input to
the original-side theorem.  The direction is source-to-kernel; this module
does not assert that the source maps onto the kernel.
-/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.OriginalSmallSourceKernel
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open OriginalSmallSourceKernelGoal SameKernelIntegralBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Restricting to the proved kernel image and changing basepoint preserve
exactly the injectivity of the original source inclusion. -/
theorem sourceToKernel_injective_iff
    {X A N : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace N]
    (h : C(X,A)) (j : C(A,N)) (hn : (j.comp h).Nullhomotopic)
    (x : X) (a : A) (β : Path a (h x)) :
    Function.Injective (sourceToKernel h j hn x a β) ↔
      Function.Injective (FundamentalGroup.map h x) := by
  constructor
  · intro hφ u v huv
    apply hφ
    apply Subtype.ext
    change fundamentalGroupChangeBasepoint β (FundamentalGroup.map h x u) =
      fundamentalGroupChangeBasepoint β (FundamentalGroup.map h x v)
    rw [huv]
  · intro hh u v huv
    apply hh
    apply (fundamentalGroupChangeBasepoint β).injective
    exact congrArg (fun z : (FundamentalGroup.map j a).ker => z.val) huv

/-- The whole small source is nullhomotopic in the fixed closed side, and
its actual transported based map therefore factors through the same κ.
The quantified radius is independent of the source and of all connectors. -/
theorem original_small_source_kernel : FrozenOriginalSmallSourceKernelGoal := by
  intro inside O hO p
  let D : C(PathDisk.Disk, ↥(closedSide inside ∩ O)) := ContinuousMap.const _ p
  obtain ⟨δ, hδ, hreplace⟩ :=
    OriginalDiskReplacement.original_disk_replacement inside O hO D
  refine ⟨δ, hδ, ?_⟩
  intro X _ h hdist
  let o : PathDisk.Disk := ⟨0, by simp⟩
  let r : C(X, PathDisk.Disk) := ContinuousMap.const _ o
  obtain ⟨H, hfixed, hn, hzero⟩ := hreplace X r h (by simpa [D] using hdist)
  refine ⟨hn, ?_⟩
  intro x a β
  refine ⟨sourceToKernel h (localInclusion inside O) hn x a β, rfl, ?_⟩
  exact sourceToKernel_injective_iff h (localInclusion inside O) hn x a β

theorem original_frozen_goal : FrozenOriginalSmallSourceKernelGoal :=
  original_small_source_kernel

end RauzyN4.OriginalSmallSourceKernel
