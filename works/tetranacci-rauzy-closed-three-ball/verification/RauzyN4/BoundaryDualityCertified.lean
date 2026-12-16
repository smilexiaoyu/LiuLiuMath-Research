import RauzyN4.IntegralComplementDegreeOneCertified
import RauzyN4.OriginalBoundaryCompactSupport
import RauzyN4.OriginalBoundaryObstacle

/-! Unconditional actual-boundary geometry and integral complement duality.
Local SIDE H1, cross-compactum duality naturality, and the closed-cover
neighborhood-cohomology assembly are NOT claimed to be paid here. -/
noncomputable section
namespace RauzyN4.BoundaryDualityCertified
set_option autoImplicit false
set_option Elab.async false

theorem original_far_disk : BoundaryFarDiskGoal.OriginalBoundaryFarDiskGoal :=
  OriginalBoundaryFarDisk.original_frozen_goal

theorem original_boundary_compact_support :
    BoundaryCompactSupportGoal.OriginalBoundaryCompactSupportGoal :=
  OriginalBoundaryCompactSupport.original_frozen_goal

theorem original_obstacle_overlap : BoundaryObstacleGoal.OriginalBoundaryObstacleGoal :=
  OriginalBoundaryObstacle.original_frozen_goal

theorem integral_complement_comparison :
    IntegralComplementDegreeOneGoal.IntegralComplementDegreeOneGoal :=
  IntegralComplementDegreeOneCertified.original_frozen_goal

theorem original_global_integer_H1 :
    IntegralComplementDegreeOneGoal.OriginalCompactifiedComplementH1Goal :=
  IntegralComplementDegreeOneCertified.original_compactified_complement_H1

theorem original_boundary_sphere_retained : Goals.RelativeBoundarySphere :=
  R148BoundarySphereGluing.relative_boundary_sphere

/-- Still CONDITIONAL: retaining this exact goal cannot pay its hypothesis. -/
theorem prior_kernel_reduction_retained :
    BoundaryIntegerKernelGoal.BoundaryIntegerH1SufficesGoal :=
  BoundaryIntegerKernelCertified.original_frozen_goal

theorem prior_all_scale_normal_generation_retained :
    SmallKernelGenerationGoal.AllScaleKernelNormalGenerationGoal :=
  SmallLoopKernelCertified.original_frozen_goal

theorem prior_terminal_forest_retained :
    GeneratorTerminalForestGoal.FrozenGeneratorTerminalForestGoal :=
  TerminalForestCertified.original_frozen_goal

end RauzyN4.BoundaryDualityCertified
