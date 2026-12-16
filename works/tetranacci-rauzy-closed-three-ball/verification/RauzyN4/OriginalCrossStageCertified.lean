import RauzyN4.OriginalCapturedCrossStage
import RauzyN4.OriginalCrossStageDisk

/-! The original cross-stage bottleneck is reduced to an actual FINITE
compression disk. Beyond one uniform capturing stage, the unchanged
interlayer is a genuine compact pi1-core and the late surface is pi1-
isomorphic to its original closed end, OR there is an actual essential
late disk. The good alternative is NOT asserted to occur automatically. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCrossStageCertified
open R148ActualSphereCompactification SphericalCoreDomains OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalCompactLayer OriginalLayerMaps OriginalLayerExhaustion
open CrossStageGoal CrossStageDiskGoal CapturedCrossStageGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem original_frozen_transition_criterion:FrozenOriginalTransitionCriterion:=
  OriginalCrossStageCriterion.original_frozen_criterion

theorem original_frozen_finite_disk_obstruction:FrozenOriginalFiniteObstruction:=
  OriginalCrossStageDisk.original_frozen_obstruction

theorem original_frozen_uniform_core_or_disk:FrozenUniformOriginalCoreOrDisk:=by
  intro O hO p hp m
  obtain ⟨N,hmN,hcap⟩:=OriginalEndLayerGenerators.all_ends_uniform_capture O hO p hp m
  refine ⟨N,hmN,?_⟩
  intro n hn i
  have hmn:m < n:=lt_of_lt_of_le hmN hn
  let C:=sequence O hO p hp m
  let D:=sequence O hO p hp n
  let hCD:=strict_nested O hO p hp hmn
  refine ⟨hmn,?_⟩
  by_cases hi:∀b:surface D i,Function.Injective (FundamentalGroup.map (laterInclusion C D hCD i) b)
  · exact Or.inl (OriginalCapturedCrossStage.captured_good_geometry O hO p hp m n hmn i (hcap n hn i) hi)
  · right
    apply original_frozen_finite_disk_obstruction O hO p hp C D hCD i
    intro ht
    exact hi ((original_frozen_transition_criterion O hO p hp C D hCD i).mp ht)

theorem original_disk_failure_iff (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O):
    (¬∀x:closedEndBranch D i,Function.Injective (FundamentalGroup.map (transition C D hCD i) x)) ↔
      FiniteLateObstruction C D hCD i:=
  ⟨original_frozen_finite_disk_obstruction O hO p hp C D hCD i,
    OriginalCrossStageDisk.obstruction_forces_original_transition_failure C D hp hCD i⟩

theorem alternatives_disjoint (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O)
    (h:GenuineCoreAndSurface C D hCD i):¬FiniteLateObstruction C D hCD i:=by
  intro hd
  exact (OriginalCrossStageDisk.obstruction_forces_original_transition_failure C D hp hCD i hd) h.2.2

/-- Original n4 application; the capture threshold and every geometric
witness are produced. There is no caller-supplied late-inner injection. -/
theorem actual_n4_uniform_core_or_disk
    (q:ℕ)(A:Finset GlobalPairEmbedding.GCell)(hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (GlobalSafeRemainder.carrier A))(p:SphereThree)
    (hp:p∉planeToSphere '' pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x)(m:ℕ):
    let O:=planeToSphere '' pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
    let hO:=actual_component_controlled q A hA x hx
    ∃N:ℕ,m < N ∧ ∀n:ℕ,N ≤ n → ∀i:Index O,∃hmn:m < n,
      GenuineCoreAndSurface (sequence O hO p hp m) (sequence O hO p hp n)
        (strict_nested O hO p hp hmn) i ∨
      FiniteLateObstruction (sequence O hO p hp m) (sequence O hO p hp n)
        (strict_nested O hO p hp hmn) i:=
  original_frozen_uniform_core_or_disk _ (actual_component_controlled q A hA x hx) p hp m

end RauzyN4.OriginalCrossStageCertified
