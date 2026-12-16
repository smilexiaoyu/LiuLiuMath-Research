import RauzyN4.PathDiskExtension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-!
Purely metric and connectedness consequences of the exact small-circle
filling hypothesis used by the original Bing goal.  The target is an
arbitrary metric space and U is an arbitrary subset; no sphere embedding,
actual n4 side, boundary completion, collar, tameness or straightening
assumption is used.

The component statements choose their radius before every component.
The ball statements choose their radius before every ambient center,
including centers that do not belong to U.  All disk extensions preserve
the complete original boundary map.
-/
noncomputable section
open Set Topology Metric
open scoped ContinuousMap

namespace RauzyN4.BingCircleControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {Y : Type*} [MetricSpace Y]

/-- Exactly the diameter-controlled, one-dimensional ULC clause. -/
def SmallCircleFilling (U : Set Y) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon →
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ gamma : C(PathDisk.Sphere, Y),
        range gamma ⊆ U → Metric.diam (range gamma) < delta →
          ∃ F : C(PathDisk.Disk, Y),
            F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma ∧
            range F ⊆ U ∧ Metric.diam (range F) < epsilon

/-- The ball-centered formulation has one radius for all ambient centers. -/
def UniformBallFilling (U : Set Y) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon →
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ p : Y, ∀ gamma : C(PathDisk.Sphere, Y),
        range gamma ⊆ U ∩ Metric.ball p delta →
          ∃ F : C(PathDisk.Disk, Y),
            F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma ∧
            range F ⊆ U ∩ Metric.ball p epsilon

/-- Connectedness of the fixed circle model is independent of the target. -/
theorem circle_range_preconnected (gamma : C(PathDisk.Sphere, Y)) :
    IsPreconnected (range gamma) := by
  letI : ConnectedSpace PathDisk.Sphere :=
    PathDisk.sphereCircle.connectedSpace_iff.mpr inferInstance
  exact isPreconnected_range gamma.continuous

/-- Connectedness of a disk image uses the actual closed complex disk. -/
theorem disk_range_preconnected (F : C(PathDisk.Disk, Y)) :
    IsPreconnected (range F) := by
  letI : PreconnectedSpace PathDisk.Disk :=
    isPreconnected_iff_preconnectedSpace.mp
      (convex_closedBall (0 : ℂ) (1 : ℝ)).isPreconnected
  exact isPreconnected_range F.continuous

/-- The complete input circle lies in its anchor's component. -/
theorem circle_subset_anchor_component {U : Set Y}
    (gamma : C(PathDisk.Sphere, Y)) (hgamma : range gamma ⊆ U) :
    range gamma ⊆ connectedComponentIn U (gamma (PathDisk.boundaryPoint 0)) :=
  (circle_range_preconnected gamma).subset_connectedComponentIn
    (mem_range_self (PathDisk.boundaryPoint 0)) hgamma

/-- Exact boundary equality supplies an actual anchor in the disk image. -/
theorem boundary_value_mem_disk_range
    (gamma : C(PathDisk.Sphere, Y)) (F : C(PathDisk.Disk, Y))
    (htrace : F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma)
    (z : PathDisk.Sphere) : gamma z ∈ range F := by
  refine ⟨(ContinuousMap.inclusion Metric.sphere_subset_closedBall) z, ?_⟩
  exact congrArg (fun k : C(PathDisk.Sphere, Y) => k z) htrace

/-- Every disk extending a circle in one component stays in that component,
provided that its whole image stays in the original set U. -/
theorem disk_subset_component_of_boundary {U : Set Y} {x : Y}
    (gamma : C(PathDisk.Sphere, Y)) (F : C(PathDisk.Disk, Y))
    (htrace : F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma)
    (hFU : range F ⊆ U)
    (hgamma : range gamma ⊆ connectedComponentIn U x) :
    range F ⊆ connectedComponentIn U x := by
  let z := PathDisk.boundaryPoint 0
  have hanchor : gamma z ∈ range F := boundary_value_mem_disk_range gamma F htrace z
  have hsub : range F ⊆ connectedComponentIn U (gamma z) :=
    (disk_range_preconnected F).subset_connectedComponentIn hanchor hFU
  exact hsub.trans (connectedComponentIn_eq (hgamma (mem_range_self z))).symm.subset

/-- A single radius works simultaneously in every component of U. -/
theorem uniform_component_small_circle_filling {U : Set Y}
    (hU : SmallCircleFilling U) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
        ∀ x : Y, ∀ gamma : C(PathDisk.Sphere, Y),
          range gamma ⊆ connectedComponentIn U x →
          Metric.diam (range gamma) < delta →
            ∃ F : C(PathDisk.Disk, Y),
              F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma ∧
              range F ⊆ connectedComponentIn U x ∧
              Metric.diam (range F) < epsilon := by
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hde, hfill⟩ := hU epsilon hepsilon
  refine ⟨delta, hdelta, hde, ?_⟩
  intro x gamma hgamma hdiam
  obtain ⟨F, htrace, hFU, hFdiam⟩ :=
    hfill gamma (hgamma.trans (connectedComponentIn_subset U x)) hdiam
  exact ⟨F, htrace, disk_subset_component_of_boundary gamma F htrace hFU hgamma, hFdiam⟩

/-- Each literal component inherits the exact same ULC clause. -/
theorem component_small_circle_filling {U : Set Y}
    (hU : SmallCircleFilling U) (x : Y) :
    SmallCircleFilling (connectedComponentIn U x) := by
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hde, hfill⟩ :=
    uniform_component_small_circle_filling hU epsilon hepsilon
  exact ⟨delta, hdelta, hde, hfill x⟩

/-- Diameter control gives ball control uniformly before both the ambient
center and the component.  No assumption that the center lies in U is needed. -/
theorem uniform_component_ball_filling {U : Set Y}
    (hU : SmallCircleFilling U) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
        ∀ p x : Y, ∀ gamma : C(PathDisk.Sphere, Y),
          range gamma ⊆ connectedComponentIn U x ∩ Metric.ball p delta →
            ∃ F : C(PathDisk.Disk, Y),
              F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma ∧
              range F ⊆ connectedComponentIn U x ∩ Metric.ball p epsilon := by
  intro epsilon hepsilon
  obtain ⟨d, hd, hde, hfill⟩ :=
    uniform_component_small_circle_filling hU (epsilon / 2) (by positivity)
  refine ⟨d / 4, by positivity, by linarith, ?_⟩
  intro p x gamma hgamma
  have hcircle : Metric.diam (range gamma) < d := by
    have hbound : range gamma ⊆ Metric.closedBall p (d / 4) :=
      fun z hz => Metric.ball_subset_closedBall (hgamma hz).2
    have hdiam := Metric.diam_le_of_subset_closedBall (by positivity : 0 ≤ d / 4) hbound
    linarith
  obtain ⟨F, htrace, hFcomponent, hFdiam⟩ :=
    hfill x gamma (fun z hz => (hgamma hz).1) hcircle
  refine ⟨F, htrace, ?_⟩
  intro y hy
  refine ⟨hFcomponent hy, Metric.mem_ball.mpr ?_⟩
  let z := PathDisk.boundaryPoint 0
  have hzF : gamma z ∈ range F := boundary_value_mem_disk_range gamma F htrace z
  have hyz : dist y (gamma z) ≤ Metric.diam (range F) :=
    Metric.dist_le_diam_of_mem (isCompact_range F.continuous).isBounded hy hzF
  have hzp : dist (gamma z) p < d / 4 :=
    Metric.mem_ball.mp (hgamma (mem_range_self z)).2
  have htri := dist_triangle y (gamma z) p
  linarith

/-- The component is selected internally from the original circle. -/
theorem uniform_ball_filling {U : Set Y}
    (hU : SmallCircleFilling U) : UniformBallFilling U := by
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hde, hfill⟩ :=
    uniform_component_ball_filling hU epsilon hepsilon
  refine ⟨delta, hdelta, hde, ?_⟩
  intro p gamma hgamma
  have hcomponent := circle_subset_anchor_component gamma (fun z hz => (hgamma hz).1)
  obtain ⟨F, htrace, hF⟩ :=
    hfill p (gamma (PathDisk.boundaryPoint 0)) gamma
      (fun z hz => ⟨hcomponent hz, (hgamma hz).2⟩)
  exact ⟨F, htrace, fun z hz =>
    ⟨connectedComponentIn_subset _ _ (hF hz).1, (hF hz).2⟩⟩

/-- Conversely, uniform ball control yields strict diameter control. -/
theorem small_circle_filling_of_uniform_ball_filling {U : Set Y}
    (hU : UniformBallFilling U) : SmallCircleFilling U := by
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hde, hfill⟩ := hU (epsilon / 4) (by positivity)
  refine ⟨delta, hdelta, by linarith, ?_⟩
  intro gamma hgamma hdiam
  let a := gamma (PathDisk.boundaryPoint 0)
  have hball : range gamma ⊆ U ∩ Metric.ball a delta := by
    intro y hy
    refine ⟨hgamma hy, Metric.mem_ball.mpr ?_⟩
    exact (Metric.dist_le_diam_of_mem (isCompact_range gamma.continuous).isBounded
      hy (mem_range_self (PathDisk.boundaryPoint 0))).trans_lt hdiam
  obtain ⟨F, htrace, hF⟩ := hfill a gamma hball
  refine ⟨F, htrace, (fun y hy => (hF hy).1), ?_⟩
  have hbound : range F ⊆ Metric.closedBall a (epsilon / 4) :=
    fun y hy => Metric.ball_subset_closedBall (hF hy).2
  have hFdiam := Metric.diam_le_of_subset_closedBall
    (by positivity : 0 ≤ epsilon / 4) hbound
  linarith

theorem small_circle_filling_iff_uniform_ball_filling (U : Set Y) :
    SmallCircleFilling U ↔ UniformBallFilling U :=
  ⟨uniform_ball_filling, small_circle_filling_of_uniform_ball_filling⟩

end RauzyN4.BingCircleControl
