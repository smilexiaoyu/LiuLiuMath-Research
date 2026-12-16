import RauzyN4.R148ActualStoppingCellANE
import RauzyN4.OriginalStoppingCellStars
import RauzyN4.MetricANRCriterion
import RauzyN4.PathDiskExtension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-! Staging-only candidate for the actual stopping-cell controlled filling input.

This source is intentionally left uncompiled.  It uses the already proved
whole original stopping-cell metric ANR and the closed-cell criterion, then
repeats the closed-side control argument privately on the existing
`stablePlane` carrier.  The public statements quantify only over actual
stopping cells (and an actual open cut `interior P0`); no retraction,
homotopy, ANR, NDR, chart, or local-geometric premise is supplied by a
caller.  The boundary equality is the literal `PathDisk.Sphere` restriction
to `PathDisk.Disk`.

Nothing here asserts an open-side ULC/ANR statement, a global union result,
an exterior or three-ball result, or any statement about a finite cell union.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148ActualStoppingCellControlledFilling

open RauzyN4.R148ActualClosedSideANE
open RauzyN4.R148ETActualCellANR
open RauzyN4.OriginalStopping

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-! `stablePlane` already carries the metric/topology used by the actual
sources.  These local linear instances only expose its inherited submodule
structure so that the ambient straight-line contraction is available. -/
private def stablePlaneSubmodule : Submodule ℝ R4 where
  carrier := stablePlane
  zero_mem' := by simp [stablePlane, total]
  add_mem' := by
    intro x y hx hy
    change total x = 0 at hx
    change total y = 0 at hy
    change total (x + y) = 0
    rw [total_add, hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    change total x = 0 at hx
    change total (a • x) = 0
    rw [total_smul, hx, mul_zero]

private def originalStablePlaneMetric : MetricSpace stablePlane := inferInstance
private def originalStablePlaneTopology : TopologicalSpace stablePlane := inferInstance

local instance stablePlaneNormedAddCommGroup : NormedAddCommGroup stablePlane :=
  inferInstanceAs (NormedAddCommGroup stablePlaneSubmodule)

local instance stablePlaneNormedSpace : NormedSpace ℝ stablePlane :=
  inferInstanceAs (NormedSpace ℝ stablePlaneSubmodule)

private theorem stablePlane_metric_unchanged :
    stablePlaneNormedAddCommGroup.toMetricSpace = originalStablePlaneMetric := rfl

private theorem stablePlane_topology_unchanged :
    (inferInstance : TopologicalSpace stablePlane) = originalStablePlaneTopology := rfl

private def stoppingCellInclusion (blocks : OriginalStopping.Blocks) :
    C(↥(OriginalStopping.planeCell blocks), stablePlane) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-! The sole retraction used below is obtained from the existing actual cell
metric ANR and the proved closedness of the complete original cell. -/
private theorem originalStopping_planeCell_neighborhoodRetraction
    (blocks : OriginalStopping.Blocks) :
    ANR.NeighborhoodRetraction (stoppingCellInclusion blocks) := by
  exact (originalStopping_planeCell_metricANR blocks) stablePlane inferInstance
    (stoppingCellInclusion blocks)
    (IsClosedEmbedding.subtypeVal (OriginalStopping.planeCell_isClosed blocks))

/-! Private stable-plane copy of the neighborhood-retraction radius control.
The radius is chosen before any later circle map is supplied. -/
private theorem stablePlane_localRetractionControl (K : Set stablePlane)
    (hret : ANR.NeighborhoodRetraction (subspaceInclusion K))
    (p : stablePlane) (hp : p ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ R : C(Metric.ball p δ, K),
      (∀ x : Metric.ball p δ, dist (R x : stablePlane) p < ε) ∧
      ∀ (x : K) (hx : (x : stablePlane) ∈ Metric.ball p δ),
        R ⟨x.val, hx⟩ = x := by
  obtain ⟨N, hN, hKN, r, hr⟩ := hret
  let pK : K := ⟨p, hp⟩
  let pN : N := ⟨p, hKN pK⟩
  have hrp : r pN = pK := hr pK
  have hcont : ContinuousAt r pN := r.continuous.continuousAt
  obtain ⟨β, hβ, hβr⟩ := (Metric.continuousAt_iff.mp hcont) ε hε
  obtain ⟨α, hα, hαN⟩ :=
    Metric.mem_nhds_iff.mp (hN.mem_nhds (hKN pK))
  let δ : ℝ := min α (min β ε)
  have hδ : 0 < δ := lt_min hα (lt_min hβ hε)
  have hδα : δ ≤ α := min_le_left _ _
  have hδβ : δ ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  let toN : C(Metric.ball p δ, N) :=
    ⟨fun x => ⟨x.val, hαN (Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp x.property) hδα))⟩,
      continuous_subtype_val.subtype_mk _⟩
  let R : C(Metric.ball p δ, K) := r.comp toN
  refine ⟨δ, hδ, hδε, R, ?_, ?_⟩
  · intro x
    have hx : dist (toN x) pN < β :=
      lt_of_lt_of_le (Metric.mem_ball.mp x.property) hδβ
    have hh := hβr (x := toN x) hx
    rw [hrp] at hh
    exact hh
  · intro x hx
    change r (toN ⟨x.val, hx⟩) = x
    exact hr x

/-! Private controlled contraction in the actual stable plane. -/
private theorem stablePlane_closedSide_controlled_contraction (K : Set stablePlane)
    (hret : ANR.NeighborhoodRetraction (subspaceInclusion K))
    (p : stablePlane) (hp : p ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ ε ∧
      ∃ H : C(unitInterval × ↥(K ∩ Metric.ball p δ), stablePlane),
        (∀ x : ↥(K ∩ Metric.ball p δ), H (0, x) = (x : stablePlane)) ∧
        (∀ x : ↥(K ∩ Metric.ball p δ), H (1, x) = p) ∧
        (∀ z : unitInterval × ↥(K ∩ Metric.ball p δ),
          H z ∈ K ∩ Metric.ball p ε) ∧
        ∀ t : unitInterval,
          H (t, ⟨p, ⟨hp, Metric.mem_ball_self hδ⟩⟩) = p := by
  obtain ⟨δ, hδ, hδε, R, hR, hfixed⟩ :=
    stablePlane_localRetractionControl K hret p hp ε hε
  have hpδ : p ∈ Metric.ball p δ := Metric.mem_ball_self hδ
  let L : C(unitInterval × ↥(K ∩ Metric.ball p δ), Metric.ball p δ) :=
    { toFun := fun z =>
        ⟨(1 - (z.1 : ℝ)) • (z.2 : stablePlane) +
            (z.1 : ℝ) • p,
          (convex_ball p δ) z.2.property.2 hpδ
            (sub_nonneg.mpr z.1.property.2) z.1.property.1
            (sub_add_cancel _ _)⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        fun_prop }
  let H : C(unitInterval × ↥(K ∩ Metric.ball p δ), stablePlane) :=
    (subspaceInclusion K).comp (R.comp L)
  refine ⟨δ, hδ, hδε, H, ?_, ?_, ?_, ?_⟩
  · intro x
    have hL : L (0, x) =
        (⟨x.val, x.property.2⟩ : Metric.ball p δ) := by
      apply Subtype.ext
      simp [L]
    change (R (L (0, x)) : stablePlane) = (x : stablePlane)
    rw [hL]
    exact congrArg (fun y : K => (y : stablePlane))
      (hfixed ⟨x.val, x.property.1⟩ x.property.2)
  · intro x
    have hL : L (1, x) =
        (⟨p, hpδ⟩ : Metric.ball p δ) := by
      apply Subtype.ext
      simp [L]
    change (R (L (1, x)) : stablePlane) = p
    rw [hL]
    exact congrArg (fun y : K => (y : stablePlane))
      (hfixed ⟨p, hp⟩ hpδ)
  · intro z
    exact ⟨(R (L z)).property, hR (L z)⟩
  · intro t
    have hL : L (t, ⟨p, ⟨hp, Metric.mem_ball_self hδ⟩⟩) =
        (⟨p, hpδ⟩ : Metric.ball p δ) := by
      apply Subtype.ext
      change (1 - (t : ℝ)) • p + (t : ℝ) • p = p
      rw [← add_smul, sub_add_cancel, one_smul]
    change (R (L (t, ⟨p, ⟨hp, Metric.mem_ball_self hδ⟩⟩)) : stablePlane) = p
    rw [hL]
    exact congrArg (fun y : K => (y : stablePlane))
      (hfixed ⟨p, hp⟩ hpδ)

/-! Private exact-boundary disk filling. -/
private theorem stablePlane_closedSide_controlled_circle_filling
    (K : Set stablePlane)
    (hret : ANR.NeighborhoodRetraction (subspaceInclusion K))
    (p : stablePlane) (hp : p ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ f : C(PathDisk.Sphere, stablePlane),
      (∀ z : PathDisk.Sphere, f z ∈ K ∩ Metric.ball p δ) →
      ∃ F : C(PathDisk.Disk, stablePlane),
        F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
        ∀ z : PathDisk.Disk, F z ∈ K ∩ Metric.ball p ε := by
  obtain ⟨δ, hδ, hδε, H, hzero, hone, hvalues, _⟩ :=
    stablePlane_closedSide_controlled_contraction K hret p hp ε hε
  refine ⟨δ, hδ, hδε, ?_⟩
  intro f hf
  have hfε (z : PathDisk.Sphere) :
      f z ∈ K ∩ Metric.ball p ε := by
    have hh := hvalues (0, ⟨f z, hf z⟩)
    rw [hzero] at hh
    exact hh
  let fε : C(PathDisk.Sphere, ↥(K ∩ Metric.ball p ε)) :=
    ⟨fun z => ⟨f z, hfε z⟩, f.continuous.subtype_mk _⟩
  let pε : ↥(K ∩ Metric.ball p ε) :=
    ⟨p, ⟨hp, Metric.mem_ball_self hε⟩⟩
  let toSmall : C(unitInterval × PathDisk.Sphere,
      unitInterval × ↥(K ∩ Metric.ball p δ)) :=
    ⟨fun z => (z.1, ⟨f z.2, hf z.2⟩),
      continuous_fst.prodMk
        ((f.continuous.comp continuous_snd).subtype_mk _)⟩
  let G : C(unitInterval × PathDisk.Sphere,
      ↥(K ∩ Metric.ball p ε)) :=
    ⟨fun z => ⟨H (toSmall z), hvalues (toSmall z)⟩,
      (H.continuous.comp toSmall.continuous).subtype_mk _⟩
  let J : fε.Homotopy (ContinuousMap.const PathDisk.Sphere pε) :=
    { toContinuousMap := G
      map_zero_left := fun z => Subtype.ext (hzero ⟨f z, hf z⟩)
      map_one_left := fun z => Subtype.ext (hone ⟨f z, hf z⟩) }
  have hnull : fε.Nullhomotopic := ⟨pε, ⟨J⟩⟩
  obtain ⟨U, hU⟩ :=
    exists_continuous_closedBall_of_nullhomotopic (E := ℂ) hnull
  let F : C(PathDisk.Disk, stablePlane) :=
    (subspaceInclusion (K ∩ Metric.ball p ε)).comp U
  refine ⟨F, ?_, fun z => (U z).property⟩
  apply ContinuousMap.ext
  intro z
  change (U (ContinuousMap.inclusion Metric.sphere_subset_closedBall z) :
      stablePlane) = f z
  exact congrArg
    (fun q : C(PathDisk.Sphere, ↥(K ∩ Metric.ball p ε)) => (q z : stablePlane)) hU

/-! Range form used by the concrete actual-cell theorems. -/
private theorem stablePlane_closedSide_controlled_circle_filling_range
    (K : Set stablePlane)
    (hret : ANR.NeighborhoodRetraction (subspaceInclusion K))
    (p : stablePlane) (hp : p ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ f : C(PathDisk.Sphere, stablePlane),
      range f ⊆ K ∩ Metric.ball p δ →
      ∃ F : C(PathDisk.Disk, stablePlane),
        F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
        range F ⊆ K ∩ Metric.ball p ε := by
  obtain ⟨δ, hδ, hδε, hfill⟩ :=
    stablePlane_closedSide_controlled_circle_filling K hret p hp ε hε
  refine ⟨δ, hδ, hδε, ?_⟩
  intro f hf
  obtain ⟨F, htrace, hF⟩ := hfill f (fun z => hf ⟨z, rfl⟩)
  refine ⟨F, htrace, ?_⟩
  rintro y ⟨z, rfl⟩
  exact hF z

/-! Actual complete stopping-cell conclusions.  The retraction is internal
to the theorem and comes only from the existing closed-cell ANR certificate. -/
theorem originalStopping_planeCell_controlled_contraction
    (blocks : OriginalStopping.Blocks) (p : stablePlane)
    (hp : p ∈ OriginalStopping.planeCell blocks) (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ ε ∧
      ∃ H : C(unitInterval ×
          ↥(OriginalStopping.planeCell blocks ∩ Metric.ball p δ), stablePlane),
        (∀ x : ↥(OriginalStopping.planeCell blocks ∩ Metric.ball p δ),
          H (0, x) = (x : stablePlane)) ∧
        (∀ x : ↥(OriginalStopping.planeCell blocks ∩ Metric.ball p δ),
          H (1, x) = p) ∧
        (∀ z : unitInterval ×
            ↥(OriginalStopping.planeCell blocks ∩ Metric.ball p δ),
          H z ∈ OriginalStopping.planeCell blocks ∩ Metric.ball p ε) ∧
        ∀ t : unitInterval,
          H (t, ⟨p, ⟨hp, Metric.mem_ball_self hδ⟩⟩) = p := by
  exact stablePlane_closedSide_controlled_contraction
    (OriginalStopping.planeCell blocks)
    (originalStopping_planeCell_neighborhoodRetraction blocks)
    p hp ε hε

theorem originalStopping_planeCell_controlled_circle_filling
    (blocks : OriginalStopping.Blocks) (p : stablePlane)
    (hp : p ∈ OriginalStopping.planeCell blocks) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ f : C(PathDisk.Sphere, stablePlane),
      range f ⊆ OriginalStopping.planeCell blocks ∩ Metric.ball p δ →
      ∃ F : C(PathDisk.Disk, stablePlane),
        F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
        range F ⊆ OriginalStopping.planeCell blocks ∩ Metric.ball p ε := by
  exact stablePlane_closedSide_controlled_circle_filling_range
    (OriginalStopping.planeCell blocks)
    (originalStopping_planeCell_neighborhoodRetraction blocks)
    p hp ε hε

/-! Open-cut positive-buffer input.  A point in `interior P0` supplies one
actual metric neighborhood; the closed-cell radius is then shrunk by `min`.
The same circle map and the same literal boundary restriction are retained. -/
theorem originalStopping_planeCell_open_controlled_circle_filling
    (blocks : OriginalStopping.Blocks) (P0 : Set stablePlane) (p : stablePlane)
    (hp : p ∈ OriginalStopping.planeCell blocks ∩ interior P0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ f : C(PathDisk.Sphere, stablePlane),
      range f ⊆
          (OriginalStopping.planeCell blocks ∩ interior P0) ∩ Metric.ball p δ →
      ∃ F : C(PathDisk.Disk, stablePlane),
        F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
        range F ⊆
          (OriginalStopping.planeCell blocks ∩ interior P0) ∩ Metric.ball p ε := by
  obtain ⟨r, hr, hrP0⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp.2)
  let ε' : ℝ := min ε r
  have hε' : 0 < ε' := lt_min hε hr
  obtain ⟨δ, hδ, hδε', hfill⟩ :=
    originalStopping_planeCell_controlled_circle_filling blocks p hp.1 ε' hε'
  refine ⟨δ, hδ, hδε'.trans (min_le_left _ _), ?_⟩
  intro f hf
  have hfsmall : range f ⊆
      OriginalStopping.planeCell blocks ∩ Metric.ball p δ := by
    rintro y ⟨z, rfl⟩
    exact ⟨(hf ⟨z, rfl⟩).1.1, (hf ⟨z, rfl⟩).2⟩
  obtain ⟨F, htrace, hF⟩ := hfill f hfsmall
  refine ⟨F, htrace, ?_⟩
  rintro y ⟨z, rfl⟩
  have hy := hF ⟨z, rfl⟩
  refine ⟨⟨hy.1, ?_⟩, ?_⟩
  · apply hrP0
    exact Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp hy.2) (min_le_right _ _))
  · exact Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp hy.2) (min_le_left _ _))

end RauzyN4.R148ActualStoppingCellControlledFilling
