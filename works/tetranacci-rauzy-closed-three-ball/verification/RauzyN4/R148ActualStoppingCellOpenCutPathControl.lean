import RauzyN4.R148ActualStoppingCellControlledFilling
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
Actual open-cut path control for a complete original stopping cell.

The compact small-loop radius comes from EX's exact circle extensions. The
resulting disk is lifted into the literal open cut before converting it to a
based nullhomotopy. Small connectors use the actual EX contraction and the
positive buffer supplied by interior P0. Neither statement assumes caller
ULC, ANR, simple connectivity, a filling certificate, or a zero group map.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualStoppingCellOpenCutPathControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

private theorem based_null_of_disk
    {X : Type*} [TopologicalSpace X] {x : X}
    (p : Path x x) (F : C(PathDisk.Disk, X))
    (hF : F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) =
      PathDisk.boundaryLoop p) :
    p.Homotopic (Path.refl x) := by
  have hB : (PathDisk.boundaryLoop p).Nullhomotopic :=
    DifferentialGeometry.Topology.nullhomotopic_of_exists_continuous_closedBall
      (E := ℂ) (c := 0) (r := 1) (by norm_num) ⟨F, hF⟩
  have hC := hB.comp_left
    (PathDisk.circleParameter.symm : C(DifferentialGeometry.Topology.loopCircle,
      PathDisk.Sphere))
  have he : (PathDisk.boundaryLoop p).comp
      (PathDisk.circleParameter.symm :
        C(DifferentialGeometry.Topology.loopCircle, PathDisk.Sphere)) =
      DifferentialGeometry.Topology.pathToCircle p := by
    ext z
    change DifferentialGeometry.Topology.pathToCircle p
      (PathDisk.circleParameter (PathDisk.circleParameter.symm z)) =
        DifferentialGeometry.Topology.pathToCircle p z
    rw [PathDisk.circleParameter.apply_symm_apply]
  rw [he] at hC
  exact (DifferentialGeometry.Topology.pathToCircle_nullhomotopic_iff p).mp hC

/-- A single positive radius, chosen before all basepoints and loops in the
given actual compact set, kills every sufficiently small based loop in the
literal open cut. This is not a nullhomotopy in the cell interior. -/
theorem originalStopping_planeCell_open_cut_compact_small_loops_null
    (blocks : OriginalStopping.Blocks) (P0 : Set stablePlane)
    (K : Set stablePlane) (hK : IsCompact K)
    (hKY : K ⊆ OriginalStopping.planeCell blocks ∩ interior P0) :
    ∃ σ > 0, ∀ (a : stablePlane) (ha : a ∈ K),
      ∀ p : Path (⟨a, hKY ha⟩ :
        ↥(OriginalStopping.planeCell blocks ∩ interior P0)) ⟨a, hKY ha⟩,
      (∀ t, dist (p t : stablePlane) a < σ) →
        p.Homotopic (Path.refl (⟨a, hKY ha⟩ :
          ↥(OriginalStopping.planeCell blocks ∩ interior P0))) := by
  classical
  let Y : Set stablePlane := OriginalStopping.planeCell blocks ∩ interior P0
  have hlocal (k : ↥K) :
      ∃ d > 0, d ≤ (1 : ℝ) ∧ ∀ f : C(PathDisk.Sphere, stablePlane),
        range f ⊆ Y ∩ Metric.ball k.val d →
        ∃ F : C(PathDisk.Disk, stablePlane),
          F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
          range F ⊆ Y ∩ Metric.ball k.val 1 :=
    R148ActualStoppingCellControlledFilling.originalStopping_planeCell_open_controlled_circle_filling
      blocks P0 k.val (hKY k.property) 1 (by norm_num)
  choose d hd hle hfill using hlocal
  have hcover : K ⊆ ⋃ k : ↥K, Metric.ball k.val (d k) := by
    intro a ha
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (hd ⟨a, ha⟩)⟩
  obtain ⟨σ, hσ, hballs⟩ := lebesgue_number_lemma_of_metric
    (c := fun k : ↥K => Metric.ball k.val (d k))
    hK (fun _ => Metric.isOpen_ball) hcover
  refine ⟨σ, hσ, ?_⟩
  intro a ha p hp
  obtain ⟨k, hk⟩ := hballs a ha
  let f : C(PathDisk.Sphere, stablePlane) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, stablePlane)).comp
      (PathDisk.boundaryLoop p)
  have hsmall : range f ⊆ Y ∩ Metric.ball k.val (d k) := by
    rintro z ⟨w, rfl⟩
    obtain ⟨t, rfl⟩ := ControlledCircle.boundaryPoint_surjective w
    change (PathDisk.boundaryLoop p (PathDisk.boundaryPoint t) : stablePlane) ∈
      Y ∩ Metric.ball k.val (d k)
    rw [PathDisk.boundaryLoop_parameter]
    exact ⟨(p t).property, hk (Metric.mem_ball.mpr (hp t))⟩
  obtain ⟨F, htrace, hF⟩ := hfill k f hsmall
  let G : C(PathDisk.Disk, Y) := {
    toFun z := ⟨F z, (hF ⟨z, rfl⟩).1⟩
    continuous_toFun := F.continuous.subtype_mk _ }
  have hG : G.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) =
      PathDisk.boundaryLoop p := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change F (ContinuousMap.inclusion Metric.sphere_subset_closedBall z) =
      (PathDisk.boundaryLoop p z : stablePlane)
    exact congrArg (fun h : C(PathDisk.Sphere, stablePlane) => h z) htrace
  exact based_null_of_disk p G hG

/-- Actual small paths from any open-cut point to all sufficiently close
open-cut points. The complete path lies in Ci intersection interior P0. -/
theorem originalStopping_planeCell_open_cut_controlled_connectors
    (blocks : OriginalStopping.Blocks) (P0 : Set stablePlane)
    (p : stablePlane) (hp : p ∈ OriginalStopping.planeCell blocks ∩ interior P0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d > 0, ∀ q : ↥(OriginalStopping.planeCell blocks ∩ interior P0),
      dist (q : stablePlane) p < d →
        ∃ c : Path (⟨p, hp⟩ : ↥(OriginalStopping.planeCell blocks ∩ interior P0)) q,
          ∀ t, dist (c t : stablePlane) p < ε := by
  obtain ⟨r, hr, hrP0⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp.2)
  let ε' : ℝ := min ε r
  have hε' : 0 < ε' := lt_min hε hr
  obtain ⟨d, hd, hde, H, h0, h1, hH, hfix⟩ :=
    R148ActualStoppingCellControlledFilling.originalStopping_planeCell_controlled_contraction
      blocks p hp.1 ε' hε'
  refine ⟨d, hd, ?_⟩
  intro q hq
  let q' : ↥(OriginalStopping.planeCell blocks ∩ Metric.ball p d) :=
    ⟨q.val, ⟨q.property.1, Metric.mem_ball.mpr hq⟩⟩
  have hY (t : unitInterval) :
      H (t, q') ∈ OriginalStopping.planeCell blocks ∩ interior P0 := by
    have ht := hH (t, q')
    refine ⟨ht.1, hrP0 ?_⟩
    exact Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp ht.2) (min_le_right ε r))
  let c : Path q (⟨p, hp⟩ : ↥(OriginalStopping.planeCell blocks ∩ interior P0)) := {
    toFun t := ⟨H (t, q'), hY t⟩
    continuous_toFun :=
      (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
    source' := Subtype.ext (h0 q')
    target' := Subtype.ext (h1 q') }
  refine ⟨c.symm, ?_⟩
  intro t
  change dist (H (unitInterval.symm t, q')) p < ε
  exact lt_of_lt_of_le (Metric.mem_ball.mp (hH (unitInterval.symm t, q')).2)
    (min_le_left ε r)

end RauzyN4.R148ActualStoppingCellOpenCutPathControl
