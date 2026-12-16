import RauzyN4.R148ActualClosedSideANE
import RauzyN4.PathDiskExtension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-! Actual controlled contractions and singular-disk fillings in both ENTIRE
closed Euclidean sides.  A continuous circle is extended with its literal
whole boundary trace, and every value stays in the same closed side and the
specified ambient open ball.

All contractions and fillings may use the frontier.  They do not prove
frontier-avoiding fillings in an OPEN complementary side, frontier 1-LC,
tameness, global closed-side contractibility or a three-ball theorem. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148ClosedSideControlledFilling

open R148ActualEuclideanBoundarySphere R148ActualClosedSideANE

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-- Continuity at the SAME fixed point controls the neighborhood retraction
on an actual ambient ball.  The resulting radius is independent of any
later circle map, and the entire closed-side trace is fixed there. -/
theorem localRetractionControl (K : Set Space3)
    (hret : ANR.NeighborhoodRetraction (subspaceInclusion K))
    (p : Space3) (hp : p ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ R : C(Metric.ball p δ, K),
      (∀ x : Metric.ball p δ, dist (R x : Space3) p < ε) ∧
      ∀ (x : K) (hx : (x : Space3) ∈ Metric.ball p δ), R ⟨x.val, hx⟩ = x := by
  obtain ⟨N, hN, hKN, r, hr⟩ := hret
  let pK : K := ⟨p, hp⟩
  let pN : N := ⟨p, hKN pK⟩
  have hrp : r pN = pK := hr pK
  have hcont : ContinuousAt r pN := r.continuous.continuousAt
  obtain ⟨β, hβ, hβr⟩ := (Metric.continuousAt_iff.mp hcont) ε hε
  obtain ⟨α, hα, hαN⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds (hKN pK))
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

/-- An actual controlled, center-fixed homotopy of the whole relative
closed-side neighborhood.  Its ambient straight segments are retracted
back to K, and all retracted values lie in K ∩ ball p ε. -/
theorem closedSide_controlled_contraction (K : Set Space3)
    (hret : ANR.NeighborhoodRetraction (subspaceInclusion K))
    (p : Space3) (hp : p ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ ε ∧
      ∃ H : C(unitInterval × ↥(K ∩ Metric.ball p δ), Space3),
        (∀ x : ↥(K ∩ Metric.ball p δ), H (0, x) = (x : Space3)) ∧
        (∀ x : ↥(K ∩ Metric.ball p δ), H (1, x) = p) ∧
        (∀ z : unitInterval × ↥(K ∩ Metric.ball p δ), H z ∈ K ∩ Metric.ball p ε) ∧
        ∀ t : unitInterval, H (t, ⟨p, ⟨hp, Metric.mem_ball_self hδ⟩⟩) = p := by
  obtain ⟨δ, hδ, hδε, R, hR, hfixed⟩ := localRetractionControl K hret p hp ε hε
  have hpδ : p ∈ Metric.ball p δ := Metric.mem_ball_self hδ
  let L : C(unitInterval × ↥(K ∩ Metric.ball p δ), Metric.ball p δ) :=
    { toFun := fun z => ⟨(1 - (z.1 : ℝ)) • (z.2 : Space3) + (z.1 : ℝ) • p,
        (convex_ball p δ) z.2.property.2 hpδ
          (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        fun_prop }
  let H : C(unitInterval × ↥(K ∩ Metric.ball p δ), Space3) :=
    (subspaceInclusion K).comp (R.comp L)
  refine ⟨δ, hδ, hδε, H, ?_, ?_, ?_, ?_⟩
  · intro x
    have hL : L (0, x) = (⟨x.val, x.property.2⟩ : Metric.ball p δ) := by
      apply Subtype.ext
      simp [L]
    change (R (L (0, x)) : Space3) = (x : Space3)
    rw [hL]
    exact congrArg (fun y : K => (y : Space3))
      (hfixed ⟨x.val, x.property.1⟩ x.property.2)
  · intro x
    have hL : L (1, x) = (⟨p, hpδ⟩ : Metric.ball p δ) := by
      apply Subtype.ext
      simp [L]
    change (R (L (1, x)) : Space3) = p
    rw [hL]
    exact congrArg (fun y : K => (y : Space3)) (hfixed ⟨p, hp⟩ hpδ)
  · intro z
    exact ⟨(R (L z)).property, hR (L z)⟩
  · intro t
    have hL : L (t, ⟨p, ⟨hp, Metric.mem_ball_self hδ⟩⟩) =
        (⟨p, hpδ⟩ : Metric.ball p δ) := by
      apply Subtype.ext
      change (1 - (t : ℝ)) • p + (t : ℝ) • p = p
      rw [← add_smul, sub_add_cancel, one_smul]
    change (R (L (t, ⟨p, ⟨hp, Metric.mem_ball_self hδ⟩⟩)) : Space3) = p
    rw [hL]
    exact congrArg (fun y : K => (y : Space3)) (hfixed ⟨p, hp⟩ hpδ)

/-- The controlled homotopy yields an actual singular disk in the literal
closed-side/ε-ball intersection.  The vendor sphere-filling theorem proves
the full restriction equality, including every unmarked boundary point. -/
theorem closedSide_controlled_circle_filling (K : Set Space3)
    (hret : ANR.NeighborhoodRetraction (subspaceInclusion K))
    (p : Space3) (hp : p ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ f : C(PathDisk.Sphere, Space3),
      (∀ z : PathDisk.Sphere, f z ∈ K ∩ Metric.ball p δ) →
      ∃ F : C(PathDisk.Disk, Space3),
        F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
        ∀ z : PathDisk.Disk, F z ∈ K ∩ Metric.ball p ε := by
  obtain ⟨δ, hδ, hδε, H, hzero, hone, hvalues, _⟩ :=
    closedSide_controlled_contraction K hret p hp ε hε
  refine ⟨δ, hδ, hδε, ?_⟩
  intro f hf
  have hfε (z : PathDisk.Sphere) : f z ∈ K ∩ Metric.ball p ε := by
    have hh := hvalues (0, ⟨f z, hf z⟩)
    rw [hzero] at hh
    exact hh
  let fε : C(PathDisk.Sphere, ↥(K ∩ Metric.ball p ε)) :=
    ⟨fun z => ⟨f z, hfε z⟩, f.continuous.subtype_mk _⟩
  let pε : ↥(K ∩ Metric.ball p ε) := ⟨p, ⟨hp, Metric.mem_ball_self hε⟩⟩
  let toSmall : C(unitInterval × PathDisk.Sphere,
      unitInterval × ↥(K ∩ Metric.ball p δ)) :=
    ⟨fun z => (z.1, ⟨f z.2, hf z.2⟩),
      continuous_fst.prodMk ((f.continuous.comp continuous_snd).subtype_mk _)⟩
  let G : C(unitInterval × PathDisk.Sphere, ↥(K ∩ Metric.ball p ε)) :=
    ⟨fun z => ⟨H (toSmall z), hvalues (toSmall z)⟩,
      (H.continuous.comp toSmall.continuous).subtype_mk _⟩
  let J : fε.Homotopy (ContinuousMap.const PathDisk.Sphere pε) :=
    { toContinuousMap := G
      map_zero_left := fun z => Subtype.ext (hzero ⟨f z, hf z⟩)
      map_one_left := fun z => Subtype.ext (hone ⟨f z, hf z⟩) }
  have hnull : fε.Nullhomotopic := ⟨pε, ⟨J⟩⟩
  obtain ⟨U, hU⟩ := exists_continuous_closedBall_of_nullhomotopic (E := ℂ) hnull
  let F : C(PathDisk.Disk, Space3) := (subspaceInclusion (K ∩ Metric.ball p ε)).comp U
  refine ⟨F, ?_, fun z => (U z).property⟩
  apply ContinuousMap.ext
  intro z
  change (U (ContinuousMap.inclusion Metric.sphere_subset_closedBall z) : Space3) = f z
  exact congrArg (fun q : C(PathDisk.Sphere, ↥(K ∩ Metric.ball p ε)) => (q z : Space3)) hU

/-- Range form, on the actual ambient map and the entire disk carrier. -/
theorem closedSide_controlled_circle_filling_range (K : Set Space3)
    (hret : ANR.NeighborhoodRetraction (subspaceInclusion K))
    (p : Space3) (hp : p ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ f : C(PathDisk.Sphere, Space3),
      range f ⊆ K ∩ Metric.ball p δ →
      ∃ F : C(PathDisk.Disk, Space3),
        F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
        range F ⊆ K ∩ Metric.ball p ε := by
  obtain ⟨δ, hδ, hδε, hfill⟩ := closedSide_controlled_circle_filling K hret p hp ε hε
  refine ⟨δ, hδ, hδε, ?_⟩
  intro f hf
  obtain ⟨F, htrace, hF⟩ := hfill f (fun z => hf ⟨z, rfl⟩)
  refine ⟨F, htrace, ?_⟩
  rintro y ⟨z, rfl⟩
  exact hF z

/-- Literal whole compact-side disk filling, with no supplied retraction,
chart, contraction or simple-connectivity premise. -/
theorem euclideanTile_controlled_circle_filling
    (p : Space3) (hp : p ∈ euclideanTile) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ f : C(PathDisk.Sphere, Space3),
      range f ⊆ euclideanTile ∩ Metric.ball p δ →
      ∃ F : C(PathDisk.Disk, Space3),
        F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
        range F ⊆ euclideanTile ∩ Metric.ball p ε :=
  closedSide_controlled_circle_filling_range euclideanTile
    euclideanTile_neighborhoodRetraction p hp ε hε

/-- Literal whole closed exterior-side disk filling.  Frontier values are
allowed; the theorem is not a filling statement in the open exterior. -/
theorem closureOutside_controlled_circle_filling
    (p : Space3) (hp : p ∈ closure euclideanOutside) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ f : C(PathDisk.Sphere, Space3),
      range f ⊆ closure euclideanOutside ∩ Metric.ball p δ →
      ∃ F : C(PathDisk.Disk, Space3),
        F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
        range F ⊆ closure euclideanOutside ∩ Metric.ball p ε :=
  closedSide_controlled_circle_filling_range (closure euclideanOutside)
    closureOutside_neighborhoodRetraction p hp ε hε

theorem euclideanTile_controlled_contraction
    (p : Space3) (hp : p ∈ euclideanTile) (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ ε ∧
      ∃ H : C(unitInterval × ↥(euclideanTile ∩ Metric.ball p δ), Space3),
        (∀ x : ↥(euclideanTile ∩ Metric.ball p δ), H (0, x) = (x : Space3)) ∧
        (∀ x : ↥(euclideanTile ∩ Metric.ball p δ), H (1, x) = p) ∧
        (∀ z : unitInterval × ↥(euclideanTile ∩ Metric.ball p δ),
          H z ∈ euclideanTile ∩ Metric.ball p ε) ∧
        ∀ t : unitInterval, H (t, ⟨p, ⟨hp, Metric.mem_ball_self hδ⟩⟩) = p :=
  closedSide_controlled_contraction euclideanTile euclideanTile_neighborhoodRetraction p hp ε hε

theorem closureOutside_controlled_contraction
    (p : Space3) (hp : p ∈ closure euclideanOutside) (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ ε ∧
      ∃ H : C(unitInterval × ↥(closure euclideanOutside ∩ Metric.ball p δ), Space3),
        (∀ x : ↥(closure euclideanOutside ∩ Metric.ball p δ), H (0, x) = (x : Space3)) ∧
        (∀ x : ↥(closure euclideanOutside ∩ Metric.ball p δ), H (1, x) = p) ∧
        (∀ z : unitInterval × ↥(closure euclideanOutside ∩ Metric.ball p δ),
          H z ∈ closure euclideanOutside ∩ Metric.ball p ε) ∧
        ∀ t : unitInterval, H (t, ⟨p, ⟨hp, Metric.mem_ball_self hδ⟩⟩) = p :=
  closedSide_controlled_contraction (closure euclideanOutside)
    closureOutside_neighborhoodRetraction p hp ε hε

end RauzyN4.R148ClosedSideControlledFilling
