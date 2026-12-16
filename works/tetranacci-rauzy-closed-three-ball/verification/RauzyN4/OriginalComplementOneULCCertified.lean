import RauzyN4.OriginalTwoSidedM1Certified
import Mathlib.Analysis.Convex.Contractible

/-!
Uniform small-circle filling in the entire actual original complement.

The boundary radius is globalized to arbitrary centers of either side,
including the unbounded exterior. Compactness of circle images is used
when passing from diameter to distance. Every output disk has the exact
prescribed boundary map.

This is the one-dimensional small-circle clause; it does not assert that
nearby points on opposite sides can be joined in the disconnected complement.
The proof ports the corresponding metric steps of GlobalComplementULC.lean
with expanded conclusions and the now-proved boundary filling theorem.
-/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.OriginalComplementOneULCCertified

open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Every literal original side is contained in the full original complement. -/
theorem side_subset_complement (inside : Bool) :
    openSide inside ⊆ euclideanBoundaryᶜ := by
  cases inside with
  | false => exact actualComplementPair.right_subset_compl
  | true => exact actualComplementPair.left_subset_compl

/-- A connected image in the original complement stays in its anchor's side. -/
theorem preconnected_subset_same_side {A : Set Space3}
    (hA : IsPreconnected A) (hAc : A ⊆ euclideanBoundaryᶜ)
    (inside : Bool) {x : Space3} (hx : x ∈ A) (hxs : x ∈ openSide inside) :
    A ⊆ openSide inside := by
  rcases actualComplementPair.subset_left_or_subset_right hA hAc with hi | ho
  · cases inside with
    | false => exact (Set.disjoint_left.mp euclideanInside_disjoint_outside (hi hx) hxs).elim
    | true => exact hi
  · cases inside with
    | false => exact ho
    | true => exact (Set.disjoint_left.mp euclideanInside_disjoint_outside hxs (ho hx)).elim

/-- A ball disjoint from the actual boundary stays in its center's original side. -/
theorem ball_subset_same_side (inside : Bool) (x : Space3) {r : ℝ}
    (hr : 0 < r) (hx : x ∈ openSide inside)
    (havoid : Metric.ball x r ⊆ euclideanBoundaryᶜ) :
    Metric.ball x r ⊆ openSide inside :=
  preconnected_subset_same_side (convex_ball x r).isPreconnected havoid
    inside (Metric.mem_ball_self hr) hx

/-- Exact disk filling in an ambient convex ball, with the given circle parameter. -/
theorem exact_ball_filling (x : Space3) {r : ℝ} (hr : 0 < r)
    (f : C(PathDisk.Sphere, Space3)) (hf : range f ⊆ Metric.ball x r) :
    ∃ F : C(PathDisk.Disk, Space3),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ Metric.ball x r := by
  let B : Set Space3 := Metric.ball x r
  let : ContractibleSpace B :=
    (convex_ball x r).contractibleSpace ⟨x,Metric.mem_ball_self hr⟩
  let fB : C(PathDisk.Sphere, B) :=
    ⟨fun z => ⟨f z,hf (mem_range_self z)⟩,f.continuous.subtype_mk _⟩
  have hn : fB.Nullhomotopic := by
    simpa using (id_nullhomotopic B).comp_left fB
  obtain ⟨FB,hFB⟩ := exists_continuous_closedBall_of_nullhomotopic hn
  let F := (⟨Subtype.val,continuous_subtype_val⟩ : C(B,Space3)).comp FB
  refine ⟨F,?_,?_⟩
  · apply ContinuousMap.ext
    intro z
    exact congrArg (fun k : C(PathDisk.Sphere,B) => (k z).val) hFB
  · rintro z ⟨w,rfl⟩
    exact (FB w).property

/-- One radius works before every center in either original open side.
The boundary-free case also covers centers far out in the unbounded side. -/
theorem uniform_side_ball_filling :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
        ∀ (inside : Bool) (x : Space3), x ∈ openSide inside →
          ∀ f : C(PathDisk.Sphere, Space3),
            range f ⊆ openSide inside ∩ Metric.ball x delta →
            ∃ F : C(PathDisk.Disk, Space3),
              F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
              range F ⊆ openSide inside ∩ Metric.ball x epsilon := by
  intro epsilon hepsilon
  obtain ⟨d,hd,hde,hfill⟩ :=
    OriginalTwoSidedM1Certified.uniform_original_boundary_filling
      (epsilon / 4) (by positivity)
  refine ⟨d / 4,by positivity,by linarith,?_⟩
  intro inside x hx f hf
  by_cases hnear : ∃ p : Space3, p ∈ euclideanBoundary ∧ dist x p < d / 2
  · obtain ⟨p,hp,hxp⟩ := hnear
    have hfp : range f ⊆ openSide inside ∩ Metric.ball p d := by
      intro z hz
      have hh := hf hz
      refine ⟨hh.1,Metric.mem_ball.mpr ?_⟩
      have hzx := Metric.mem_ball.mp hh.2
      have htri := dist_triangle z x p
      linarith
    obtain ⟨F,htrace,hF⟩ := hfill inside p hp f hfp
    refine ⟨F,htrace,?_⟩
    intro z hz
    have hh := hF hz
    refine ⟨hh.1,Metric.mem_ball.mpr ?_⟩
    have hzp := Metric.mem_ball.mp hh.2
    have hpx : dist p x < d / 2 := by rwa [dist_comm]
    have htri := dist_triangle z p x
    linarith
  · have havoid : Metric.ball x (d / 2) ⊆ euclideanBoundaryᶜ := by
      intro z hz hzb
      apply hnear
      exact ⟨z,hzb,by simpa only [dist_comm] using (Metric.mem_ball.mp hz)⟩
    have hball := ball_subset_same_side inside x (half_pos hd) hx havoid
    have hfr : range f ⊆ Metric.ball x (d / 2) := by
      intro z hz
      exact Metric.ball_subset_ball (by linarith : d / 4 ≤ d / 2) (hf hz).2
    obtain ⟨F,htrace,hF⟩ := exact_ball_filling x (half_pos hd) f hfr
    exact ⟨F,htrace,fun z hz =>
      ⟨hball (hF hz),Metric.ball_subset_ball (by linarith : d / 2 ≤ epsilon) (hF hz)⟩⟩

/-- Connectedness of the literal circle model, transported to its image. -/
theorem circle_range_preconnected (f : C(PathDisk.Sphere,Space3)) :
    IsPreconnected (range f) := by
  let : ConnectedSpace PathDisk.Sphere :=
    PathDisk.sphereCircle.connectedSpace_iff.mpr inferInstance
  exact isPreconnected_range f.continuous

/-- Compactness makes the real-valued diameter a valid distance bound. -/
theorem circle_dist_le_diam (f : C(PathDisk.Sphere,Space3))
    (z w : PathDisk.Sphere) : dist (f z) (f w) ≤ Metric.diam (range f) :=
  Metric.dist_le_diam_of_mem (isCompact_range f.continuous).isBounded
    (mem_range_self z) (mem_range_self w)

/-- Unconditional small-circle filling on the entire original complement.
The single radius is chosen before the circle map, and the entire disk stays
in the complement with strictly bounded image diameter. -/
theorem original_complement_one_ulc :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
        ∀ f : C(PathDisk.Sphere, Space3),
          range f ⊆ euclideanBoundaryᶜ →
          Metric.diam (range f) < delta →
            ∃ F : C(PathDisk.Disk, Space3),
              F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
              range F ⊆ euclideanBoundaryᶜ ∧
              Metric.diam (range F) < epsilon := by
  intro epsilon hepsilon
  obtain ⟨d,hd,hde,hfill⟩ := uniform_side_ball_filling (epsilon / 4) (by positivity)
  refine ⟨d,hd,by linarith,?_⟩
  intro f hfc hdf
  have hs : ∃ inside : Bool, range f ⊆ openSide inside := by
    rcases actualComplementPair.subset_left_or_subset_right
      (circle_range_preconnected f) hfc with hi | ho
    · exact ⟨true,hi⟩
    · exact ⟨false,ho⟩
  obtain ⟨inside,hfs⟩ := hs
  let a := f (PathDisk.boundaryPoint 0)
  have hfa : range f ⊆ openSide inside ∩ Metric.ball a d := by
    rintro z ⟨w,rfl⟩
    exact ⟨hfs (mem_range_self w),Metric.mem_ball.mpr
      ((circle_dist_le_diam f w (PathDisk.boundaryPoint 0)).trans_lt hdf)⟩
  obtain ⟨F,htrace,hF⟩ := hfill inside a
    (hfs (mem_range_self (PathDisk.boundaryPoint 0))) f hfa
  refine ⟨F,htrace,(fun z hz => side_subset_complement inside (hF hz).1),?_⟩
  have hb : range F ⊆ Metric.closedBall a (epsilon / 4) :=
    fun z hz => Metric.ball_subset_closedBall (hF hz).2
  have he := Metric.diam_le_of_subset_closedBall
    (by positivity : 0 ≤ epsilon / 4) hb
  linarith

/-- The same theorem for the range of the actual original boundary embedding. -/
theorem boundary_embedding_small_circle_filling :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
        ∀ f : C(PathDisk.Sphere, Space3),
          range f ⊆ (range boundaryEmbedding)ᶜ →
          Metric.diam (range f) < delta →
            ∃ F : C(PathDisk.Disk, Space3),
              F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
              range F ⊆ (range boundaryEmbedding)ᶜ ∧
              Metric.diam (range F) < epsilon := by
  simpa only [boundaryEmbedding_range] using original_complement_one_ulc

end RauzyN4.OriginalComplementOneULCCertified
