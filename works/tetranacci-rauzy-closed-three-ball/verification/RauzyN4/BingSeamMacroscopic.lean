import RauzyN4.BingOriginalTargetSeam
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingSeamMacroscopic
open BingOriginalSphereRetraction BingOriginalFineSideFaces BingR148PullbackFaces BingOriginalTargetSeam

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev Window := ↥(Icc ((1 : ℝ) / 3) (2 / 3))

theorem seam_in_window {A : AdjacentFaces} (T : Seam A) :
    T.t ∈ Icc ((1 : ℝ) / 3) (2 / 3) := ⟨(T.lower.trans T.l_lt).le, (T.t_lt.trans T.upper).le⟩

private theorem unitVertex_mem (i : Fin 3) :
    (Pi.single i (1 : ℝ) : CrossCoordinates) ∈ stdSimplexBoundary 2 := by
  classical
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨single_mem_stdSimplex ℝ i, j, Pi.single_eq_of_ne hj _⟩

/-- A point on the edge from the zeroth vertex to vertex i+1, mapped through the original
tetrahedron boundary parameter. The subdivision is absent from this definition. -/
def edgePoint (t : Window) (i : Fin 3) : S2 :=
  BingSphereSidePush.standardSphereComplexHomeomorph
    ⟨lift t.val (Pi.single i 1), (simplexBoundary_stdVertices_space 2).symm.subset
      (lift_mem_stdBoundary (by linarith [t.property.1]) (by linarith [t.property.2]) (unitVertex_mem i))⟩

private theorem edgePoint_model (t : Window) (i : Fin 3) :
    (BingSphereSidePush.standardSphereComplexHomeomorph.symm (edgePoint t i)).val =
      lift t.val (Pi.single i 1) :=
  congrArg Subtype.val (BingSphereSidePush.standardSphereComplexHomeomorph.symm_apply_apply _)

theorem edgePoint_mem (A : AdjacentFaces) (t : Window) (i : Fin 3) :
    edgePoint t i ∈ level A t.val := by
  change height A (edgePoint t i) = t.val
  rw [height_eq_original]
  change (BingSphereSidePush.standardSphereComplexHomeomorph.symm (edgePoint t i)).val 0 = t.val
  rw [edgePoint_model, lift_zero]

/-- The physical R148 separation of two different tetrahedron edges has a single positive
lower bound over the whole closed height window. At coordinate 1 the barycentric gap is 1-t. -/
theorem uniform_target_gap :
    ∃ κ > 0, ∀ (_A : AdjacentFaces) (t : Window),
      κ ≤ dist (e (edgePoint t 0)) (e (edgePoint t 1)) := by
  let : CompactSpace ↥(range e) := isCompact_iff_compactSpace.mp (isCompact_range e.continuous)
  let c := BingSphereSidePush.standardSphereComplexHomeomorph
  let f (p : ↥(range e)) := (c.symm (boundaryChart.symm p)).val (1 : Fin 4)
  have hf : Continuous f :=
    (continuous_apply (1 : Fin 4)).comp (continuous_subtype_val.comp
      (c.symm.continuous.comp boundaryChart.symm.continuous))
  obtain ⟨κ,hκ,hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ((1 : ℝ)/3) (by norm_num)
  refine ⟨κ,hκ,fun _ t => ?_⟩
  have hval (i : Fin 3) :
      f (boundaryChart (edgePoint t i)) = (1 - t.val) * (Pi.single i (1 : ℝ) : CrossCoordinates) 0 := by
    change (c.symm (boundaryChart.symm (boundaryChart (edgePoint t i)))).val (0 : Fin 3).succ = _
    rw [Homeomorph.symm_apply_apply, edgePoint_model, lift_succ]
  have h₀ : f (boundaryChart (edgePoint t 0)) = 1 - t.val := by simp [hval]
  have h₁ : f (boundaryChart (edgePoint t 1)) = 0 := by simp [hval]
  by_contra! he
  have hdist : dist (boundaryChart (edgePoint t 0)) (boundaryChart (edgePoint t 1)) < κ := he
  have hu := hmod hdist
  rw [h₀, h₁, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [t.property.2])] at hu
  linarith [t.property.2]

/-- Pointwise matching and surjectivity control both directed distances at exactly the supplied
physical error. The function is the restriction of the source parameter map to the chosen seam. -/
theorem hausdorff_of_onto (A : AdjacentFaces) (t : ℝ) (J : Set E) (q : J → S2)
    (honto : range q = level A t) {η : ℝ} (hη : 0 ≤ η)
    (hnear : ∀ x : J, dist (e (q x)) x.val ≤ η) :
    hausdorffDist J (e '' level A t) ≤ η := by
  refine hausdorffDist_le_of_mem_dist hη ?_ ?_
  · intro x hx
    let w : J := ⟨x,hx⟩
    refine ⟨e (q w), mem_image_of_mem e (honto.subset (mem_range_self w)), ?_⟩
    exact (dist_comm x (e (q w))).trans_le (hnear w)
  · rintro y ⟨p,hp,rfl⟩
    obtain ⟨x,rfl⟩ := honto.symm.subset hp
    exact ⟨x.val,x.property,hnear x⟩

/-- The scale κ precedes every triangulation, stage, seam, and source map. With physical error
at most κ/4 every surjectively matched seam contains two points at distance at least κ/2. -/
theorem exists_macroscopic_scale :
    ∃ κ > 0, ∀ (A : AdjacentFaces) (t : Window) (J : Set E) (q : J → S2)
      (η : ℝ), range q = level A t.val → 0 ≤ η → η ≤ κ / 4 →
      (∀ x : J, dist (e (q x)) x.val ≤ η) →
      (∃ x ∈ J, ∃ y ∈ J, κ / 2 ≤ dist x y) ∧ hausdorffDist J (e '' level A t.val) ≤ η := by
  obtain ⟨κ,hκ,hgap⟩ := uniform_target_gap
  refine ⟨κ,hκ,fun A t J q η honto hη hsmall hnear => ⟨?_,hausdorff_of_onto A t.val J q honto hη hnear⟩⟩
  obtain ⟨x,hx⟩ := honto.symm.subset (edgePoint_mem A t 0)
  obtain ⟨y,hy⟩ := honto.symm.subset (edgePoint_mem A t 1)
  refine ⟨x.val,x.property,y.val,y.property,?_⟩
  have h₀ := hnear x
  have h₁ := hnear y
  rw [hx] at h₀
  rw [hy, dist_comm] at h₁
  have ht := dist_triangle4 (e (edgePoint t 0)) x.val y.val (e (edgePoint t 1))
  linarith [hgap A t]

end RauzyN4.BingSeamMacroscopic
