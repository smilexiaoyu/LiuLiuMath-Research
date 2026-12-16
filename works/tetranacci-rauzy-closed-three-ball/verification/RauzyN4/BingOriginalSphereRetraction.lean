import RauzyN4.BingSidePLSphereApproximation
import RauzyN4.BingSphereNeighborhoodRetraction
import RauzyN4.OriginalComplementOneULCCertified
import RauzyN4.R148ActualEuclideanBoundarySphere
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalSphereRetraction
open R148ActualEuclideanBoundarySphere

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S2 := ↥(sphere (0 : E) 1)
abbrev e := boundaryEmbedding

/-- The frozen retraction in the original sphere parameter. -/
structure Neighborhood (ε : ℝ) where
  U : Set E
  openU : IsOpen U
  boundary_subset : range e ⊆ U
  param : C(U,S2)
  fixed : ∀ q : S2, param ⟨e q,boundary_subset (mem_range_self q)⟩ = q
  small : ∀ x : U, dist (e (param x)) (x : E) < ε

def Neighborhood.retract {ε : ℝ} (N : Neighborhood ε) : C(N.U,E) :=
  e.comp N.param

def boundaryChart : S2 ≃ₜ ↥(range e) :=
  boundaryEmbedding_isClosedEmbedding.isEmbedding.toHomeomorph

def Neighborhood.boundaryMap {ε : ℝ} (N : Neighborhood ε) : C(N.U, ↥(range e)) :=
  (boundaryChart : C(S2, ↥(range e))).comp N.param

theorem Neighborhood.param_eq_inverse_comp {ε : ℝ} (N : Neighborhood ε) :
    N.param = (boundaryChart.symm : C(↥(range e), S2)).comp N.boundaryMap := by
  apply ContinuousMap.ext
  intro x
  exact (boundaryChart.symm_apply_apply (N.param x)).symm

@[simp] theorem Neighborhood.retract_fixed {ε : ℝ} (N : Neighborhood ε) (q : S2) :
    N.retract ⟨e q,N.boundary_subset (mem_range_self q)⟩ = e q :=
  congrArg e (N.fixed q)

theorem Neighborhood.retract_range {ε : ℝ} (N : Neighborhood ε) :
    range N.retract = range e := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact mem_range_self (N.param x)
  · rintro _ ⟨q,rfl⟩
    exact ⟨⟨e q,N.boundary_subset (mem_range_self q)⟩,N.retract_fixed q⟩

@[simp] theorem Neighborhood.boundaryMap_val {ε : ℝ} (N : Neighborhood ε) (x : N.U) :
    (N.boundaryMap x : E) = N.retract x := rfl

/-- One and the same finite PL sphere and one retraction work for all
subsequent vertices, closed faces and fibers. -/
structure Stage (ε : ℝ) extends Neighborhood ε where
  P : Geometry.SimplicialComplex ℝ E
  finite_faces : P.faces.Finite
  pl_sphere : IsPLSphere 2 P.space
  inside : P.space ⊆ euclideanInside
  sphere_subset : P.space ⊆ U
  sphere_near : ∀ x ∈ P.space, ∃ q : S2, dist x (e q) < ε
  boundary_near : ∀ q : S2, ∃ x ∈ P.space, dist (e q) x < ε

def Stage.label {ε : ℝ} (s : Stage ε) : C(↥s.P.space,S2) :=
  s.param.comp ⟨Set.inclusion s.sphere_subset,continuous_inclusion s.sphere_subset⟩

def Stage.retract {ε : ℝ} (s : Stage ε) : C(s.U,E) := s.toNeighborhood.retract

@[simp] theorem Stage.retract_on_sphere {ε : ℝ} (s : Stage ε) (x : s.P.space) :
    s.retract ⟨x.val,s.sphere_subset x.property⟩ = e (s.label x) := rfl

theorem Stage.label_small {ε : ℝ} (s : Stage ε) (x : s.P.space) :
    dist (e (s.label x)) (x : E) < ε :=
  s.small ⟨x.val,s.sphere_subset x.property⟩

theorem Stage.same_label_distance {ε : ℝ} (s : Stage ε) (x y : s.P.space)
    (h : s.label x = s.label y) : dist (x : E) (y : E) < 2 * ε := by
  have hx := (dist_comm _ _).trans_lt (s.label_small x)
  rw [h] at hx
  exact (dist_triangle (x : E) (e (s.label y)) (y : E)).trans_lt
    (by linarith [s.label_small y])

theorem small_neighborhood {ε : ℝ} (hε : 0 < ε) : Nonempty (Neighborhood ε) := by
  obtain ⟨U,hU,r,hopen,hfix,hsmall⟩ :=
    BingSphereNeighborhoodRetraction.exists_small_open_neighborhood_retraction
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding hε
  exact ⟨⟨U,hopen,hU,r,hfix,hsmall⟩⟩

/-- First fix the complete neighborhood retraction. Compactness gives
a positive buffer. The actual inside PL sphere can then meet any smaller
two-sided Hausdorff tolerance without changing the initial map or its domain. -/
theorem stage_in_neighborhood {ε η : ℝ} (N : Neighborhood ε) (hε : 0 < ε) (hη : 0 < η) :
    ∃ s : Stage ε, s.toNeighborhood = N ∧
      (∀ x ∈ s.P.space, ∃ q : S2, dist x (e q) < η) ∧
      ∀ q : S2, ∃ x ∈ s.P.space, dist (e q) x < η := by
  classical
  obtain ⟨δ,hδ,hbuf⟩ :=
    (isCompact_range boundaryEmbedding.continuous).exists_thickening_subset_open
      N.openU N.boundary_subset
  let t := min (min ε η) δ
  have ht : 0 < t := lt_min (lt_min hε hη) hδ
  have htε : t ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have htη : t ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨a,ha⟩ := euclideanInside_isConnected.nonempty
  have ha' : a ∈ (range e)ᶜ := boundaryEmbedding_range.symm ▸ actualComplementPair.left_subset_compl ha
  obtain ⟨P,hPfin,_,_,_,_,hPL,hside,hf,hb⟩ :=
    BingSidePLSphereApproximation.exists_side_PL_sphere_two_sided_approximation
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha'
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling ht
  have hInside : P.space ⊆ euclideanInside := by
    rw [boundaryEmbedding_range, connectedComponentIn_eq_inside ha] at hside
    exact hside
  have hin : P.space ⊆ N.U := by
    intro x hx
    obtain ⟨q,hq⟩ := hf x hx
    exact hbuf (mem_thickening_iff.mpr ⟨e q,mem_range_self q,hq.trans_le (min_le_right _ _)⟩)
  have hf' (v : ℝ) (hv : t ≤ v) : ∀ x ∈ P.space, ∃ q : S2, dist x (e q) < v := by
    intro x hx
    obtain ⟨q,h⟩ := hf x hx
    exact ⟨q,h.trans_le hv⟩
  have hb' (v : ℝ) (hv : t ≤ v) : ∀ q : S2, ∃ x ∈ P.space, dist (e q) x < v := by
    intro q
    obtain ⟨x,hx,h⟩ := hb q
    exact ⟨x,hx,h.trans_le hv⟩
  let s : Stage ε :=
    { toNeighborhood := N, P := P, finite_faces := hPfin, pl_sphere := hPL
      inside := hInside, sphere_subset := hin, sphere_near := hf' ε htε, boundary_near := hb' ε htε }
  exact ⟨s,rfl,hf' η htη,hb' η htη⟩

theorem exists_stage {ε : ℝ} (hε : 0 < ε) : Nonempty (Stage ε) := by
  obtain ⟨N⟩ := small_neighborhood hε
  obtain ⟨s,_,_,_⟩ := stage_in_neighborhood N hε hε
  exact ⟨s⟩

end RauzyN4.BingOriginalSphereRetraction
