import RauzyN4.WalledArcPartialDoubleRim
import RauzyN4.CoordinateSplitDisk
import RauzyN4.CoordinateSeamBoundaryContainment
import RauzyN4.SplitDiskTransversePosition
import RauzyN4.CoordinateDiskMotion
import RauzyN4.CoordinateAtlasCrossing

/-!
The original doubled boundary disk is put in actual transverse position
with its original seam.  Every coordinate ball, endpoint repair,
protecting neighborhood and intersection complex is produced internally.
The resulting finite one-manifold lives in the original partial double,
and its crossings are stated in that space's actual closed-double atlas.
-/
noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism RauzyN4.WalledArcPartialDouble

namespace RauzyN4.WalledArcTransverseDisk

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

local instance : DecidableEq E3 := Classical.decEq _
local instance : DecidableEq DoubleSpace := Classical.decEq _

private abbrev copied (N : Geometry.SimplicialComplex ℝ DoubleSpace)
    (T : Set DoubleSpace) : Set (double 3 N).space :=
  Subtype.val ⁻¹' (AnnularDoubleModel.inclusion N '' T)

structure Data {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
    {B : WalledArcBoundary.Data D A γ} (R : WalledArcPartialDouble.Data D B) where
  disk : Set DoubleSpace
  parameter : (Fin 3 → ℝ) → DoubleSpace
  embedding : IsPLHomeomorphOn parameter (stdSimplex ℝ (Fin 3)) disk
  subset : disk ⊆ R.double.complex.space
  rim_fixed : EqOn parameter R.parameter (stdSimplexBoundary 2)
  proper : disk ∩ (boundaryComplex 3 R.double.complex).space =
    parameter '' stdSimplexBoundary 2
  intersection : Geometry.SimplicialComplex ℝ DoubleSpace
  finite_intersection : intersection.faces.Finite
  intersection_space : intersection.space = disk ∩ R.double.seam.space
  intersection_manifold : IsCombinatorialManifoldWithBoundary 1 intersection
  intersection_boundary : (boundaryComplex 1 intersection).space = {R.endpoint0, R.endpoint1}
  crossings :
    letI : Finite R.double.complex.faces := R.double.complex_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 R.double.complex)
      (isCombinatorialManifold_double_succ_succ R.double.complex R.double.manifold)
    ∀ x ∈ intersection.space, x ≠ R.endpoint0 → x ≠ R.endpoint1 →
      ∀ y : (double 3 R.double.complex).space,
        (y : DoubleSpace × DoubleSpace × ℝ) = AnnularDoubleModel.inclusion R.double.complex x →
        ∃ e ∈ atlas E3 (double 3 R.double.complex).space, y ∈ e.source ∧
          HasPLCrossingAt (e '' (copied R.double.complex disk ∩ e.source))
            (e '' (copied R.double.complex R.double.seam.space ∩ e.source)) (e y)

theorem exists_actual_transverse_disk
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) (R : WalledArcPartialDouble.Data D B) :
    Nonempty (Data R) := by
  letI : Finite R.double.complex.faces := R.double.complex_finite.to_subtype
  letI : Finite R.double.positive.faces := R.double.positive_finite.to_subtype
  letI : Finite R.double.negative.faces := R.double.negative_finite.to_subtype
  letI : Finite R.double.seam.faces := R.double.seam_finite.to_subtype
  have hFK : R.double.seam.space ⊆ R.double.complex.space :=
    R.double.inter_eq.symm.subset.trans
      (inter_subset_left.trans (subset_union_left.trans R.double.union_eq.symm.subset))
  obtain ⟨M⟩ := CoordinateSplitDisk.exists_actual_model R.double.complex R.double.seam
    R.double.manifold R.double.seam_manifold
    (isPolyhedron_space R.double.positive) (isPolyhedron_space R.double.negative)
    R.double.union_eq R.double.inter_eq R.seam_proper R.embedding R.subset R.disk_proper
    R.first_embedding R.second_embedding R.rim_arcs R.first_side R.second_side
    R.endpoints_distinct R.first_zero R.first_one R.second_zero R.second_one
    R.first_seam R.second_seam R.endpoint0_boundary R.endpoint1_boundary
  let C := M.coordinates
  letI : Finite M.carrier.faces := M.finite_carrier.to_subtype
  letI : Finite C.modelSeam.faces := C.modelSeam_finite.to_subtype
  have hfront : frontier C.model = (boundaryComplex 3 M.carrier).space := by
    rw [← M.carrier_space]
    exact frontier_space_eq_boundaryComplex_space_of_finrank (by simp)
      M.carrier M.carrier_ball.isCombinatorialManifoldWithBoundary
  have hFbd : (boundaryComplex 2 C.modelSeam).space ⊆ (boundaryComplex 3 M.carrier).space :=
    (CoordinateSeamBoundaryContainment.actual_coordinate_boundary_subset
      R.double.complex R.double.seam R.double.manifold R.double.seam_manifold
      hFK R.seam_proper C).trans hfront.subset
  obtain ⟨G⟩ := SplitDiskTransversePosition.exists_actual_transverse_position
    M.carrier C.modelSeam M.carrier_ball C.modelSeam_manifold hFbd
    M.first_polyhedron M.second_polyhedron M.sides_cover M.sides_inter
    M.embedding M.subset M.proper M.first_embedding M.second_embedding M.rim
    M.first_side M.second_side M.endpoints_distinct M.first_zero M.first_one
    M.second_zero M.second_one M.first_seam M.second_seam
    M.endpoint0_boundary M.endpoint1_boundary M.endpoint0_proper M.endpoint1_proper
  have hGmodel : IsPLHomeomorphOn G.motion C.model C.model := by
    simpa only [M.carrier_space] using G.carrier_pl
  have hGfix : EqOn G.motion id (frontier C.model) :=
    fun z hz => G.boundary_fixed (hfront.subset hz)
  obtain ⟨U⟩ := CoordinateDiskMotion.exists_actual_motion R.double.complex R.double.seam
    R.double.manifold R.embedding R.disk_proper C G.motion hGmodel hGfix
  have h0Q : R.endpoint0 ∈ R.disk := by
    have h0A := R.first_zero ▸ R.first_embedding.bijOn.mapsTo
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    exact (R.disk_proper.symm.subset (R.rim_arcs.symm.subset (Or.inl h0A))).1
  have h1Q : R.endpoint1 ∈ R.disk := by
    have h1A := R.first_one ▸ R.first_embedding.bijOn.mapsTo
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    exact (R.disk_proper.symm.subset (R.rim_arcs.symm.subset (Or.inl h1A))).1
  have h0N := C.disk_subset h0Q
  have h1N := C.disk_subset h1Q
  letI : Finite G.intersection.faces := G.finite_intersection.to_subtype
  obtain ⟨J, hJfin, hJspace, hJman, hJbd⟩ := U.exists_actual_intersection
    G.intersection G.intersection_manifold G.intersection_space h0N h1N G.intersection_boundary
  have hmark : EqOn (U.map ∘ R.parameter) R.parameter (stdSimplexBoundary 2) :=
    fun t ht => U.rim t ht
  let _ := combinatorialChartedSpace (double 3 R.double.complex)
    (isCombinatorialManifold_double_succ_succ R.double.complex R.double.manifold)
  refine ⟨{
    disk := U.map '' R.disk
    parameter := U.map ∘ R.parameter
    embedding := U.embedding
    subset := U.subset
    rim_fixed := hmark
    proper := U.proper.trans hmark.image_eq.symm
    intersection := J
    finite_intersection := hJfin
    intersection_space := hJspace
    intersection_manifold := hJman
    intersection_boundary := hJbd
    crossings := ?_ }⟩
  intro x hx hx0 hx1 y hy
  have hxQF := hJspace.subset hx
  have hxN := U.subset_neighborhood hxQF.1
  have hwQ : C.chart x ∈ G.motion '' (C.chart '' R.disk) :=
    U.coordinate_image.subset (mem_image_of_mem C.chart hxQF.1)
  have hwF : C.chart x ∈ C.modelSeam.space :=
    (U.intersection_image.subset (mem_image_of_mem C.chart hxQF)).2
  have hw0 : C.chart x ≠ C.chart R.endpoint0 :=
    fun hh => hx0 (C.chart_pl.bijOn.injOn hxN h0N hh)
  have hw1 : C.chart x ≠ C.chart R.endpoint1 :=
    fun hh => hx1 (C.chart_pl.bijOn.injOn hxN h1N hh)
  have hwint : C.chart x ∈ interior C.model := by
    by_contra hn
    have hwBd : C.chart x ∈ (boundaryComplex 3 M.carrier).space :=
      hfront.subset ⟨subset_closure (C.chart_pl.bijOn.mapsTo hxN), hn⟩
    have hwrim := G.proper.subset ⟨hwQ, hwBd⟩
    rcases M.rim.subset hwrim with hwA | hwB
    · exact (M.first_seam.subset ⟨hwA, hwF⟩).elim hw0 hw1
    · exact (M.second_seam.subset ⟨hwB, hwF⟩).elim hw0 hw1
  have hc : HasPLCrossingAt (C.chart '' (U.map '' R.disk)) C.modelSeam.space (C.chart x) := by
    rw [U.coordinate_image]
    exact G.crossing (C.chart x) ⟨hwQ, hwF⟩ hw0 hw1
  exact CoordinateAtlasCrossing.from_actual_coordinates R.double.complex R.double.seam
    R.double.manifold hFK C U.subset_neighborhood hxN hwint hc y hy

end RauzyN4.WalledArcTransverseDisk
