import RauzyN4.DiskSeamCoordinates

/-!
The intrinsic boundary of the actual seam trace is contained in the
boundary of the actual coordinate ball.  This is only a containment;
it does not assert a global proper-intersection equality for the trace.
The proof uses the paid interior-neighborhood theorem for a codimension
zero PL embedding and equality of intrinsic boundary germs.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CoordinateSeamBoundaryContainment

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _

theorem boundary_trace_subset
    (K N F L : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite N.faces] [Finite F.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hNK : N.space ⊆ K.space) (hFK : F.space ⊆ K.space)
    (htrace : N.space ∩ F.space = L.space)
    (hFB : (boundaryComplex 2 F).space ⊆ (boundaryComplex 3 K).space) :
    (boundaryComplex 2 L).space ⊆ (boundaryComplex 3 N).space := by
  intro x hxB
  have hxL := boundaryComplex_space_subset 2 L hxB
  have hxN := (htrace.symm.subset hxL).1
  have hLF : L.space ⊆ F.space := htrace.symm.subset.trans inter_subset_right
  by_contra hxNB
  have hNhds : N.space ∈ 𝓝[K.space] x :=
    (isPolyhedron_space N).isPLHomeomorphOn_id.image_mem_nhdsWithin_of_notMem_boundaryComplex
      N K hN hK hNK hxN hxNB self_mem_nhdsWithin
  have hLnhds : L.space ∈ 𝓝[F.space] x := by
    rw [← htrace]
    exact Filter.inter_mem ((nhdsWithin_mono x hFK) hNhds) self_mem_nhdsWithin
  have hxFB : x ∈ (boundaryComplex 2 F).space :=
    (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin F L hF hL hLF hxL hLnhds).mp hxB
  exact hxNB (inter_boundaryComplex_space_subset_of_subset K N hK hN hNK
    ⟨hxN, hFB hxFB⟩)

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local instance : DecidableEq E3 := Classical.decEq _

theorem actual_coordinate_boundary_subset
    (K F : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F) (hFK : F.space ⊆ K.space)
    (hproper : F.space ∩ (boundaryComplex 3 K).space = (boundaryComplex 2 F).space)
    {Q : Set E} (C : DiskSeamCoordinates.Data K F Q) :
    (boundaryComplex 2 C.modelSeam).space ⊆ frontier C.model := by
  letI : Finite C.neighborhood.faces := C.neighborhood_finite.to_subtype
  letI : Finite C.trace.faces := C.trace_finite.to_subtype
  letI : Finite C.modelSeam.faces := C.modelSeam_finite.to_subtype
  have hLN : C.trace.space ⊆ C.neighborhood.space :=
    C.trace_eq.symm.subset.trans inter_subset_left
  have hφL : IsPLHomeomorphOn C.chart C.trace.space C.modelSeam.space := by
    rw [C.modelSeam_space]
    exact C.chart_pl.restrict (isPolyhedron_space C.trace) hLN
  have hLB : (boundaryComplex 2 C.trace).space ⊆
      (boundaryComplex 3 C.neighborhood).space :=
    boundary_trace_subset K C.neighborhood F C.trace hK
      C.neighborhood_ball.isCombinatorialManifoldWithBoundary hF C.trace_manifold
      C.neighborhood_subset hFK C.trace_eq
      (hproper.symm.subset.trans inter_subset_right)
  rw [boundaryComplex_space_of_isPLHomeomorphOn C.trace C.modelSeam C.trace_manifold hφL]
  exact (image_mono hLB).trans C.chart_boundary.subset

end RauzyN4.CoordinateSeamBoundaryContainment
