import RauzyN4.DiskSeamBallNeighborhood

/-!
One actual Euclidean three-dimensional model for the whole embedded disk
and the actual part of the seam meeting its internally produced ball.
No chart, triangulation of either coordinate image, or manifold trace is
supplied by the caller.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.DiskSeamCoordinates

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

structure Data (K F : Geometry.SimplicialComplex ℝ E) (D : Set E) where
  neighborhood : Geometry.SimplicialComplex ℝ E
  trace : Geometry.SimplicialComplex ℝ E
  neighborhood_finite : neighborhood.faces.Finite
  trace_finite : trace.faces.Finite
  neighborhood_ball : IsPLBall 3 neighborhood.space
  trace_manifold : IsCombinatorialManifoldWithBoundary 2 trace
  disk_subset : D ⊆ neighborhood.space
  neighborhood_subset : neighborhood.space ⊆ K.space
  trace_eq : neighborhood.space ∩ F.space = trace.space
  neighborhood_germ : ∀ x ∈ D, neighborhood.space ∈ 𝓝[K.space] x
  boundary_germ : ∀ x ∈ D, x ∈ (boundaryComplex 3 neighborhood).space ↔
    x ∈ (boundaryComplex 3 K).space
  trace_boundary_germ : ∀ x ∈ D ∩ F.space,
    x ∈ (boundaryComplex 2 trace).space ↔ x ∈ (boundaryComplex 2 F).space
  model : Set E3
  model_ball : IsPLBall 3 model
  chart : E → E3
  chart_pl : IsPLHomeomorphOn chart neighborhood.space model
  chart_boundary : chart '' (boundaryComplex 3 neighborhood).space = frontier model
  modelDisk : Geometry.SimplicialComplex ℝ E3
  modelSeam : Geometry.SimplicialComplex ℝ E3
  modelDisk_finite : modelDisk.faces.Finite
  modelSeam_finite : modelSeam.faces.Finite
  modelDisk_space : modelDisk.space = chart '' D
  modelSeam_space : modelSeam.space = chart '' trace.space
  modelDisk_ball : IsPLBall 2 modelDisk.space
  modelSeam_manifold : IsCombinatorialManifoldWithBoundary 2 modelSeam

/-- A single coordinate ball and both actual finite coordinate complexes
are chosen internally for the original disk and the original seam. -/
theorem exists_actual_coordinates
    (K F : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F) (hFK : F.space ⊆ K.space)
    {D : Set E} (hD : IsPLBall 2 D) (hDK : D ⊆ K.space) :
    Nonempty (Data K F D) := by
  classical
  obtain ⟨N, L, hNfin, hLfin, hNball, hLm, hDN, hNK, htrace,
    hnhds, hboundary, -, htraceBd⟩ :=
    DiskSeamBallNeighborhood.exists_ball_and_actual_surface_trace K F hK hF hFK hD hDK
  letI : Finite N.faces := hNfin.to_subtype
  letI : Finite L.faces := hLfin.to_subtype
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := 2) (by simp) (0 : E3) Filter.univ_mem
  let P := convexHull ℝ (T : Set E3)
  have hP : IsPLBall 3 P := isPLBall_convexHull_of_affineIndependent T hT hcard
  obtain ⟨n, hn⟩ := hNball
  obtain ⟨p, hp⟩ := hP
  let φ : E → E3 := p ∘ Function.invFunOn n (stdSimplex ℝ (Fin 4))
  have hφ : IsPLHomeomorphOn φ N.space P := hn.symm.trans hp
  have hNbd : n '' stdSimplexBoundary 3 = (boundaryComplex 3 N).space :=
    hn.image_stdSimplexBoundary_eq_boundaryComplex N rfl
  have hPbd : p '' stdSimplexBoundary 3 = frontier P :=
    hp.image_stdSimplexBoundary_eq_frontier
  have hφbd : φ '' (boundaryComplex 3 N).space = frontier P := by
    rw [← hNbd, image_image, ← hPbd]
    apply EqOn.image_eq
    intro x hx
    change p (Function.invFunOn n (stdSimplex ℝ (Fin 4)) (n x)) = p x
    exact congrArg p (hn.bijOn.invOn_invFunOn.1 hx.1)
  have hLN : L.space ⊆ N.space := fun _ hx => (htrace.symm.subset hx).1
  have hφD : IsPLHomeomorphOn φ D (φ '' D) := hφ.restrict hD.isPolyhedron hDN
  have hφL : IsPLHomeomorphOn φ L.space (φ '' L.space) :=
    hφ.restrict (isPolyhedron_space L) hLN
  have hDP : IsPLBall 2 (φ '' D) := hD.of_isPLHomeomorphOn hφD
  have hLP : IsPolyhedron (φ '' L.space) :=
    (isPolyhedron_space L).image_of_isPiecewiseAffineOn hφL.isPiecewiseAffineOn hφL.bijOn.injOn
  obtain ⟨A, hAfin, hAspace⟩ := hDP.isPolyhedron.exists_simplicialComplex
  obtain ⟨B, hBfin, hBspace⟩ := hLP.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  letI : Finite B.faces := hBfin.to_subtype
  have hφLB : IsPLHomeomorphOn φ L.space B.space := by
    rw [hBspace]
    exact hφL
  exact ⟨{
    neighborhood := N
    trace := L
    neighborhood_finite := hNfin
    trace_finite := hLfin
    neighborhood_ball := ⟨n, hn⟩
    trace_manifold := hLm
    disk_subset := hDN
    neighborhood_subset := hNK
    trace_eq := htrace
    neighborhood_germ := hnhds
    boundary_germ := hboundary
    trace_boundary_germ := htraceBd
    model := P
    model_ball := ⟨p, hp⟩
    chart := φ
    chart_pl := hφ
    chart_boundary := hφbd
    modelDisk := A
    modelSeam := B
    modelDisk_finite := hAfin
    modelSeam_finite := hBfin
    modelDisk_space := hAspace
    modelSeam_space := hBspace
    modelDisk_ball := hAspace.symm ▸ hDP
    modelSeam_manifold := hLm.of_isPLHomeomorphOn hφLB }⟩

end RauzyN4.DiskSeamCoordinates
