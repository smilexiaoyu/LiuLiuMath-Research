import RauzyN4.SurfaceBoundaryComponentHomology
import RauzyN4.FieldLoopHomologyNaturality
import RauzyN4.AnnularDetectedCircleInjection

/-!
Every chosen actual boundary component of a connected finite surface
with another boundary component has an actual nonzero rational loop
detector and an injective fundamental-group inclusion.  The actual
circle, detector, and injectivity are all produced internally.
-/

noncomputable section
open Set Topology Classical CategoryTheory AlgebraicTopology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceBoundaryComponentInjection

open SurfaceBoundaryComponentHomology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem boundary_component_detected_and_pi1_injective
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hconn : _root_.IsPreconnected K.space)
    (c d : ConnectedComponents (boundaryComplex 2 K).space) (hcd : c ≠ d) :
    IsPLSphere 1 (connectedComponentComplex (boundaryComplex 2 K) c).space ∧
      ∀ x : (connectedComponentComplex (boundaryComplex 2 K) c).space,
        (∃ q : Path x x, fieldLoopHomologyClass (k := ℚ)
          (q.map (boundaryComponentInclusion K c).continuous) ≠ 0) ∧
        Function.Injective (FundamentalGroup.map (boundaryComponentInclusion K c) x) := by
  let B := boundaryComplex 2 K
  let C := connectedComponentComplex B c
  letI : Finite B.faces := (boundaryComplex_faces_finite 2 K).to_subtype
  letI : Finite C.faces := (connectedComponentComplex_faces_finite B c).to_subtype
  have hB : IsCombinatorialManifold 1 B := isCombinatorialManifold_boundaryComplex K hK
  have hcircle : IsPLSphere 1 C.space := isPLSphere_one_of_edgeGraph_connected C
    (hB.connectedComponentComplex c)
    (edgeGraph_connected_of_isConnected_space C (isConnected_connectedComponentComplex_space B c))
  letI : PathConnectedSpace C.space := isPathConnected_iff_pathConnectedSpace.mp hcircle.isPathConnected_one
  have hdim : Module.finrank ℚ ((fieldSingularChains (k := ℚ) (X := C.space)).homology 1) = 1 :=
    bettiOne_polygon C hcircle
  letI : Nontrivial ((fieldSingularChains (k := ℚ) (X := C.space)).homology 1) :=
    Module.nontrivial_of_finrank_pos (by rw [hdim]; exact zero_lt_one)
  have hi := boundary_component_homologyMap_injective (k := ℚ) K hK hconn c d hcd
  refine ⟨hcircle, ?_⟩
  intro x
  obtain ⟨q, hq⟩ := FieldLoopHomologyNaturality.exists_detected_loop_of_homology_injective
    (k := ℚ) (boundaryComponentInclusion K c) hi x
  exact ⟨⟨q, hq⟩, AnnularDetectedCircleInjection.injective_of_actual_detected_circle
    hcircle (boundaryComponentInclusion K c) q hq x⟩

end RauzyN4.SurfaceBoundaryComponentInjection
