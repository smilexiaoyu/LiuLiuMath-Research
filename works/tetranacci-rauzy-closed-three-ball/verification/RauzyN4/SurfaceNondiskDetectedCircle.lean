import RauzyN4.SurfaceBoundaryEuler
import RauzyN4.SurfaceDetectedCircleChoice

/-!
Actual detected nonseparating circles in each remaining genus case:
closed Euler characteristic different from two, or a connected
orientable surface with one boundary circle that is not a disk.
The rational detector and all-basepoint fundamental-group injection
are produced, together with the actual nonseparating PL circle.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceNondiskDetectedCircle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_circle_of_single_boundary_of_not_isPLBall
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsConnected K.space)
    (hbd : IsPLSphere 1 (boundaryComplex 2 K).space)
    (hnot : ¬ IsPLBall 2 K.space) :
    ∃ (J : Set E) (hJK : J ⊆ K.space), IsPLSphere 1 J ∧
      Disjoint J (boundaryComplex 2 K).space ∧ IsPreconnected (K.space \ J) ∧
      ∃ (y : J) (r : Path y y),
        fieldLoopHomologyClass (k := ℚ) (r.map (continuous_inclusion hJK)) ≠ 0 ∧
        ∀ z : J, Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hJK, continuous_inclusion hJK⟩ : C(J, K.space)) z) := by
  have hpos := SurfaceBoundaryEuler.bettiOne_pos_of_single_boundary_of_not_isPLBall
    K hK hconn hbd hnot
  letI : Nontrivial ((fieldSingularChains (k := ℚ) (X := K.space)).homology 1) :=
    Module.nontrivial_of_finrank_pos hpos
  exact SurfaceDetectedCircleChoice.exists_nonseparating_detected_circle_of_nontrivial_homology
    K hK hor hconn hbd.isConnected_one.isPreconnected

theorem exists_circle_of_closed_eulerChar_ne_two
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    (hconn : IsConnected K.space) (hχ : eulerChar K ≠ 2) :
    ∃ (J : Set E) (hJK : J ⊆ K.space), IsPLSphere 1 J ∧
      Disjoint J (boundaryComplex 2 K).space ∧ IsPreconnected (K.space \ J) ∧
      ∃ (y : J) (r : Path y y),
        fieldLoopHomologyClass (k := ℚ) (r.map (continuous_inclusion hJK)) ≠ 0 ∧
        ∀ z : J, Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hJK, continuous_inclusion hJK⟩ : C(J, K.space)) z) := by
  have hpos := hK.bettiOne_pos_of_isOrientable_of_eulerChar_ne_two K hconn hor hχ
  letI : Nontrivial ((fieldSingularChains (k := ℚ) (X := K.space)).homology 1) :=
    Module.nontrivial_of_finrank_pos hpos
  have hBd : (boundaryComplex 2 K).space = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨s, hs, _⟩ := (boundaryComplex 2 K).mem_space_iff.mp hx
    rw [hK.boundaryComplex_faces_eq_empty K] at hs
    exact hs.elim
  apply SurfaceDetectedCircleChoice.exists_nonseparating_detected_circle_of_nontrivial_homology
    K hK.isCombinatorialManifoldWithBoundary hor hconn
  rw [hBd]
  exact isPreconnected_empty

end RauzyN4.SurfaceNondiskDetectedCircle
