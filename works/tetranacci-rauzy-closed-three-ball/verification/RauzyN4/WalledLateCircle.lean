import RauzyN4.WalledSurfaceCobordism

/-!
The annular branch of the hierarchy chooses its own actual late
circle.  Its rational detector stays in the original late face and
its inclusion in the actual carrier is injective.  The empty-boundary
lemma is the elementary vertex-link argument from EmptyBoundaryManifold
(DifferentialGeometry contributors, Apache 2.0).
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledLateCircle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open WalledSurfaceCobordism

local instance : DecidableEq E3 := Classical.decEq _

private theorem closed_of_empty_boundary
    (K : Geometry.SimplicialComplex ℝ E3)
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hB : (boundaryComplex 2 K).space = ∅) : IsCombinatorialManifold 2 K := by
  intro v hv
  rcases hK v hv with hS | hball
  · exact hS
  · have hvB : {v} ∈ (boundaryComplex 2 K).faces := by
      refine ⟨hv, {v}, hv, Subset.rfl, by simp, ?_⟩
      simpa only [Finset.card_singleton, Nat.add_sub_cancel_right] using hball
    have hxB := (boundaryComplex 2 K).subset_space hvB (Finset.mem_singleton_self v)
    exact (notMem_empty v (hB ▸ hxB)).elim

private theorem map_comp {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

/-- Zero or one connected boundary component is the precise annular
branch.  Several boundary components are handled by the arc branch. -/
theorem exists_actual_detected_circle
    (D : WalledSurfaceCobordism.Data)
    (hbd : IsPreconnected (boundaryComplex 2 D.late).space)
    (hnot : ¬ IsPLBall 2 D.late.space) :
    ∃ (J : Set E3) (hJL : J ⊆ D.late.space), IsPLSphere 1 J ∧
      Disjoint J (boundaryComplex 2 D.late).space ∧
      IsPreconnected (D.late.space \ J) ∧
      ∃ (y : J) (q : Path y y),
        fieldLoopHomologyClass (k := ℚ) (q.map (continuous_inclusion hJL)) ≠ 0 ∧
        ∀ x : J, Function.Injective (FundamentalGroup.map
          (ContinuousMap.inclusion (hJL.trans D.late_subset)) x) := by
  letI : Finite D.late.faces := D.finite_late.to_subtype
  have hchoice : ∃ (J : Set E3) (hJL : J ⊆ D.late.space), IsPLSphere 1 J ∧
      Disjoint J (boundaryComplex 2 D.late).space ∧
      IsPreconnected (D.late.space \ J) ∧
      ∃ (y : J) (q : Path y y),
        fieldLoopHomologyClass (k := ℚ) (q.map (continuous_inclusion hJL)) ≠ 0 ∧
        ∀ x : J, Function.Injective (FundamentalGroup.map
          (ContinuousMap.inclusion hJL) x) := by
    by_cases hne : (boundaryComplex 2 D.late).space.Nonempty
    · let B := boundaryComplex 2 D.late
      letI : Finite B.faces := (boundaryComplex_faces_finite 2 D.late).to_subtype
      have hB : IsCombinatorialManifold 1 B :=
        isCombinatorialManifold_boundaryComplex D.late D.late_manifold
      have hcircle : IsPLSphere 1 B.space :=
        isPLSphere_one_of_edgeGraph_connected B hB
          (edgeGraph_connected_of_isConnected_space B ⟨hne, hbd⟩)
      exact SurfaceNondiskDetectedCircle.exists_circle_of_single_boundary_of_not_isPLBall
        D.late D.late_manifold D.late_orientable D.late_connected hcircle hnot
    · have hempty : (boundaryComplex 2 D.late).space = ∅ := not_nonempty_iff_eq_empty.mp hne
      have hχ : eulerChar D.late ≠ 2 := D.late_admissible.resolve_left hne
      exact SurfaceNondiskDetectedCircle.exists_circle_of_closed_eulerChar_ne_two
        D.late (closed_of_empty_boundary D.late D.late_manifold hempty)
        D.late_orientable D.late_connected hχ
  obtain ⟨J, hJL, hJ, hJB, hnonsep, y, q, hq, hinj⟩ := hchoice
  refine ⟨J, hJL, hJ, hJB, hnonsep, y, q, hq, ?_⟩
  intro x
  let f : C(J, D.late.space) := ContinuousMap.inclusion hJL
  let g : C(D.late.space, D.carrier.space) := ContinuousMap.inclusion D.late_subset
  have h : Function.Injective (FundamentalGroup.map (g.comp f) x) := by
    rw [← map_comp]
    exact (D.late_injective (f x)).comp (hinj x)
  exact h

end RauzyN4.WalledLateCircle
