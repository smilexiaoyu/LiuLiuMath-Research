import RauzyN4.SurfaceSeparatingSide
import RauzyN4.SurfaceSingleBoundaryHomology
import RauzyN4.FieldLoopHomologyNaturality

/-!
A rationally detected interior PL circle in a compact orientable
surface with zero or one old boundary component is nonseparating.
If it separated, the actual side disjoint from the old boundary would
have that circle as its whole boundary, and its explicit orientation
chain would kill the same actual detected loop.
-/

noncomputable section
open Set Topology Classical CategoryTheory AlgebraicTopology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceDetectedNonseparation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X]

/-- The detector may land in any space.  The conclusion concerns the
literal complement in the original finite surface, and the old
boundary is allowed to be empty. -/
theorem isPreconnected_complement_of_detected_circle
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hor : IsOrientable 2 K) (hconn : IsPreconnected K.space)
    (hbdconn : IsPreconnected (boundaryComplex 2 K).space)
    {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space)
    (f : C(K.space, X)) {y : J} (q : Path y y)
    (hq : fieldLoopHomologyClass (k := ℚ) (q.map
      (f.comp ⟨Set.inclusion hJK, continuous_inclusion hJK⟩).continuous) ≠ 0) :
    IsPreconnected (K.space \ J) := by
  by_contra hsep
  obtain ⟨R, hRfin, hR, hRo, _, hRK, hRbd, _⟩ :=
    SurfaceSeparatingSide.exists_side_with_only_circle_boundary
      K hK hor hconn hbdconn hJ hJK hBd hsep
  letI : Finite R.faces := hRfin.to_subtype
  have hRcircle : IsPLSphere 1 (boundaryComplex 2 R).space := by
    rw [hRbd]
    exact hJ
  let toBoundary : C(J, (boundaryComplex 2 R).space) :=
    ⟨fun x => ⟨x.val, hRbd.symm.subset x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let b := SurfaceSingleBoundaryHomology.boundaryInclusion R
  let v : C(R.space, X) := f.comp ⟨Set.inclusion hRK, continuous_inclusion hRK⟩
  have hbzero := SurfaceSingleBoundaryHomology.boundary_homologyMap_eq_zero R hR hRo hRcircle
  have hzeroR : fieldLoopHomologyClass (k := ℚ)
      ((q.map toBoundary.continuous).map b.continuous) = 0 := by
    have h := FieldLoopHomologyNaturality.loopClass_map (k := ℚ) b
      (q.map toBoundary.continuous)
    unfold FieldLoopHomologyNaturality.homologyMap at h
    rw [hbzero] at h
    exact h.symm
  have hzeroX := FieldLoopHomologyNaturality.loopClass_map (k := ℚ) v
    ((q.map toBoundary.continuous).map b.continuous)
  rw [hzeroR, map_zero] at hzeroX
  have hpath : (((q.map toBoundary.continuous).map b.continuous).map v.continuous) =
      q.map (f.comp ⟨Set.inclusion hJK, continuous_inclusion hJK⟩).continuous := by
    apply Path.ext
    funext t
    rfl
  rw [hpath] at hzeroX
  exact hq hzeroX.symm

end RauzyN4.SurfaceDetectedNonseparation
