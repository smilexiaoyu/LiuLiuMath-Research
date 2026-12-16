import RauzyN4.BingSimplexNormedBall
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexComplex
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-!
Research candidate outside the current B14 57-module scope; not native validated.

The complete three-dimensional cube is modeled by the complete standard
tetrahedron, using the actual normed-simplex-ball homeomorphism followed by
the explicit affine coordinate map from the sup-norm unit ball to the cube.
There is no triangulation, collar, extension, or finite-complex certificate
among the inputs.  The source complex and its whole-carrier homeomorphism
are constructed here.
-/

noncomputable section
open Set Metric
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCubeThreeComplex

set_option autoImplicit false
set_option Elab.async false

private def cubeCoordinate
    (x : ↥(closedBall (0 : Fin 3 → ℝ) 1)) (i : Fin 3) : unitInterval :=
  ⟨(x.val i + 1) / 2, by
    have hx : ‖x.val‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using x.property
    have hi : |x.val i| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x.val i).trans hx
    exact ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩⟩

private def cubePoint
    (z : unitInterval × (Fin 2 → unitInterval)) : Fin 3 → ℝ :=
  Fin.cases (2 * (z.1 : ℝ) - 1) (fun i => 2 * (z.2 i : ℝ) - 1)

private theorem cubePoint_norm_le
    (z : unitInterval × (Fin 2 → unitInterval)) : ‖cubePoint z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change |2 * (z.1 : ℝ) - 1| ≤ 1
    exact abs_le.mpr
      ⟨by linarith [z.1.property.1], by linarith [z.1.property.2]⟩
  · change |2 * (z.2 j : ℝ) - 1| ≤ 1
    exact abs_le.mpr
      ⟨by linarith [(z.2 j).property.1], by linarith [(z.2 j).property.2]⟩

private def supBallCubeHomeomorph :
    ↥(closedBall (0 : Fin 3 → ℝ) 1) ≃ₜ
      (unitInterval × (Fin 2 → unitInterval)) where
  toFun x := (cubeCoordinate x 0, fun i => cubeCoordinate x i.succ)
  invFun z := ⟨cubePoint z, by
    simpa only [mem_closedBall, dist_zero_right] using cubePoint_norm_le z⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 2 * ((x.val 0 + 1) / 2) - 1 = x.val 0
      ring
    · change 2 * ((x.val j.succ + 1) / 2) - 1 = x.val j.succ
      ring
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      change ((2 * (z.1 : ℝ) - 1) + 1) / 2 = (z.1 : ℝ)
      ring
    · funext i
      apply Subtype.ext
      change ((2 * (z.2 i : ℝ) - 1) + 1) / 2 = (z.2 i : ℝ)
      ring
  continuous_toFun := by
    apply Continuous.prodMk
    · unfold cubeCoordinate
      apply Continuous.subtype_mk
      exact (((continuous_apply (0 : Fin 3)).comp continuous_subtype_val).add continuous_const).div_const 2
    · apply continuous_pi
      intro i
      unfold cubeCoordinate
      apply Continuous.subtype_mk
      exact (((continuous_apply i.succ).comp continuous_subtype_val).add continuous_const).div_const 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Continuous (fun z : unitInterval × (Fin 2 → unitInterval) =>
        2 * (z.1 : ℝ) - 1)
      fun_prop
    · change Continuous (fun z : unitInterval × (Fin 2 → unitInterval) =>
        2 * (z.2 j : ℝ) - 1)
      fun_prop

private def cubeComplex : Geometry.SimplicialComplex ℝ (Fin 4 → ℝ) :=
  simplexComplex (stdVertices 2) (stdVertices_affineIndependent 2)

private theorem cubeComplex_faces_finite : Finite cubeComplex.faces :=
  (simplexComplex_faces_finite (stdVertices 2)
    (stdVertices_affineIndependent 2)).to_subtype

private theorem cubeComplex_card_le
    (s : Finset (Fin 4 → ℝ)) (hs : s ∈ cubeComplex.faces) : s.card ≤ 4 := by
  have hs' : s.Nonempty ∧ s ⊆ stdVertices 2 := hs
  simpa only [card_stdVertices] using Finset.card_le_card hs'.2

private theorem cubeComplex_space :
    cubeComplex.space = stdSimplex ℝ (Fin 4) := by
  have hne : (stdVertices 2).Nonempty := Finset.card_pos.mp (by
    rw [card_stdVertices]
    norm_num)
  exact (simplexComplex_space (stdVertices 2)
    (stdVertices_affineIndependent 2) hne).trans (convexHull_stdVertices 2)

private def cubeComplexHomeomorph :
    cubeComplex.space ≃ₜ (unitInterval × (Fin 2 → unitInterval)) :=
  (Homeomorph.setCongr cubeComplex_space).trans
    ((BingSimplexNormedBall.stdSimplexNormedBallHomeomorph
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))).trans supBallCubeHomeomorph)

/-- An actual finite three-dimensional source complex for the entire cube.
The model includes the whole carrier, so any closed fixed set comprising
bottom, top, and vertical sides can be transported through the homeomorphism. -/
theorem exists_finite_three_complex_cube_model :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 4 → ℝ),
      Finite K.faces ∧
      (∀ s : Finset (Fin 4 → ℝ), s ∈ K.faces → s.card ≤ 4) ∧
      Nonempty (K.space ≃ₜ (unitInterval × (Fin 2 → unitInterval))) := by
  exact ⟨cubeComplex, cubeComplex_faces_finite, cubeComplex_card_le,
    ⟨cubeComplexHomeomorph⟩⟩

end RauzyN4.BingCubeThreeComplex
