import RauzyN4.BingFiniteThreeRelativePush
import RauzyN4.BingSimplexNormedBall
import RauzyN4.BingSphereSideFrontier
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexComplex
import DifferentialGeometry.Topology.FixedPoint.NoRetraction
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic

/-!
Independent B15 research. Outside the current B14 57-module scope.
Not native validated.

The original small-circle filling condition produces two actual disjoint
nonempty complementary components of the original embedded sphere. No
separation, homology, collar, or extension certificate is an input.

If every complementary point belonged to the chosen component U, its closure
would be all of Euclidean three-space, using the actual original-sphere
frontier producer. An affine map of a whole closed three-ball, whose boundary
surrounds the compact sphere, can then be pushed into U while fixing that
entire boundary. Radial normalization would be a retraction of the standard
closed three-ball onto its sphere, contradicting the actual no-retraction
theorem. The whole-ball finite-complex model and the fixed boundary are both
constructed below.

This proves the existence of two distinct components, not that there are
exactly two. It does not assert that any continuous side cylinder is an
embedding, a PL map, or an ambient homeomorphism.
-/

noncomputable section
open Set Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingTwoComplementComponents

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)
private abbrev SourceSphere := ↥(sphere (0 : Space3) 1)
private abbrev SourceBall := ↥(closedBall (0 : Space3) 1)

private def sphereInclusion : C(SourceSphere, SourceBall) :=
  ⟨fun x => ⟨x.val, sphere_subset_closedBall x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

private def ballComplex : Geometry.SimplicialComplex ℝ (Fin 4 → ℝ) :=
  simplexComplex (stdVertices 2) (stdVertices_affineIndependent 2)

private theorem ballComplex_faces_finite : Finite ballComplex.faces :=
  (simplexComplex_faces_finite (stdVertices 2)
    (stdVertices_affineIndependent 2)).to_subtype

private theorem ballComplex_card_le
    (s : Finset (Fin 4 → ℝ)) (hs : s ∈ ballComplex.faces) : s.card ≤ 4 := by
  have hs' : s.Nonempty ∧ s ⊆ stdVertices 2 := hs
  simpa only [card_stdVertices] using Finset.card_le_card hs'.2

private theorem ballComplex_space :
    ballComplex.space = stdSimplex ℝ (Fin 4) := by
  have hne : (stdVertices 2).Nonempty := Finset.card_pos.mp (by
    rw [card_stdVertices]
    norm_num)
  exact (simplexComplex_space (stdVertices 2)
    (stdVertices_affineIndependent 2) hne).trans (convexHull_stdVertices 2)

private def ballComplexHomeomorph : ballComplex.space ≃ₜ SourceBall :=
  (Homeomorph.setCongr ballComplex_space).trans
    (BingSimplexNormedBall.stdSimplexNormedBallHomeomorph
      (EuclideanSpace.equiv (Fin 3) ℝ).symm)

private theorem exists_ball_push_fixed_sphere
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e) (a : Space3)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (g : C(SourceBall, Space3))
    (hgcl : range g ⊆ closure (connectedComponentIn (range e)ᶜ a))
    (hboundary : ∀ x : SourceSphere,
      g (sphereInclusion x) ∈ connectedComponentIn (range e)ᶜ a) :
    ∃ F : C(SourceBall, Space3),
      range F ⊆ connectedComponentIn (range e)ᶜ a ∧
      ∀ x : SourceSphere, F (sphereInclusion x) = g (sphereInclusion x) := by
  classical
  letI : Finite ballComplex.faces := ballComplex_faces_finite
  let c := ballComplexHomeomorph
  let gK : C(ballComplex.space, Space3) := g.comp ⟨c, c.continuous⟩
  let gE : (Fin 4 → ℝ) → Space3 :=
    fun x => if hx : x ∈ ballComplex.space then gK ⟨x, hx⟩ else 0
  have hgval (x : ballComplex.space) : gE x.val = gK x := by
    simp only [gE, dif_pos x.property]
  have hres : ballComplex.space.domRestrict gE = gK := by
    funext x
    exact hgval x
  have hgE : ContinuousOn gE ballComplex.space := by
    rw [continuousOn_iff_continuous_domRestrict, hres]
    exact gK.continuous
  have hgEcl : MapsTo gE ballComplex.space
      (closure (connectedComponentIn (range e)ᶜ a)) := by
    intro x hx
    rw [hgval ⟨x, hx⟩]
    exact hgcl ⟨c ⟨x, hx⟩, rfl⟩
  let b : C(SourceSphere, Fin 4 → ℝ) :=
    ⟨fun x => (c.symm (sphereInclusion x)).val,
      continuous_subtype_val.comp (c.symm.continuous.comp sphereInclusion.continuous)⟩
  let B : Set (Fin 4 → ℝ) := range b
  have hB : IsClosed B := (isCompact_range b.continuous).isClosed
  have hBK : B ⊆ ballComplex.space := by
    rintro x ⟨z, rfl⟩
    exact (c.symm (sphereInclusion z)).property
  have hgB : MapsTo gE B (connectedComponentIn (range e)ᶜ a) := by
    rintro x ⟨z, rfl⟩
    change gE (c.symm (sphereInclusion z)).val ∈ connectedComponentIn (range e)ᶜ a
    rw [hgval (c.symm (sphereInclusion z))]
    change g (c (c.symm (sphereInclusion z))) ∈ connectedComponentIn (range e)ᶜ a
    rw [Homeomorph.apply_symm_apply]
    exact hboundary z
  obtain ⟨f, hfU, hffix, _⟩ :=
    BingFiniteThreeRelativePush.sphere_component_relative_push_of_closed_fixed_set
      e he a hfill ballComplex ballComplex_card_le gE hgE hgEcl B hB hBK hgB
      (by norm_num : (0 : ℝ) < 1)
  refine ⟨f.comp ⟨c.symm, c.symm.continuous⟩, ?_, ?_⟩
  · rintro y ⟨z, rfl⟩
    exact hfU ⟨c.symm z, rfl⟩
  · intro z
    have h := hffix (c.symm (sphereInclusion z)) ⟨z, rfl⟩
    rw [hgval (c.symm (sphereInclusion z))] at h
    change f (c.symm (sphereInclusion z)) =
      g (c (c.symm (sphereInclusion z))) at h
    change f (c.symm (sphereInclusion z)) = g (sphereInclusion z)
    simpa only [Homeomorph.apply_symm_apply] using h

/-- Every actual component of the original complement misses a point of
that same original complement. The point is constructed using the original
small-circle filling condition and the no-retraction obstruction. -/
theorem exists_point_in_distinct_complement_component
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ) :
    ∃ b : Space3, b ∈ (range e)ᶜ ∧
      b ∉ connectedComponentIn (range e)ᶜ a := by
  classical
  by_contra hnone
  have hwhole : (range e)ᶜ ⊆ connectedComponentIn (range e)ᶜ a := by
    intro x hx
    by_contra hxU
    exact hnone ⟨x, hx, hxU⟩
  let U := connectedComponentIn (range e)ᶜ a
  have hScl : range e ⊆ closure U :=
    BingSphereSideFrontier.euclidean_range_subset_closure_component e he ha
  have hcl (x : Space3) : x ∈ closure U := by
    by_cases hx : x ∈ range e
    · exact hScl hx
    · exact subset_closure (hwhole hx)
  let q : SourceSphere := ⟨PiLp.single 2 (0 : Fin 3) (1 : ℝ), by simp⟩
  let p : Space3 := e q
  obtain ⟨R, hR, hSR⟩ :=
    (isCompact_range e.continuous).isBounded.subset_ball_lt 0 p
  let g : C(SourceBall, Space3) :=
    ⟨fun x => p + R • x.val, by fun_prop⟩
  have hgcl : range g ⊆ closure U := by
    intro x _
    exact hcl x
  have hboundary (x : SourceSphere) : g (sphereInclusion x) ∈ U := by
    apply hwhole
    intro hxS
    have hxnorm : ‖x.val‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using x.property
    have hdist : dist (g (sphereInclusion x)) p = R := by
      change dist (p + R • x.val) p = R
      rw [dist_eq_norm]
      have hsub : p + R • x.val - p = R • x.val := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hxnorm, mul_one]
    have hlt := mem_ball.mp (hSR hxS)
    rw [hdist] at hlt
    exact (lt_irrefl R) hlt
  obtain ⟨F, hFU, hFboundary⟩ :=
    exists_ball_push_fixed_sphere e he a hfill g hgcl hboundary
  let v : C(SourceBall, Space3) := ⟨fun x => F x - p, by fun_prop⟩
  have hvne (x : SourceBall) : v x ≠ 0 := by
    intro hx
    have hFp : F x = p := sub_eq_zero.mp hx
    have hFpU : p ∈ U := hFp ▸ hFU ⟨x, rfl⟩
    exact connectedComponentIn_subset (range e)ᶜ a hFpU ⟨q, rfl⟩
  have hunit (x : SourceBall) : ‖v x‖⁻¹ • v x ∈ sphere (0 : Space3) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hvne x))]
  let r : SourceBall → SourceSphere := fun x => ⟨‖v x‖⁻¹ • v x, hunit x⟩
  have hr : Continuous r :=
    ((v.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hvne x))).smul
      v.continuous).subtype_mk _
  have hret (x : SourceSphere) : r (sphereInclusion x) = x := by
    apply Subtype.ext
    change ‖v (sphereInclusion x)‖⁻¹ • v (sphereInclusion x) = x.val
    have hv : v (sphereInclusion x) = R • x.val := by
      change F (sphereInclusion x) - p = R • x.val
      rw [hFboundary]
      change p + R • x.val - p = R • x.val
      abel
    have hxnorm : ‖x.val‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using x.property
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hxnorm, mul_one,
      smul_smul, inv_mul_cancel₀ (ne_of_gt hR), one_smul]
  exact DifferentialGeometry.Topology.FixedPoint.not_exists_retraction_closedBall_sphere
    (E := Space3) (by norm_num [Space3]) ⟨r, hr, hret⟩

/-- Two actual points of the original complement have disjoint nonempty
connected components. Only the original embedding and original small-circle
condition are inputs; component existence is paid inside the proof. -/
theorem exists_distinct_complement_components
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ) :
    ∃ a b : Space3,
      a ∈ (range e)ᶜ ∧ b ∈ (range e)ᶜ ∧
      Disjoint (connectedComponentIn (range e)ᶜ a)
        (connectedComponentIn (range e)ᶜ b) := by
  classical
  have hne : range e ≠ univ := by
    intro hrange
    have hcompact : IsCompact (univ : Set Space3) := by
      rw [← hrange]
      exact isCompact_range e.continuous
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace Space3))
      (isCompact_univ_iff.mp hcompact)
  obtain ⟨a, ha⟩ := Set.nonempty_compl.mpr hne
  obtain ⟨b, hb, hbU⟩ :=
    exists_point_in_distinct_complement_component e he a ha hfill
  refine ⟨a, b, ha, hb, Set.disjoint_left.mpr ?_⟩
  intro x hxU hxV
  have hUV : connectedComponentIn (range e)ᶜ a =
      connectedComponentIn (range e)ᶜ b :=
    (connectedComponentIn_eq hxU).trans (connectedComponentIn_eq hxV).symm
  apply hbU
  rw [hUV]
  exact mem_connectedComponentIn hb

end RauzyN4.BingTwoComplementComponents
