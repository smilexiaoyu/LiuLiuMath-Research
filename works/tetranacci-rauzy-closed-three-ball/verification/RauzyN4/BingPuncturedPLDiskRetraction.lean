import RauzyN4.BingSimplexNormedBall
import DifferentialGeometry.Topology.PiecewiseLinear.BallMarkedExtension

/-!
Research candidate; native elaboration and foundation audit are pending.

An actual PL disk minus any specified point of its relative interior
retracts onto its complete original boundary. The point is genuinely
centered before radial normalization. The normed-simplex homeomorphism
is not assumed to send the simplex barycenter to zero.

The actual BallStarring and BallMarkedExtension sources were read from
the fixed vendor. Their SHA256 values and that of the accepted B15
BingSimplexNormedBall are recorded in NullCapActualSourceOrigins_20261117.json.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingPuncturedPLDiskRetraction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000

private abbrev NormPlane := Fin 2 → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem exists_marked_disk_ball_homeomorph
    {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    {a : E} (ha : a ∈ D \ r '' stdSimplexBoundary 2) :
    ∃ h : ↥D ≃ₜ ↥(closedBall (0 : NormPlane) 1),
      h ⟨a, ha.1⟩ = ⟨0, by simp⟩ ∧
      ∀ x : ↥D, (h x : NormPlane) ∈ sphere (0 : NormPlane) 1 ↔
        (x : E) ∈ r '' stdSimplexBoundary 2 := by
  classical
  let beta : ↥(stdSimplex ℝ (Fin 3)) ≃ₜ ↥(closedBall (0 : NormPlane) 1) :=
    BingSimplexNormedBall.stdSimplexNormedBallHomeomorph
      (ContinuousLinearEquiv.refl ℝ NormPlane)
  let zeroBall : ↥(closedBall (0 : NormPlane) 1) := ⟨0, by simp⟩
  let u : ↥(stdSimplex ℝ (Fin 3)) := beta.symm zeroBall
  have hbeta (z : ↥(stdSimplex ℝ (Fin 3))) :
      (beta z : NormPlane) ∈ sphere (0 : NormPlane) 1 ↔
        (z : Fin 3 → ℝ) ∈ stdSimplexBoundary 2 := by
    have h := BingSimplexNormedBall.stdSimplexNormedBallHomeomorph_mem_sphere_iff
      (ContinuousLinearEquiv.refl ℝ NormPlane) z
    change (beta z : NormPlane) ∈ sphere (0 : NormPlane) 1 ↔
      (∃ i : Fin 3, (z : Fin 3 → ℝ) i = 0) at h
    exact h.trans ⟨fun hz => ⟨z.property, hz⟩, fun hz => hz.2⟩
  have hu : (u : Fin 3 → ℝ) ∉ stdSimplexBoundary 2 := by
    intro hu
    have hz := (hbeta u).mpr hu
    have hbu : beta u = zeroBall := beta.apply_symm_apply zeroBall
    rw [hbu] at hz
    norm_num [zeroBall, mem_sphere, dist_zero_right] at hz
  have hid : IsPLHomeomorphOn (id : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (stdSimplex ℝ (Fin 3)) (stdSimplex ℝ (Fin 3)) :=
    (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  have huOpen : (u : Fin 3 → ℝ) ∈ id '' openSimplex (stdVertices 1) := by
    rw [hid.image_openSimplex_stdVertices]
    exact ⟨u.property, by simpa only [image_id] using hu⟩
  have haOpen : a ∈ r '' openSimplex (stdVertices 1) := by
    rw [hr.image_openSimplex_stdVertices]
    exact ha
  obtain ⟨k, hk, hkc⟩ := hid.exists_stdCenter_eq_of_mem_image_openSimplex huOpen
  obtain ⟨f, hf, hfc⟩ := hr.exists_stdCenter_eq_of_mem_image_openSimplex haOpen
  let F : (Fin 3 → ℝ) → E := f ∘ Function.invFunOn k (stdSimplex ℝ (Fin 3))
  have hF : IsPLHomeomorphOn F (stdSimplex ℝ (Fin 3)) D := hk.symm.trans hf
  have hc : stdCenter 1 ∈ stdSimplex ℝ (Fin 3) :=
    openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 1)
  have hFu : F u = a := by
    change f (Function.invFunOn k (stdSimplex ℝ (Fin 3)) (u : Fin 3 → ℝ)) = a
    rw [← hkc, hk.bijOn.invOn_invFunOn.1 hc, hfc]
  have hFboundary : F '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 :=
    hF.image_stdSimplexBoundary_congr hr
  let eF : ↥(stdSimplex ℝ (Fin 3)) ≃ₜ ↥D :=
    { toFun := fun z => ⟨F z, hF.bijOn.mapsTo z.property⟩
      invFun := fun x => ⟨Function.invFunOn F (stdSimplex ℝ (Fin 3)) x,
        hF.symm.bijOn.mapsTo x.property⟩
      left_inv := fun z => Subtype.ext (hF.bijOn.invOn_invFunOn.1 z.property)
      right_inv := fun x => Subtype.ext (hF.bijOn.invOn_invFunOn.2 x.property)
      continuous_toFun := hF.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk
        (fun z : ↥(stdSimplex ℝ (Fin 3)) => hF.bijOn.mapsTo z.property)
      continuous_invFun := hF.symm.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk
        (fun x : ↥D => hF.symm.bijOn.mapsTo x.property) }
  have heFboundary (x : ↥D) :
      (eF.symm x : Fin 3 → ℝ) ∈ stdSimplexBoundary 2 ↔
        (x : E) ∈ r '' stdSimplexBoundary 2 := by
    constructor
    · intro hx
      exact hFboundary.subset ⟨eF.symm x, hx,
        hF.bijOn.invOn_invFunOn.2 x.property⟩
    · intro hx
      obtain ⟨z, hz, hzx⟩ := hFboundary.symm.subset hx
      change Function.invFunOn F (stdSimplex ℝ (Fin 3)) (x : E) ∈ stdSimplexBoundary 2
      rw [← hzx, hF.bijOn.invOn_invFunOn.1 hz.1]
      exact hz
  refine ⟨eF.symm.trans beta, ?_, fun x => (hbeta (eF.symm x)).trans (heFboundary x)⟩
  have hmarked : eF u = ⟨a, ha.1⟩ := Subtype.ext hFu
  change beta (eF.symm ⟨a, ha.1⟩) = zeroBall
  rw [← hmarked, eF.symm_apply_apply]
  exact beta.apply_symm_apply zeroBall

/-- Removing any specified point outside the full boundary of an actual
PL disk admits an actual continuous retraction fixing that entire rim
pointwise. No contractibility or retraction certificate is an input. -/
theorem exists_retraction_of_punctured_pl_disk
    {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    {a : E} (ha : a ∈ D \ r '' stdSimplexBoundary 2) :
    ∃ R : C(↥(D \ {a}), ↥(r '' stdSimplexBoundary 2)),
      ∀ x : ↥(D \ {a}), (x : E) ∈ r '' stdSimplexBoundary 2 → (R x : E) = x := by
  obtain ⟨h, hzero, hboundary⟩ := exists_marked_disk_ball_homeomorph hr ha
  let v : C(↥(D \ {a}), NormPlane) :=
    ⟨fun x => (h ⟨x, x.property.1⟩ : NormPlane),
      continuous_subtype_val.comp
        (h.continuous.comp (continuous_subtype_val.subtype_mk
          (fun x : ↥(D \ {a}) => x.property.1)))⟩
  have hv (x : ↥(D \ {a})) : v x ≠ 0 := by
    intro hx
    have heq : h ⟨x, x.property.1⟩ = h ⟨a, ha.1⟩ := by
      rw [hzero]
      exact Subtype.ext hx
    exact x.property.2 (congrArg (fun z : ↥D => (z : E)) (h.injective heq))
  have hnorm (x : ↥(D \ {a})) : ‖v x‖ ≠ 0 := norm_ne_zero_iff.mpr (hv x)
  have hnmem (x : ↥(D \ {a})) : ‖v x‖⁻¹ • v x ∈ sphere (0 : NormPlane) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hnorm x)]
  let n : C(↥(D \ {a}), ↥(sphere (0 : NormPlane) 1)) :=
    { toFun := fun x => ⟨‖v x‖⁻¹ • v x, hnmem x⟩
      continuous_toFun := ((v.continuous.norm.inv₀ hnorm).smul v.continuous).subtype_mk
        hnmem }
  have hbackmem (z : ↥(sphere (0 : NormPlane) 1)) :
      (h.symm ⟨z, sphere_subset_closedBall z.property⟩ : E) ∈
        r '' stdSimplexBoundary 2 := by
    apply (hboundary (h.symm ⟨z, sphere_subset_closedBall z.property⟩)).mp
    rw [h.apply_symm_apply]
    exact z.property
  let back : C(↥(sphere (0 : NormPlane) 1), ↥(r '' stdSimplexBoundary 2)) :=
    { toFun := fun z =>
        ⟨h.symm ⟨z, sphere_subset_closedBall z.property⟩, hbackmem z⟩
      continuous_toFun :=
        (continuous_subtype_val.comp
          (h.symm.continuous.comp (continuous_subtype_val.subtype_mk
            (fun z : ↥(sphere (0 : NormPlane) 1) =>
              sphere_subset_closedBall z.property)))).subtype_mk hbackmem }
  refine ⟨back.comp n, ?_⟩
  intro x hx
  have hvSphere : v x ∈ sphere (0 : NormPlane) 1 :=
    (hboundary ⟨x, x.property.1⟩).mpr hx
  have hn : (n x : NormPlane) = v x := by
    change ‖v x‖⁻¹ • v x = v x
    rw [mem_sphere_zero_iff_norm.mp hvSphere, inv_one, one_smul]
  have heq : (⟨(n x : NormPlane), sphere_subset_closedBall (n x).property⟩ :
      ↥(closedBall (0 : NormPlane) 1)) = h ⟨x, x.property.1⟩ := Subtype.ext hn
  change (h.symm ⟨(n x : NormPlane), sphere_subset_closedBall (n x).property⟩ : E) = (x : E)
  rw [heq, h.symm_apply_apply]

end RauzyN4.BingPuncturedPLDiskRetraction
