import Mathlib

/-! Radial ambient extension of any homeomorphism of the unit sphere. -/

open Set Metric

namespace RauzyN4.BingRadialSphereExtension

variable {E : Type*} [NormedAddCommGroup E]

private abbrev Punctured (E : Type*) [Zero E] := ({0}ᶜ : Set E)

section

variable [NormedSpace ℝ E]

private noncomputable def onPunctured
    (u : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) : Punctured E ≃ₜ Punctured E :=
  ((homeomorphUnitSphereProd E).trans (u.prodCongr (Homeomorph.refl _))).trans
    (homeomorphUnitSphereProd E).symm

private theorem coe_onPunctured (u : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    (x : Punctured E) :
    (onPunctured u x : E) = ‖(x : E)‖ • (u ((homeomorphUnitSphereProd E x).1) : E) := by
  change ((homeomorphUnitSphereProd E).symm
    (u ((homeomorphUnitSphereProd E x).1), (homeomorphUnitSphereProd E x).2) : E) = _
  simp only [homeomorphUnitSphereProd_symm_apply_coe, homeomorphUnitSphereProd_apply_snd_coe]

private theorem norm_onPunctured (u : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    (x : Punctured E) : ‖(onPunctured u x : E)‖ = ‖(x : E)‖ := by
  rw [coe_onPunctured, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    norm_eq_of_mem_sphere, mul_one]

end

private noncomputable def fill (h : Punctured E ≃ₜ Punctured E) (x : E) : E := by
  classical
  exact if hx : x ∈ Punctured E then (h ⟨x, hx⟩ : E) else 0

private theorem fill_zero (h : Punctured E ≃ₜ Punctured E) : fill h 0 = 0 := by
  classical
  simp [fill, Punctured]

private theorem fill_coe (h : Punctured E ≃ₜ Punctured E) (x : Punctured E) :
    fill h (x : E) = (h x : E) := by
  classical
  simp only [fill, dif_pos x.property]

private theorem fill_leftInverse (h : Punctured E ≃ₜ Punctured E) :
    Function.LeftInverse (fill h.symm) (fill h) := by
  intro x
  by_cases hx : x ∈ Punctured E
  · let z : Punctured E := ⟨x, hx⟩
    change fill h.symm (fill h (z : E)) = (z : E)
    rw [fill_coe h z, fill_coe h.symm (h z), h.symm_apply_apply]
  · have hx₀ : x = 0 := by simpa [Punctured] using hx
    subst x
    rw [fill_zero, fill_zero]

private theorem norm_fill (h : Punctured E ≃ₜ Punctured E)
    (hh : ∀ x : Punctured E, ‖(h x : E)‖ = ‖(x : E)‖) (x : E) :
    ‖fill h x‖ = ‖x‖ := by
  by_cases hx : x ∈ Punctured E
  · let z : Punctured E := ⟨x, hx⟩
    change ‖fill h (z : E)‖ = ‖(z : E)‖
    rw [fill_coe h z]
    exact hh z
  · have hx₀ : x = 0 := by simpa [Punctured] using hx
    subst x
    rw [fill_zero]

private theorem continuous_fill (h : Punctured E ≃ₜ Punctured E)
    (hh : ∀ x : Punctured E, ‖(h x : E)‖ = ‖(x : E)‖) : Continuous (fill h) := by
  have hsub : ContinuousOn (fill h) (Punctured E) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (Punctured E).domRestrict (fill h) = fun z : Punctured E => (h z : E) :=
      funext (fill_coe h)
    rw [he]
    exact continuous_subtype_val.comp h.continuous
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro y hy
    simpa only [fill_zero, dist_zero_right, norm_fill h hh] using hy
  · exact hsub.continuousAt (isOpen_compl_singleton.mem_nhds (by simpa [Punctured] using hx))

variable [NormedSpace ℝ E]

/-- On the punctured space this is `u` in the direction coordinate and the
identity in the radius coordinate. Both maps fix zero. -/
noncomputable def radialExtension (u : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) : E ≃ₜ E where
  toFun := fill (onPunctured u)
  invFun := fill (onPunctured u).symm
  left_inv := fill_leftInverse (onPunctured u)
  right_inv := fill_leftInverse (onPunctured u).symm
  continuous_toFun := continuous_fill _ (norm_onPunctured u)
  continuous_invFun := continuous_fill _ (fun z => by
    simpa only [Homeomorph.apply_symm_apply] using
      (norm_onPunctured u ((onPunctured u).symm z)).symm)

theorem radialExtension_norm (u : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (x : E) :
    ‖radialExtension u x‖ = ‖x‖ :=
  norm_fill (onPunctured u) (norm_onPunctured u) x

theorem radialExtension_apply_on_sphere (u : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    (x : sphere (0 : E) 1) : radialExtension u (x : E) = (u x : E) := by
  let z : Punctured E := ⟨x, by simpa [Punctured] using ne_zero_of_mem_unit_sphere x⟩
  have hdir : (homeomorphUnitSphereProd E z).1 = x := by
    apply Subtype.ext
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    change ‖(x : E)‖⁻¹ • (x : E) = (x : E)
    rw [norm_eq_of_mem_sphere x, inv_one, one_smul]
  change fill (onPunctured u) (z : E) = (u x : E)
  rw [fill_coe (onPunctured u) z, coe_onPunctured, hdir]
  change ‖(x : E)‖ • (u x : E) = (u x : E)
  rw [norm_eq_of_mem_sphere x, one_smul]

theorem radialExtension_image_sphere (u : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (r : ℝ) :
    radialExtension u '' sphere (0 : E) r = sphere (0 : E) r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr
      ((radialExtension_norm u x).trans (mem_sphere_zero_iff_norm.mp hx))
  · intro hy
    let g := radialExtension u
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    apply mem_sphere_zero_iff_norm.mpr
    calc
      ‖g.symm y‖ = ‖g (g.symm y)‖ := (radialExtension_norm u _).symm
      _ = ‖y‖ := by rw [g.apply_symm_apply]
      _ = r := mem_sphere_zero_iff_norm.mp hy

theorem exists_radial_extension (u : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    ∃ Φ : E ≃ₜ E, (∀ x : sphere (0 : E) 1, Φ (x : E) = (u x : E)) ∧
      Φ '' sphere (0 : E) 1 = sphere (0 : E) 1 :=
  ⟨radialExtension u, radialExtension_apply_on_sphere u, radialExtension_image_sphere u 1⟩

end RauzyN4.BingRadialSphereExtension
