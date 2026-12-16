import RauzyN4.PinnedLoopCompatible

/-!
Actual PL crossing is stable at a fixed point under a sufficiently
small Lipschitz displacement when one surface has a height-preserving
chart and the other is locally an affine height plane.  The threshold
and the correcting ambient PL homeomorphism are produced internally.
The height adjustment follows the paid CrossingStability construction,
with an arbitrary small ambient displacement in place of a changed
linear functional.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.FixedPointCrossingStability

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem mem_image_homeomorph_iff (h : E ≃ₜ E) (S : Set E) (x : E) :
    x ∈ h '' S ↔ h.symm x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [h.symm_apply_apply] using hy
  · intro hx
    exact ⟨h.symm x, hx, h.apply_symm_apply x⟩

/-- A scalar correction in a direction lying in the model plane
preserves that plane and exactly rectifies the perturbed height. -/
theorem exists_height_adjustment
    (P : Submodule ℝ E) (ℓ : E →L[ℝ] ℝ) {d : E}
    (hd : d ∈ P) (hℓd : ℓ d = 1)
    {φ : E → ℝ} {k : NNReal} (hφ : IsPiecewiseAffineOn φ univ)
    (hφL : LipschitzWith k φ) (hφ0 : φ 0 = 0)
    (hsmall : k * ‖d‖₊ < 1) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ g 0 = 0 ∧
      g '' (P : Set E) = P ∧ ∀ x, ℓ (g x) = ℓ x + φ x := by
  have hvpl : IsPiecewiseAffineOn (fun x => φ x • d) univ :=
    hφ.affine_comp (LinearMap.toSpanSingleton ℝ E d).toAffineMap
  have hvlip : LipschitzWith (k * ‖d‖₊) (fun x => φ x • d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_mul, coe_nnnorm]
    have hbound := hφL.dist_le_mul x y
    rw [dist_eq_norm] at hbound
    calc ‖φ x - φ y‖ * ‖d‖ ≤ ((k : ℝ) * dist x y) * ‖d‖ :=
        mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
      _ = (k : ℝ) * ‖d‖ * dist x y := by ring
  have hg := isPLHomeomorphOn_id_add_of_lipschitz hvpl hvlip hsmall
  let g := (Homeomorph.Set.univ E).symm.trans (hg.homeomorph.trans (Homeomorph.Set.univ E))
  have hg0 : g 0 = 0 := by
    change 0 + φ 0 • d = 0
    rw [hφ0, zero_smul, add_zero]
  have hpoint : ∀ x, g x ∈ P ↔ x ∈ P :=
    fun x => P.add_mem_iff_left (P.smul_mem (φ x) hd)
  have himage : g '' (P : Set E) = P := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact (hpoint x).mpr hx
    · intro y hy
      refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
      exact (hpoint (g.symm y)).mp (by rwa [g.apply_symm_apply])
  refine ⟨g, hg, hg0, himage, fun x => ?_⟩
  change ℓ (x + φ x • d) = ℓ x + φ x
  rw [map_add, map_smul, hℓd, smul_eq_mul, mul_one]

/-- No C⁰ estimate is needed at a protected fixed point.  A positive
Lipschitz threshold follows from the actual PL chart on one compact
neighbourhood and gives an actual crossing after every allowed move. -/
theorem exists_stability_of_height_preserving_chart
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ)
    (P : Submodule ℝ E) (hP : Module.finrank ℝ P = 2)
    (hdim : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) {d : E} (hd : d ∈ P) (hℓd : ℓ d ≠ 0)
    (hheight : ∀ᶠ y in 𝓝 0, ℓ (H y) = ℓ y + ℓ (H 0))
    {S T : Set E}
    (hS : ∀ᶠ y in 𝓝 (H 0), y ∈ S ↔ y ∈ H '' (P : Set E))
    (hT : ∀ᶠ y in 𝓝 (H 0), y ∈ T ↔ ℓ y = ℓ (H 0)) :
    ∃ η : ℝ, 0 < η ∧ ∀ (u : E ≃ₜ E) (k : NNReal),
      IsPLHomeomorphOn u univ univ → LipschitzWith k (fun y => u y - y) →
      (k : ℝ) < η → u (H 0) = H 0 → HasPLCrossingAt (u '' S) T (H 0) := by
  obtain ⟨C, hC, -, hC0⟩ := exists_isHPolytope_subset_mem_nhds
    (x := (0 : E)) (U := univ) Filter.univ_mem
  have hzC : (0 : E) ∈ C := mem_of_mem_nhds hC0
  obtain ⟨G, kG, hG, hGL, hGH, -, -⟩ :=
    (hH.isPiecewiseAffineOn.mono_of_isPolyhedron hC.isPolyhedron (subset_univ C)).exists_lipschitz_extension
      hC.isPolyhedron isOpen_univ (subset_univ C)
  let d' : E := (ℓ d)⁻¹ • d
  have hd' : d' ∈ P := P.smul_mem _ hd
  have hℓd' : ℓ d' = 1 := by
    dsimp only [d']
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓd]
  let coeff : ℝ := ‖ℓ‖ * (kG : ℝ) * ‖d'‖
  have hcoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
  obtain ⟨η, hη, hcoeffη⟩ := exists_pos_mul_lt (a := (1 : ℝ)) zero_lt_one coeff
  refine ⟨η, hη, ?_⟩
  intro u k hu hdis hk hfix
  have hδ : IsPiecewiseAffineOn (fun y : E => u y - y) univ :=
    (hu.isPiecewiseAffineOn.prod_mk (isPiecewiseAffineOn_id isOpen_univ)).affine_comp
      ((LinearMap.fst ℝ E E - LinearMap.snd ℝ E E).toAffineMap)
  let φ : E → ℝ := fun y => ℓ (u (G y) - G y)
  have hδG : IsPiecewiseAffineOn (fun y : E => u (G y) - G y) univ := by
    have hc : IsPiecewiseAffineOn ((fun y : E => u y - y) ∘ G) univ := by
      simpa only [preimage_univ, inter_univ] using hδ.comp hG
    exact IsPiecewiseAffineOn.congr hc (fun _ _ => rfl)
  have hφ : IsPiecewiseAffineOn φ univ := hδG.affine_comp ℓ.toLinearMap.toAffineMap
  have hφL : LipschitzWith (‖ℓ‖₊ * (k * kG)) φ := ℓ.lipschitz.comp (hdis.comp hGL)
  have hφ0 : φ 0 = 0 := by
    change ℓ (u (G 0) - G 0) = 0
    rw [hGH hzC, hfix, sub_self, map_zero]
  have hsmall : (‖ℓ‖₊ * (k * kG)) * ‖d'‖₊ < 1 := by
    change (‖ℓ‖ * ((k : ℝ) * (kG : ℝ))) * ‖d'‖ < 1
    calc
      (‖ℓ‖ * ((k : ℝ) * (kG : ℝ))) * ‖d'‖ = coeff * (k : ℝ) := by dsimp [coeff]; ring
      _ ≤ coeff * η := mul_le_mul_of_nonneg_left hk.le hcoeff
      _ < 1 := hcoeffη
  obtain ⟨g, hg, hg0, hgP, hformula⟩ :=
    exists_height_adjustment P ℓ hd' hℓd' hφ hφL hφ0 hsmall
  let J : E ≃ₜ E := H.trans u
  let e : E ≃ₜ E := g.symm.trans J
  have hJ : IsPLHomeomorphOn J univ univ := hH.trans hu
  have he : IsPLHomeomorphOn e univ univ := hg.homeomorph_symm.trans hJ
  have hJ0 : J 0 = H 0 := hfix
  have hgs0 : g.symm 0 = 0 := g.injective ((g.apply_symm_apply 0).trans hg0.symm)
  have he0 : e 0 = H 0 := by
    change J (g.symm 0) = H 0
    rw [hgs0, hJ0]
  have hgsP : g.symm '' (P : Set E) = P := by
    calc
      g.symm '' (P : Set E) = g.symm '' (g '' (P : Set E)) :=
        congrArg (fun R : Set E => g.symm '' R) hgP.symm
      _ = P := by rw [image_image]; simp only [g.symm_apply_apply, image_id']
  have heP : e '' (P : Set E) = u '' (H '' (P : Set E)) := by
    change (J ∘ g.symm) '' (P : Set E) = _
    rw [image_comp, hgsP]
    exact image_comp u H (P : Set E)
  have hinv : Filter.Tendsto J.symm (𝓝 (H 0)) (𝓝 0) := by
    have ht : Filter.Tendsto J.symm (𝓝 (J 0)) (𝓝 0) := by
      simpa only [J.symm_apply_apply] using
        (J.symm.continuous.continuousAt (x := J 0)).tendsto
    rwa [hJ0] at ht
  have hnear : ∀ᶠ y in 𝓝 (H 0), J.symm y ∈ C ∧
      ℓ (H (J.symm y)) = ℓ (J.symm y) + ℓ (H 0) :=
    hinv.eventually (Filter.Eventually.and hC0 hheight)
  have hplane : ∀ᶠ y in 𝓝 (H 0),
      y ∈ e '' {z | ℓ z = 0} ↔ ℓ y = ℓ (H 0) := by
    filter_upwards [hnear] with y hy
    rw [mem_image_homeomorph_iff]
    change ℓ (g (J.symm y)) = 0 ↔ ℓ y = ℓ (H 0)
    rw [hformula]
    change ℓ (J.symm y) + ℓ (u (G (J.symm y)) - G (J.symm y)) = 0 ↔ _
    rw [hGH hy.1]
    have hJy : u (H (J.symm y)) = y := J.apply_symm_apply y
    rw [hJy, map_sub]
    constructor <;> intro h <;> linarith [hy.2]
  have hus : Filter.Tendsto u.symm (𝓝 (H 0)) (𝓝 (H 0)) := by
    have heq : u.symm (H 0) = H 0 :=
      u.injective ((u.apply_symm_apply (H 0)).trans hfix.symm)
    simpa only [heq] using (u.symm.continuous.continuousAt (x := H 0)).tendsto
  have himage : ∀ᶠ y in 𝓝 (H 0),
      y ∈ u '' (H '' (P : Set E)) ↔ y ∈ u '' S := by
    filter_upwards [hus.eventually hS] with y hy
    rw [mem_image_homeomorph_iff u (H '' (P : Set E)) y,
      mem_image_homeomorph_iff u S y]
    exact hy.symm
  have hcross : HasPLCrossingAt (P : Set E) {z | ℓ z = 0} 0 := by
    have hc := hasPLCrossingAt_affineSubspace_fiber P hP hdim ℓ.toLinearMap hd hℓd 0
    change HasPLCrossingAt {y | y - 0 ∈ P} {y | ℓ y = ℓ 0} 0 at hc
    have hPeq : {y : E | y - 0 ∈ P} = (P : Set E) := by
      ext y
      simp only [mem_ofPred_eq, sub_zero, SetLike.mem_coe]
    rwa [hPeq, map_zero] at hc
  have htrans := hcross.image_homeomorph e he
  rw [heP, he0] at htrans
  exact htrans.congr himage (hplane.and hT |>.mono fun _ hy => hy.1.trans hy.2.symm)

end RauzyN4.FixedPointCrossingStability
