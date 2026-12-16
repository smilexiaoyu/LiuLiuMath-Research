import RauzyN4.FixedPointCrossingStability

/-!
The actual two-half-plane model supplied by a conical endpoint repair
has a height-preserving PL chart constructed by an explicit shear.
Consequently its crossing with the actual affine seam is stable at a
fixed point under a sufficiently small ambient Lipschitz displacement.
Neither the chart nor the stability conclusion is an additional input.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.FoldCrossingStability

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def halfPlane (w u : E) : Set E := {z | ∃ a b : ℝ, 0 ≤ b ∧ a • w + b • u = z}

def foldCarrier (w u v : E) : Set E := halfPlane w u ∪ halfPlane w v

private theorem span_pair_finrank_two
    (ℓ : E →ₗ[ℝ] ℝ) {w u : E} (hw : w ≠ 0) (hwℓ : ℓ w = 0)
    (hu : ℓ u ≠ 0) : Module.finrank ℝ (Submodule.span ℝ ({w, u} : Set E)) = 2 := by
  classical
  let P := Submodule.span ℝ ({w, u} : Set E)
  let L := Submodule.span ℝ ({w} : Set E)
  have hwu : w ≠ u := fun h => hu (h ▸ hwℓ)
  have hLP : L ≤ P := Submodule.span_mono (by
    intro z hz
    exact Or.inl (show z = w from hz))
  have hLker : L ≤ LinearMap.ker ℓ := by
    apply Submodule.span_le.mpr
    intro y hy
    have hyw : y = w := hy
    rw [hyw]
    exact hwℓ
  have huP : u ∈ P := Submodule.subset_span (Or.inr rfl)
  have huL : u ∉ L := fun h => hu (hLker h)
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hLP (fun h => huL (h huP)))
  have hLrank : Module.finrank ℝ L = 1 := finrank_span_singleton hw
  rw [hLrank] at hlt
  have hle : Module.finrank ℝ P ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℝ) ({w, u} : Finset E)
    change Module.finrank ℝ (Submodule.span ℝ (↑({w, u} : Finset E) : Set E)) ≤
      ({w, u} : Finset E).card at h
    have hs : (↑({w, u} : Finset E) : Set E) = ({w, u} : Set E) := by
      ext z
      simp
    rw [hs] at h
    simpa [P, hwu] using h
  change Module.finrank ℝ P = 2
  omega

/-- This is the paid ray-straightening shear with its exact height
identity retained for the later perturbation argument. -/
private theorem exists_height_preserving_straightening
    (ℓ : E →ₗ[ℝ] ℝ) {u v : E} (hu : 0 < ℓ u) (hv : ℓ v < 0) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ h 0 = 0 ∧
      (∀ x, ℓ (h x) = ℓ x) ∧
      (∀ a b, ℓ a = 0 → h (a + b) = a + h b) ∧
      (∀ r : ℝ, 0 ≤ r → h (r • u) = r • u) ∧
      ∀ r : ℝ, 0 ≤ r → h (r • v) = (r * (ℓ v / ℓ u)) • u := by
  let d : E := (ℓ u)⁻¹ • u - (ℓ v)⁻¹ • v
  have hd : ℓ d = 0 := by
    dsimp only [d]
    rw [map_sub, map_smul, map_smul]
    change (ℓ u)⁻¹ * ℓ u - (ℓ v)⁻¹ * ℓ v = 0
    rw [inv_mul_cancel₀ hu.ne', inv_mul_cancel₀ hv.ne, sub_self]
  have hmin : IsPiecewiseAffineOn (fun r : ℝ => min r 0) univ :=
    (isPiecewiseAffineOn_id isOpen_univ).min
      (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ ℝ 0) isOpen_univ)
  have hf := isPLHomeomorphOn_shear ℓ hd hmin
  let h : E ≃ₜ E :=
    (Homeomorph.Set.univ E).symm.trans (hf.homeomorph.trans (Homeomorph.Set.univ E))
  refine ⟨h, hf, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 + min (ℓ 0) 0 • d = 0
    rw [map_zero, min_self, zero_smul, add_zero]
  · intro x
    change ℓ (x + min (ℓ x) 0 • d) = ℓ x
    rw [map_add, map_smul, hd, smul_zero, add_zero]
  · intro a b ha
    change a + b + min (ℓ (a + b)) 0 • d = a + (b + min (ℓ b) 0 • d)
    rw [map_add, ha, zero_add, add_assoc]
  · intro r hr
    change r • u + min (ℓ (r • u)) 0 • d = r • u
    rw [map_smul]
    change r • u + min (r * ℓ u) 0 • d = r • u
    rw [min_eq_right (mul_nonneg hr hu.le), zero_smul, add_zero]
  · intro r hr
    change r • v + min (ℓ (r • v)) 0 • d = (r * (ℓ v / ℓ u)) • u
    rw [map_smul]
    change r • v + min (r * ℓ v) 0 • d = (r * (ℓ v / ℓ u)) • u
    rw [min_eq_left (mul_nonpos_of_nonneg_of_nonpos hr hv.le)]
    dsimp only [d]
    simp only [smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hv.ne, mul_one, div_eq_mul_inv]
    abel

/-- An actual fold with opposite height signs is straightened
internally; its common line and original point are kept exact. -/
theorem exists_height_chart_of_fold
    (ℓ : E →L[ℝ] ℝ) {w u v : E} (hw : w ≠ 0) (hwℓ : ℓ w = 0)
    (hu : 0 < ℓ u) (hv : ℓ v < 0) (x : E) :
    ∃ H : E ≃ₜ E, IsPLHomeomorphOn H univ univ ∧ H 0 = x ∧
      (∀ z, ℓ (H z) = ℓ z + ℓ x) ∧
      H '' (Submodule.span ℝ ({w, u} : Set E) : Set E) =
        {z | z - x ∈ foldCarrier w u v} ∧
      Module.finrank ℝ (Submodule.span ℝ ({w, u} : Set E)) = 2 := by
  obtain ⟨h, hh, hh0, hheight, hadd, hpos, hneg⟩ :=
    exists_height_preserving_straightening ℓ.toLinearMap hu hv
  change (∀ z, ℓ (h z) = ℓ z) at hheight
  change (∀ a b, ℓ a = 0 → h (a + b) = a + h b) at hadd
  change (∀ r : ℝ, 0 ≤ r → h (r • v) = (r * (ℓ v / ℓ u)) • u) at hneg
  let P := Submodule.span ℝ ({w, u} : Set E)
  have hfold : h '' foldCarrier w u v = (P : Set E) := by
    apply Subset.antisymm
    · rintro y ⟨z, (⟨a, b, hb, rfl⟩ | ⟨a, b, hb, rfl⟩), rfl⟩
      · rw [hadd _ _ (by rw [map_smul, hwℓ, smul_zero]), hpos b hb]
        exact Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
      · rw [hadd _ _ (by rw [map_smul, hwℓ, smul_zero]), hneg b hb]
        exact Submodule.mem_span_pair.mpr ⟨a, b * (ℓ v / ℓ u), rfl⟩
    · intro y hy
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
      by_cases hb : 0 ≤ b
      · refine ⟨a • w + b • u, Or.inl ⟨a, b, hb, rfl⟩, ?_⟩
        rw [hadd _ _ (by rw [map_smul, hwℓ, smul_zero]), hpos b hb]
      · let r : ℝ := b * ℓ u / ℓ v
        have hr : 0 ≤ r := div_nonneg_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hu.le) hv.le
        refine ⟨a • w + r • v, Or.inr ⟨a, r, hr, rfl⟩, ?_⟩
        rw [hadd _ _ (by rw [map_smul, hwℓ, smul_zero]), hneg r hr]
        have he : r * (ℓ v / ℓ u) = b := by
          dsimp only [r]
          field_simp [hu.ne', hv.ne] <;> ring
        rw [he]
  have hinv : h.symm '' (P : Set E) = foldCarrier w u v := by
    rw [← hfold, image_image]
    simp only [h.symm_apply_apply, image_id']
  have ht := isPLHomeomorphOn_add_const x
  let tr : E ≃ₜ E :=
    (Homeomorph.Set.univ E).symm.trans (ht.homeomorph.trans (Homeomorph.Set.univ E))
  let H : E ≃ₜ E := h.symm.trans tr
  have hH : IsPLHomeomorphOn H univ univ := hh.homeomorph_symm.trans ht
  have hHapply (z : E) : H z = h.symm z + x := rfl
  have hsym0 : h.symm 0 = 0 := h.injective ((h.apply_symm_apply 0).trans hh0.symm)
  have hH0 : H 0 = x := by rw [hHapply, hsym0, zero_add]
  have hHheight (z : E) : ℓ (H z) = ℓ z + ℓ x := by
    have hi := hheight (h.symm z)
    rw [h.apply_symm_apply] at hi
    rw [hHapply, map_add, ← hi]
  have himage : H '' (P : Set E) = {z | z - x ∈ foldCarrier w u v} := by
    apply Subset.antisymm
    · rintro z ⟨y, hy, rfl⟩
      change H y - x ∈ foldCarrier w u v
      rw [hHapply, add_sub_cancel_right]
      exact hinv.subset ⟨y, hy, rfl⟩
    · intro z hz
      obtain ⟨y, hy, he⟩ := hinv.symm.subset hz
      refine ⟨y, hy, ?_⟩
      rw [hHapply, he, sub_add_cancel]
  exact ⟨H, hH, hH0, hHheight, himage, span_pair_finrank_two ℓ.toLinearMap hw hwℓ hu.ne'⟩

/-- This is the interface for the actual finite conical repair: two
half-planes with opposite seam-height signs and the common ray line.
The positive bound and all local charts are outputs of the proof. -/
theorem exists_stability_of_fold_germ
    (hdim : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ)
    {w u v x : E} (hw : w ≠ 0) (hwℓ : ℓ w = 0)
    (hu : 0 < ℓ u) (hv : ℓ v < 0) {S T : Set E}
    (hS : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y - x ∈ foldCarrier w u v)
    (hT : ∀ᶠ y in 𝓝 x, y ∈ T ↔ ℓ y = ℓ x) :
    ∃ η : ℝ, 0 < η ∧ ∀ (f : E → E) (k : NNReal),
      IsPLHomeomorphOn f univ univ → LipschitzWith k (fun y => f y - y) →
      (k : ℝ) < η → f x = x → HasPLCrossingAt (f '' S) T x := by
  obtain ⟨H, hH, hH0, hheight, hImage, hP⟩ :=
    exists_height_chart_of_fold ℓ hw hwℓ hu hv x
  have hHeight : ∀ᶠ y in 𝓝 0, ℓ (H y) = ℓ y + ℓ (H 0) := by
    rw [hH0]
    exact Filter.Eventually.of_forall hheight
  have hSource : ∀ᶠ y in 𝓝 (H 0),
      y ∈ S ↔ y ∈ H '' (Submodule.span ℝ ({w, u} : Set E) : Set E) := by
    rw [hH0, hImage]
    exact hS
  have hTarget : ∀ᶠ y in 𝓝 (H 0), y ∈ T ↔ ℓ y = ℓ (H 0) := by
    rw [hH0]
    exact hT
  have huP : u ∈ Submodule.span ℝ ({w, u} : Set E) := Submodule.subset_span (Or.inr rfl)
  obtain ⟨η, hη, hstable⟩ := FixedPointCrossingStability.exists_stability_of_height_preserving_chart
    H hH (Submodule.span ℝ ({w, u} : Set E)) hP hdim ℓ huP hu.ne' hHeight hSource hTarget
  refine ⟨η, hη, ?_⟩
  intro f k hf hLip hk hfix
  let fH : E ≃ₜ E :=
    (Homeomorph.Set.univ E).symm.trans (hf.homeomorph.trans (Homeomorph.Set.univ E))
  have hfix' : fH (H 0) = H 0 := by rw [hH0]; exact hfix
  have h := hstable fH k hf hLip hk hfix'
  rwa [hH0] at h

end RauzyN4.FoldCrossingStability
