import RauzyN4.TwoEndpointProtectedTransversality

/-!
The conical endpoint model need only agree with the actual disk and seam
near the endpoint.  This module chooses a shorter nontrivial segment,
puts its whole carrier in the common agreement neighbourhood, transports
the actual fold germs at every positive point, and retains the endpoint
intersection germ.  The caller does not supply a protecting neighbourhood.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.EndpointFoldLocalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "E3" => EuclideanSpace ℝ (Fin 3)
open TwoEndpointProtectedTransversality

theorem fold_germ_congr {S T S₀ T₀ : Set E3} {x : E3}
    (h : HasFoldGerm S₀ T₀ x)
    (hS : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ S₀)
    (hT : ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ T₀) : HasFoldGerm S T x := by
  obtain ⟨ℓ, w, u, v, hw, hwℓ, hu, hv, hS₀, hT₀⟩ := h
  refine ⟨ℓ, w, u, v, hw, hwℓ, hu, hv, ?_, ?_⟩
  · filter_upwards [hS, hS₀] with y hy hy₀
    exact hy.trans hy₀
  · filter_upwards [hT, hT₀] with y hy hy₀
    exact hy.trans hy₀

/-- A positive shortening of a segment has exactly the same endpoint
germ.  This follows from the actual affine parameter and the positive
distance to the opposite original endpoint. -/
theorem shortened_segment_germ {p c : E3} (hpc : p ≠ c)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᶠ z in 𝓝 p, z ∈ segment ℝ p c ↔
      z ∈ segment ℝ p (AffineMap.lineMap (k := ℝ) p c a) := by
  have hdist : 0 < dist p c := dist_pos.mpr hpc
  have hsub : segment ℝ p (AffineMap.lineMap (k := ℝ) p c a) ⊆ segment ℝ p c :=
    (convex_segment (𝕜 := ℝ) p c).segment_subset (left_mem_segment ℝ p c)
      (lineMap_mem_segment ℝ p c ⟨ha.le, ha1⟩)
  filter_upwards [Metric.ball_mem_nhds p (mul_pos ha hdist)] with z hz
  constructor
  · intro hzS
    obtain ⟨s, hs, rfl⟩ := (segment_eq_image_lineMap ℝ p c).subset hzS
    have hsa : s < a := by
      change dist (AffineMap.lineMap (k := ℝ) p c s) p < a * dist p c at hz
      rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hs.1] at hz
      by_contra hsa
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right
        (le_of_not_gt hsa) hdist.le)) hz
    apply (segment_eq_image_lineMap ℝ p (AffineMap.lineMap (k := ℝ) p c a)).symm.subset
    refine ⟨s / a, ⟨div_nonneg hs.1 ha.le, (div_le_one ha).mpr hsa.le⟩, ?_⟩
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ha.ne']
  · exact fun hz' => hsub hz'

/-- The actual endpoint fold model is localized internally to a whole
short segment.  The model hypothesis may be stated using the original
cone's parameter `t ∈ (0,1)`. -/
theorem exists_shortened_endpoint_fold_in_open
    {S T S₀ T₀ : Set E3} {p c : E3} (hpc : p ≠ c)
    (hS : ∀ᶠ z in 𝓝 p, z ∈ S ↔ z ∈ S₀)
    (hT : ∀ᶠ z in 𝓝 p, z ∈ T ↔ z ∈ T₀)
    (hinter : ∀ᶠ z in 𝓝 p, z ∈ S ∩ T ↔ z ∈ segment ℝ p c)
    (hmodel : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasFoldGerm S₀ T₀ (AffineMap.lineMap (k := ℝ) p c t))
    {V : Set E3} (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ c' : E3, p ≠ c' ∧ segment ℝ p c' ⊆ V ∧
      (∀ᶠ z in 𝓝 p, z ∈ S ∩ T ↔ z ∈ segment ℝ p c') ∧
      ∀ z ∈ segment ℝ p c', z ≠ p → z ≠ c' → HasFoldGerm S T z := by
  obtain ⟨U, hUsub, hUopen, hpU⟩ :=
    mem_nhds_iff.mp ((hS.and hT).and (hV.mem_nhds hpV))
  have hcont : Continuous (AffineMap.lineMap (k := ℝ) p c) :=
    (AffineMap.lineMap (k := ℝ) p c).continuous_of_finiteDimensional
  have hpre : (AffineMap.lineMap (k := ℝ) p c) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by
      rw [AffineMap.lineMap_apply_zero]
      exact hUopen.mem_nhds hpU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let a : ℝ := min (1 / 2) (δ / 2)
  have ha : 0 < a := lt_min (by norm_num) (half_pos hδ)
  have ha1 : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have haδ : a < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hline : ∀ t ∈ Icc (0 : ℝ) a, AffineMap.lineMap (k := ℝ) p c t ∈ U := by
    intro t ht
    apply hball
    change dist t 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt haδ
  let c' : E3 := AffineMap.lineMap (k := ℝ) p c a
  have hpc' : p ≠ c' := by
    intro he
    have hpar : (0 : ℝ) = a := (AffineMap.lineMap_injective ℝ hpc)
      ((AffineMap.lineMap_apply_zero p c).trans he)
    exact ha.ne' hpar.symm
  have hseg : segment ℝ p c' ⊆ U := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := (segment_eq_image_lineMap ℝ p c').subset hz
    change AffineMap.lineMap (k := ℝ) p (AffineMap.lineMap (k := ℝ) p c a) s ∈ U
    rw [AffineMap.lineMap_lineMap_right]
    exact hline (s * a) ⟨mul_nonneg hs.1 ha.le,
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2 ha.le⟩
  have hinter' : ∀ᶠ z in 𝓝 p, z ∈ S ∩ T ↔ z ∈ segment ℝ p c' := by
    filter_upwards [hinter, shortened_segment_germ hpc ha ha1.le] with z hz hshort
    exact hz.trans hshort
  refine ⟨c', hpc', fun z hz => (hUsub (hseg hz)).2, hinter', ?_⟩
  intro z hz hzp _
  have hzU := hseg hz
  have hS' : ∀ᶠ y in 𝓝 z, y ∈ S ↔ y ∈ S₀ := by
    filter_upwards [hUopen.mem_nhds hzU] with y hy
    exact (hUsub hy).1.1
  have hT' : ∀ᶠ y in 𝓝 z, y ∈ T ↔ y ∈ T₀ := by
    filter_upwards [hUopen.mem_nhds hzU] with y hy
    exact (hUsub hy).1.2
  obtain ⟨s, hs, rfl⟩ := (segment_eq_image_lineMap ℝ p c').subset hz
  have hspos : 0 < s := by
    rcases lt_or_eq_of_le hs.1 with h | h
    · exact h
    · exact (hzp (by rw [← h, AffineMap.lineMap_apply_zero])).elim
  have hsa : s * a ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hspos ha,
      (show s * a ≤ a by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2 ha.le).trans_lt ha1⟩
  have he : AffineMap.lineMap (k := ℝ) p c' s =
      AffineMap.lineMap (k := ℝ) p c (s * a) := by
    exact AffineMap.lineMap_lineMap_right p c a s
  have hm := hmodel (s * a) hsa
  rw [← he] at hm
  exact fold_germ_congr hm hS' hT'

/-- Unrestricted version of the same internally chosen short segment. -/
theorem exists_shortened_endpoint_fold
    {S T S₀ T₀ : Set E3} {p c : E3} (hpc : p ≠ c)
    (hS : ∀ᶠ z in 𝓝 p, z ∈ S ↔ z ∈ S₀)
    (hT : ∀ᶠ z in 𝓝 p, z ∈ T ↔ z ∈ T₀)
    (hinter : ∀ᶠ z in 𝓝 p, z ∈ S ∩ T ↔ z ∈ segment ℝ p c)
    (hmodel : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasFoldGerm S₀ T₀ (AffineMap.lineMap (k := ℝ) p c t)) :
    ∃ c' : E3, p ≠ c' ∧
      (∀ᶠ z in 𝓝 p, z ∈ S ∩ T ↔ z ∈ segment ℝ p c') ∧
      ∀ z ∈ segment ℝ p c', z ≠ p → z ≠ c' → HasFoldGerm S T z := by
  obtain ⟨c', hpc', -, hg, hm⟩ := exists_shortened_endpoint_fold_in_open
    hpc hS hT hinter hmodel isOpen_univ (mem_univ _)
  exact ⟨c', hpc', hg, hm⟩

end RauzyN4.EndpointFoldLocalization
