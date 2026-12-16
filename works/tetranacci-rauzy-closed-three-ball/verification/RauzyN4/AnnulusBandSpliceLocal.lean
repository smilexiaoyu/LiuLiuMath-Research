import RauzyN4.AnnulusBandSplice

/-!
The actual middle-band surgery preserves the two-sheet bound and local
injectivity when the removed double circle is an isolated branch of the
old double-value set.  At the seam this follows from deletion of every
double value in a whole neighborhood, rather than an assumed new chart.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusBandSplice

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

theorem splice_fiber_le_two (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (hcard : ∀ y, (univ ∩ H ⁻¹' {y}).encard ≤ 2) :
    ∀ y, (univ ∩ (spliceMap H a b φ hpair) ⁻¹' {y}).encard ≤ 2 := by
  intro y
  have hsub : spliceLift a b φ '' (univ ∩ (spliceMap H a b φ hpair) ⁻¹' {y}) ⊆
      univ ∩ H ⁻¹' {y} := by
    rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    exact (spliceMap_apply H a b φ hpair q).symm.trans hq
  have heq : (spliceLift a b φ '' (univ ∩ (spliceMap H a b φ hpair) ⁻¹' {y})).encard =
      (univ ∩ (spliceMap H a b φ hpair) ⁻¹' {y}).encard :=
    (spliceLift_injective a b φ ha hab hb).encard_image _
  rw [← heq]
  exact (encard_le_encard hsub).trans (hcard y)

private theorem continuousAt_spliceLift_of_lt (a b : I) (φ : S ≃ₜ S)
    (q : I × S) (hq : (q.1 : ℝ) < 1 / 2) : ContinuousAt (spliceLift a b φ) q := by
  have hn : ∀ᶠ r : I × S in 𝓝 q, (r.1 : ℝ) ≤ 1 / 2 := by
    filter_upwards [(isOpen_lt (continuous_subtype_val.comp continuous_fst)
      continuous_const).mem_nhds hq] with r hr
    exact hr.le
  have heq₁ : (fun r : I × S => ((spliceLift a b φ r).1 : ℝ)) =ᶠ[𝓝 q]
      (fun r => (a : ℝ) * (2 * (r.1 : ℝ))) := by
    filter_upwards [hn] with r hr
    simp only [spliceLift, dif_pos hr]
    rfl
  have heq₂ : (fun r : I × S => (spliceLift a b φ r).2) =ᶠ[𝓝 q]
      (fun r => φ.symm r.2) := by
    filter_upwards [hn] with r hr
    simp only [spliceLift, dif_pos hr]
  have hc₁ : ContinuousAt (fun r : I × S => ((spliceLift a b φ r).1 : ℝ)) q :=
    (continuousAt_congr heq₁).mpr (by fun_prop)
  have hc₂ : ContinuousAt (fun r : I × S => (spliceLift a b φ r).2) q :=
    (continuousAt_congr heq₂).mpr (φ.symm.continuous.continuousAt.comp continuousAt_snd)
  have hcI : ContinuousAt (fun r : I × S => (spliceLift a b φ r).1) q :=
    tendsto_subtype_rng.mpr hc₁
  exact hcI.prodMk hc₂

private theorem continuousAt_spliceLift_of_gt (a b : I) (φ : S ≃ₜ S)
    (q : I × S) (hq : (1 / 2 : ℝ) < q.1) : ContinuousAt (spliceLift a b φ) q := by
  have hn : ∀ᶠ r : I × S in 𝓝 q, ¬ (r.1 : ℝ) ≤ 1 / 2 := by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_subtype_val.comp continuous_fst)).mem_nhds hq] with r hr
    exact not_le.mpr hr
  have heq₁ : (fun r : I × S => ((spliceLift a b φ r).1 : ℝ)) =ᶠ[𝓝 q]
      (fun r => (b : ℝ) + (1 - (b : ℝ)) * (2 * (r.1 : ℝ) - 1)) := by
    filter_upwards [hn] with r hr
    simp only [spliceLift, dif_neg hr]
    rfl
  have heq₂ : (fun r : I × S => (spliceLift a b φ r).2) =ᶠ[𝓝 q]
      (fun r => r.2) := by
    filter_upwards [hn] with r hr
    simp only [spliceLift, dif_neg hr]
  have hc₁ : ContinuousAt (fun r : I × S => ((spliceLift a b φ r).1 : ℝ)) q :=
    (continuousAt_congr heq₁).mpr (by fun_prop)
  have hc₂ : ContinuousAt (fun r : I × S => (spliceLift a b φ r).2) q :=
    (continuousAt_congr heq₂).mpr continuousAt_snd
  have hcI : ContinuousAt (fun r : I × S => (spliceLift a b φ r).1) q :=
    tendsto_subtype_rng.mpr hc₁
  exact hcI.prodMk hc₂

/-- The explicit retained-source lift is continuous away from the seam. -/
theorem continuousAt_spliceLift_of_ne (a b : I) (φ : S ≃ₜ S)
    (q : I × S) (hq : (q.1 : ℝ) ≠ 1 / 2) : ContinuousAt (spliceLift a b φ) q := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · exact continuousAt_spliceLift_of_lt a b φ q hlt
  · exact continuousAt_spliceLift_of_gt a b φ q hgt

/-- Local injectivity is proved for the new map, including at the new
seam.  Closedness of the other old branches produces an open target
neighborhood with no new double values. -/
theorem splice_isLocallyInjective (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (hloc : IsLocallyInjective H)
    (hfiber : ∀ z, ∀ q : I × S, H q = H (b, z) →
      q = (a, φ.symm z) ∨ q = (b, z))
    (hrest : IsClosed (doublePointSet H univ \ Set.range (fun z => H (b, z)))) :
    IsLocallyInjective (spliceMap H a b φ hpair) := by
  intro q
  by_cases hq : (q.1 : ℝ) = 1 / 2
  · let V : Set X := (doublePointSet H univ \ Set.range (fun z => H (b, z)))ᶜ
    have hVo : IsOpen V := hrest.isOpen_compl
    have hnewV : ∀ y ∈ V, y ∉ doublePointSet (spliceMap H a b φ hpair) univ := by
      intro y hy hdouble
      exact hy (doublePointSet_splice_subset_sdiff_seam H a b φ hpair ha hab hb hfiber hdouble)
    have hqhalf : q.1 = (⟨1 / 2, by norm_num, by norm_num⟩ : I) := Subtype.ext hq
    have hqvalue : spliceMap H a b φ hpair q = H (b, q.2) := by
      rw [spliceMap_apply]
      have hqpair : q = ((⟨1 / 2, by norm_num, by norm_num⟩ : I), q.2) :=
        Prod.ext hqhalf rfl
      rw [hqpair]
      have hh := spliceLift_half a b φ q.2
      change spliceLift a b φ ((⟨1 / 2, by norm_num, by norm_num⟩ : I), q.2) =
        (a, φ.symm q.2) at hh
      rw [hh]
      exact hpair q.2
    have hqV : spliceMap H a b φ hpair q ∈ V := by
      rw [hqvalue]
      exact fun h => h.2 ⟨q.2, rfl⟩
    refine ⟨(spliceMap H a b φ hpair) ⁻¹' V,
      hVo.preimage (spliceMap H a b φ hpair).continuous, hqV, ?_⟩
    intro p hp r hr hpr
    by_contra hne
    exact hnewV _ hp ⟨p, mem_univ _, r, mem_univ _, hne, rfl, hpr.symm⟩
  · obtain ⟨V, hVo, hqV, hVinj⟩ := hloc (spliceLift a b φ q)
    have hpre : (spliceLift a b φ) ⁻¹' V ∈ 𝓝 q :=
      (continuousAt_spliceLift_of_ne a b φ q hq) (hVo.mem_nhds hqV)
    obtain ⟨U, hUV, hUo, hqU⟩ := mem_nhds_iff.mp hpre
    refine ⟨U, hUo, hqU, ?_⟩
    intro p hp r hr hpr
    apply spliceLift_injective a b φ ha hab hb
    apply hVinj (hUV hp) (hUV hr)
    exact (spliceMap_apply H a b φ hpair p).symm.trans
      (hpr.trans (spliceMap_apply H a b φ hpair r))

end RauzyN4.AnnulusBandSplice
