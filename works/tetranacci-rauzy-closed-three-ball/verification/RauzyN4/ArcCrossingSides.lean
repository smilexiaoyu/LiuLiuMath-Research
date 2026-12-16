import RauzyN4.PinnedLoopCompatible

/-!
The two local sides of an actual once-crossing arc are obtained from
its original marked endpoints and an actual closed separation.  Coning
preserves both side limits.  At an affine plane germ these actual limits
force positive and negative height limits; no sign choice is an input.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ArcCrossingSides

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem connected_side
    {C D X Y F : Set E} (hC : IsPreconnected C) (hCD : C ⊆ D)
    (hX : IsClosed X) (hY : IsClosed Y) (hcover : D ⊆ X ∪ Y)
    (hmeet : D ∩ (X ∩ Y) = F) (hCF : Disjoint C F)
    {a : E} (haC : a ∈ C) (haX : a ∈ X) (haF : a ∉ F) : C ⊆ X := by
  have hinter : C ∩ (X ∩ Y) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hzC, hzXY⟩
    exact disjoint_left.mp hCF hzC (hmeet.subset ⟨hCD hzC, hzXY⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC X Y hX hY
      (hCD.trans hcover) hinter with hCX | hCY
  · exact hCX
  · exact (haF (hmeet.subset ⟨hCD haC, haX, hCY haC⟩)).elim

/-- A simple arc with exactly one actual intersection point passes
from the first original closed side to the second one. -/
theorem closure_both_sides_of_once_crossing
    {D X Y F A : Set E} {β : ℝ → E}
    (hβ : IsPLHomeomorphOn β (Icc (0 : ℝ) 1) A) (hAD : A ⊆ D)
    (hX : IsClosed X) (hY : IsClosed Y) (hcover : D ⊆ X ∪ Y)
    (hmeet : D ∩ (X ∩ Y) = F)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hAF : A ∩ F = {β s}) (h0 : β 0 ∈ X \ F) (h1 : β 1 ∈ Y \ F) :
    β s ∈ closure (A ∩ (X \ F)) ∧ β s ∈ closure (A ∩ (Y \ F)) := by
  have hbelow : Ico (0 : ℝ) s ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨ht.1, ht.2.le.trans hs.2.le⟩
  have habove : Ioc s (1 : ℝ) ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨hs.1.le.trans ht.1.le, ht.2⟩
  have hleftA : β '' Ico (0 : ℝ) s ⊆ A := (image_mono hbelow).trans hβ.image_eq.subset
  have hrightA : β '' Ioc s (1 : ℝ) ⊆ A := (image_mono habove).trans hβ.image_eq.subset
  have hleftF : Disjoint (β '' Ico (0 : ℝ) s) F := by
    apply disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ hzF
    have heq : β t = β s := hAF.subset ⟨hβ.bijOn.mapsTo (hbelow ht), hzF⟩
    exact ht.2.ne (hβ.bijOn.injOn (hbelow ht) (Ioo_subset_Icc_self hs) heq)
  have hrightF : Disjoint (β '' Ioc s (1 : ℝ)) F := by
    apply disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ hzF
    have heq : β t = β s := hAF.subset ⟨hβ.bijOn.mapsTo (habove ht), hzF⟩
    exact ht.1.ne' (hβ.bijOn.injOn (habove ht) (Ioo_subset_Icc_self hs) heq)
  have hleftX : β '' Ico (0 : ℝ) s ⊆ X := connected_side
    ((convex_Ico (0 : ℝ) s).isPreconnected.image β
      (hβ.isPiecewiseAffineOn.continuousOn.mono hbelow))
    (hleftA.trans hAD) hX hY hcover hmeet hleftF ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩ h0.1 h0.2
  have hrightY : β '' Ioc s (1 : ℝ) ⊆ Y := connected_side
    ((convex_Ioc s (1 : ℝ)).isPreconnected.image β
      (hβ.isPiecewiseAffineOn.continuousOn.mono habove))
    (hrightA.trans hAD) hY hX (hcover.trans (union_comm X Y).subset)
    (by rw [inter_comm Y X]; exact hmeet) hrightF
    ⟨1, ⟨hs.2, le_rfl⟩, rfl⟩ h1.1 h1.2
  have hleftclosure : s ∈ closure (Ico (0 : ℝ) s) := by
    rw [closure_Ico hs.1.ne]
    exact ⟨hs.1.le, le_rfl⟩
  have hrightclosure : s ∈ closure (Ioc s (1 : ℝ)) := by
    rw [closure_Ioc hs.2.ne]
    exact ⟨le_rfl, hs.2.le⟩
  constructor
  · apply closure_mono (show β '' Ico (0 : ℝ) s ⊆ A ∩ (X \ F) from
      fun z hz => ⟨hleftA hz, hleftX hz, disjoint_left.mp hleftF hz⟩)
    exact ((hβ.isPiecewiseAffineOn.continuousOn s (Ioo_subset_Icc_self hs)).mono
      hbelow).mem_closure_image hleftclosure
  · apply closure_mono (show β '' Ioc s (1 : ℝ) ⊆ A ∩ (Y \ F) from
      fun z hz => ⟨hrightA hz, hrightY hz, disjoint_left.mp hrightF hz⟩)
    exact ((hβ.isPiecewiseAffineOn.continuousOn s (Ioo_subset_Icc_self hs)).mono
      habove).mem_closure_image hrightclosure

/-- Radial injectivity of the actual link makes membership in each
coned side equivalent to membership of the original link point. -/
theorem radial_mem_cone_iff {p : E} {S B : Set E}
    (hrad : IsRadiallyInjective p S) (hp : p ∉ S) (hBS : B ⊆ S)
    {z : E} (hz : z ∈ S) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    p + s • (z - p) ∈ coneSet p B ↔ z ∈ B := by
  constructor
  · intro h
    rcases mem_coneSet_iff.mp h with heq | ⟨w, hw, t, ht, ht1, heq⟩
    · have hzero : s • (z - p) = 0 := add_left_cancel (heq.trans (add_zero p).symm)
      have hzp : z = p := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hs.ne')
      exact (hp (hzp ▸ hz)).elim
    · have hzw : z = w := hrad.eq_of_add_smul_eq hz (hBS hw) hs ht heq
      exact hzw.symm ▸ hw
  · intro hzB
    exact mem_coneSet_iff.mpr (Or.inr ⟨z, hzB, s, hs, hs1, rfl⟩)

/-- The side limits are genuine ambient closure statements after
coning, at every positive interior point of the crossing ray. -/
theorem cone_side_closure {p c : E} {S A X F : Set E}
    (hrad : IsRadiallyInjective p S) (hp : p ∉ S)
    (hAS : A ⊆ S) (hXS : X ⊆ S) (hFS : F ⊆ S)
    (hc : c ∈ closure (A ∩ (X \ F))) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    p + s • (c - p) ∈ closure (coneSet p A ∩ (coneSet p X \ coneSet p F)) := by
  let g : E → E := fun z => p + s • (z - p)
  have hg : Continuous g := continuous_const.add (continuous_const.smul
    (continuous_id.sub continuous_const))
  apply closure_mono (show g '' (A ∩ (X \ F)) ⊆
      coneSet p A ∩ (coneSet p X \ coneSet p F) from ?_)
  · exact mem_closure_image hg.continuousAt hc
  · rintro z ⟨w, ⟨hwA, hwX, hwF⟩, rfl⟩
    exact ⟨(radial_mem_cone_iff hrad hp hAS (hAS hwA) hs hs1).mpr hwA,
      (radial_mem_cone_iff hrad hp hXS (hAS hwA) hs hs1).mpr hwX,
      fun h => hwF ((radial_mem_cone_iff hrad hp hFS (hAS hwA) hs hs1).mp h)⟩

/-- Two original closed sides of an affine plane cannot both be
approached from the same open half-space.  This proves the actual
positive/negative fold signs used in the protected crossing chart. -/
theorem height_limits_of_closed_separation
    {C X Y F A : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    (hcover : C ⊆ X ∪ Y) (hmeet : C ∩ (X ∩ Y) = F)
    {z : E} (hC : C ∈ 𝓝 z) (ℓ : E →ᵃ[ℝ] ℝ)
    (hF : ∀ᶠ w in 𝓝 z, w ∈ F ↔ ℓ w = 0)
    (hleft : z ∈ closure (A ∩ (X \ F)))
    (hright : z ∈ closure (A ∩ (Y \ F))) :
    z ∈ closure (A ∩ {w | 0 < ℓ w}) ∧ z ∈ closure (A ∩ {w | ℓ w < 0}) := by
  have hpair : ∀ ε : ℝ, 0 < ε →
      ∃ a b : E, a ∈ A ∧ b ∈ A ∧ dist z a < ε ∧ dist z b < ε ∧
        ((0 < ℓ a ∧ ℓ b < 0) ∨ (ℓ a < 0 ∧ 0 < ℓ b)) := by
    intro ε hε
    have hnb : C ∩ {w | w ∈ F ↔ ℓ w = 0} ∩ Metric.ball z ε ∈ 𝓝 z :=
      Filter.inter_mem (Filter.inter_mem hC hF) (Metric.ball_mem_nhds z hε)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnb
    obtain ⟨a, ha, hza⟩ := Metric.mem_closure_iff.mp hleft δ hδ
    obtain ⟨b, hb, hzb⟩ := Metric.mem_closure_iff.mp hright δ hδ
    have haBall : a ∈ Metric.ball z δ := by rwa [Metric.mem_ball, dist_comm]
    have hbBall : b ∈ Metric.ball z δ := by rwa [Metric.mem_ball, dist_comm]
    have ha0 : ℓ a ≠ 0 := fun h => ha.2.2 ((hδsub haBall).1.2.mpr h)
    have hb0 : ℓ b ≠ 0 := fun h => hb.2.2 ((hδsub hbBall).1.2.mpr h)
    have hsball : segment ℝ a b ⊆ Metric.ball z δ := (convex_ball z δ).segment_subset haBall hbBall
    have hsC : segment ℝ a b ⊆ C := fun w hw => (hδsub (hsball hw)).1.1
    have hnoSame (T : Set E) (hT : Convex ℝ T)
        (hT0 : ∀ w ∈ T, ℓ w ≠ 0) (haT : a ∈ T) (hbT : b ∈ T) : False := by
      have hsF : Disjoint (segment ℝ a b) F := by
        apply disjoint_left.mpr
        intro w hw hwF
        exact hT0 w (hT.segment_subset haT hbT hw) ((hδsub (hsball hw)).1.2.mp hwF)
      have hsX := connected_side (convex_segment (𝕜 := ℝ) a b).isPreconnected hsC hX hY
        hcover hmeet hsF (left_mem_segment ℝ a b) ha.2.1 ha.2.2
      exact hb.2.2 (hmeet.subset ⟨hsC (right_mem_segment ℝ a b),
        hsX (right_mem_segment ℝ a b), hb.2.1⟩)
    have hop : (0 < ℓ a ∧ ℓ b < 0) ∨ (ℓ a < 0 ∧ 0 < ℓ b) := by
      rcases lt_or_gt_of_ne ha0 with han | hap
      · rcases lt_or_gt_of_ne hb0 with hbn | hbp
        · exact (hnoSame (ℓ ⁻¹' Iio 0) ((convex_Iio (0 : ℝ)).affine_preimage ℓ)
            (fun _ hw => hw.ne) han hbn).elim
        · exact Or.inr ⟨han, hbp⟩
      · rcases lt_or_gt_of_ne hb0 with hbn | hbp
        · exact Or.inl ⟨hap, hbn⟩
        · exact (hnoSame (ℓ ⁻¹' Ioi 0) ((convex_Ioi (0 : ℝ)).affine_preimage ℓ)
            (fun _ hw => hw.ne') hap hbp).elim
    exact ⟨a, b, ha.1, hb.1, by simpa only [Metric.mem_ball, dist_comm] using (hδsub haBall).2,
      by simpa only [Metric.mem_ball, dist_comm] using (hδsub hbBall).2, hop⟩
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a, b, ha, hb, hza, hzb, hop⟩ := hpair ε hε
    rcases hop with h | h
    · exact ⟨a, ⟨ha, h.1⟩, hza⟩
    · exact ⟨b, ⟨hb, h.2⟩, hzb⟩
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a, b, ha, hb, hza, hzb, hop⟩ := hpair ε hε
    rcases hop with h | h
    · exact ⟨b, ⟨hb, h.2⟩, hzb⟩
    · exact ⟨a, ⟨ha, h.1⟩, hza⟩

end RauzyN4.ArcCrossingSides
