import RauzyN4.CircleLocalArc
import RauzyN4.IntervalLocalEmbeddingExtension
import RauzyN4.ThreeBandIntervalInterpolation

/-!
Two actual small end arcs about the same circle point are joined by
an actual PL rectangle in the circle cylinder.  A single internally
chosen width shrinks both original arcs.  The center section and all
three marked height bands are preserved.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MatchedCircleStrip

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev H : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2)
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J

private theorem scale_interval {ε : ℝ} (hε : 0 < ε) :
    IsPLHomeomorphOn (fun s : ℝ => ε * s) J (Icc (-ε) ε) := by
  have hh := isPLHomeomorphOn_mul_add_Icc (m := ε) (c := 0)
    (a := -1) (b := 1) (a' := -ε) (b' := ε) hε (by ring) (by ring)
  exact hh.congr (fun s _ => by change ε * s = ε * s + 0; rw [add_zero])

private theorem half_interval :
    IsPLHomeomorphOn (fun s : ℝ => (1 / 2) * s) J H := by
  have hh := isPLHomeomorphOn_mul_add_Icc (m := 1 / 2) (c := 0)
    (a := -1) (b := 1) (a' := -(1 / 2)) (b' := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  exact hh.congr (fun s _ => by change (1 / 2 : ℝ) * s = (1 / 2) * s + 0; rw [add_zero])

private theorem swap_rectangle :
    IsPLHomeomorphOn (Prod.swap : ℝ × ℝ → ℝ × ℝ) Rect (J ×ˢ I) := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap
      (isHPolytope_Icc.prod isHPolytope_Icc))
  refine ⟨fun _ hp => ⟨hp.2, hp.1⟩, ?_, ?_⟩
  · intro p _ q _ he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · intro p hp
    exact ⟨p.swap, ⟨hp.2, hp.1⟩, rfl⟩

private theorem exists_common_small_width
    {S : Set E} {z : E} {η c₀ c₁ : ℝ → E}
    (hηnhds : η '' Ioo (-1 : ℝ) 1 ∈ 𝓝[S] z)
    (hc₀ : IsPLHomeomorphOn c₀ J (c₀ '' J))
    (hc₁ : IsPLHomeomorphOn c₁ J (c₁ '' J))
    (hc₀S : MapsTo c₀ J S) (hc₁S : MapsTo c₁ J S)
    (hc₀0 : c₀ 0 = z) (hc₁0 : c₁ 0 = z) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      MapsTo c₀ (Icc (-ε) ε) (η '' Ioo (-1 : ℝ) 1) ∧
      MapsTo c₁ (Icc (-ε) ε) (η '' Ioo (-1 : ℝ) 1) := by
  obtain ⟨O, hO, hzO, hOη⟩ := mem_nhdsWithin.mp hηnhds
  have hc₀at : ContinuousAt c₀ 0 := hc₀.isPiecewiseAffineOn.continuousOn.continuousAt
    (Icc_mem_nhds (by norm_num) (by norm_num))
  have hc₁at : ContinuousAt c₁ 0 := hc₁.isPiecewiseAffineOn.continuousOn.continuousAt
    (Icc_mem_nhds (by norm_num) (by norm_num))
  have hn₀ : c₀ ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    hc₀at.preimage_mem_nhds (hc₀0.symm ▸ hO.mem_nhds hzO)
  have hn₁ : c₁ ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    hc₁at.preimage_mem_nhds (hc₁0.symm ▸ hO.mem_nhds hzO)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hn₀ hn₁)
  let ε : ℝ := min δ 1 / 2
  have hε : 0 < ε := half_pos (lt_min hδ zero_lt_one)
  have hεδ : ε < δ :=
    (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left δ 1)
  have hε1 : ε < 1 :=
    (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right δ 1)
  have hball {s : ℝ} (hs : s ∈ Icc (-ε) ε) : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hs).trans_lt hεδ
  have hJ {s : ℝ} (hs : s ∈ Icc (-ε) ε) : s ∈ J := by
    constructor <;> linarith [hs.1, hs.2]
  exact ⟨ε, hε, hε1,
    fun s hs => hOη ⟨(hδsub (hball hs)).1, hc₀S (hJ hs)⟩,
    fun s hs => hOη ⟨(hδsub (hball hs)).2, hc₁S (hJ hs)⟩⟩

private theorem exists_endpoint_extension
    {A : Set E} {η c : ℝ → E} {z : E}
    (hη : IsPLHomeomorphOn η J A) (hη0 : η 0 = z)
    (hc : IsPLHomeomorphOn c J (c '' J)) (hc0 : c 0 = z)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hcη : MapsTo c (Icc (-ε) ε) (η '' Ioo (-1 : ℝ) 1)) :
    ∃ u : ℝ → ℝ, IsPLHomeomorphOn u J J ∧
      u (-1) = -1 ∧ u 0 = 0 ∧ u 1 = 1 ∧
      η '' (u '' H) = c '' Icc (-ε) ε := by
  have hsmall : Icc (-ε) ε ⊆ J := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hcs := (scale_interval hε).trans
    (hc.restrict isHPolytope_Icc.isPolyhedron hsmall)
  have hTpoly : IsPolyhedron (c '' Icc (-ε) ε) :=
    ((isPLBall_Icc (show (-1 : ℝ) < 1 from by norm_num)).of_isPLHomeomorphOn hcs).isPolyhedron
  have hTA : c '' Icc (-ε) ε ⊆ A := by
    rintro y ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hte⟩ := hcη hs
    exact hte ▸ hη.bijOn.mapsTo ⟨ht.1.le, ht.2.le⟩
  let w : ℝ → ℝ := fun s => Function.invFunOn η J (c (ε * s))
  have hw' := hcs.trans (hη.symm.restrict hTpoly hTA)
  have hw : IsPLHomeomorphOn w J (w '' J) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      hw'.isPiecewiseAffineOn hw'.bijOn.injOn.bijOn_image
  have hw0 : w 0 = 0 := by
    change Function.invFunOn η J (c (ε * 0)) = 0
    rw [mul_zero, hc0, ← hη0]
    exact hη.bijOn.invOn_invFunOn.1 (by norm_num)
  have hwin : MapsTo w J (Ioo (-1 : ℝ) 1) := by
    intro s hs
    obtain ⟨t, ht, hte⟩ := hcη ((scale_interval hε).bijOn.mapsTo hs)
    change Function.invFunOn η J (c (ε * s)) ∈ Ioo (-1 : ℝ) 1
    rw [← hte, hη.bijOn.invOn_invFunOn.1 ⟨ht.1.le, ht.2.le⟩]
    exact ht
  obtain ⟨u, hu, hum, hu0, hup, huH⟩ :=
    IntervalLocalEmbeddingExtension.exists_extension hw hw0 hwin
  refine ⟨u, hu, hum, hu0, hup, ?_⟩
  calc
    η '' (u '' H) = (η ∘ w) '' J := by
      rw [huH, image_image]
      rfl
    _ = (fun s : ℝ => c (ε * s)) '' J := by
      apply EqOn.image_eq
      intro s hs
      exact hη.bijOn.invOn_invFunOn.2
        (hTA (mem_image_of_mem c ((scale_interval hε).bijOn.mapsTo hs)))
    _ = c '' Icc (-ε) ε := by
      change (c ∘ fun s : ℝ => ε * s) '' J = _
      rw [image_comp, (scale_interval hε).image_eq]

private theorem endpoint_image
    {η : ℝ → E} {Φ : ℝ × ℝ → ℝ × ℝ} {u : ℝ → ℝ} {a : ℝ}
    (hΦa : ∀ x ∈ J, Φ (x, a) = (u x, a))
    (B : ℝ × ℝ → E × ℝ)
    (hB : ∀ p, B p = Prod.map η id (Φ ((1 / 2) * p.2, p.1))) :
    (fun s : ℝ => B (a, s)) '' J = (η '' (u '' H)) ×ˢ {a} := by
  apply Subset.antisymm
  · rintro y ⟨s, hs, rfl⟩
    have hhalf := half_interval.bijOn.mapsTo hs
    have hhalfJ : (1 / 2 : ℝ) * s ∈ J := by
      constructor <;> linarith [hhalf.1, hhalf.2]
    change B (a, s) ∈ (η '' (u '' H)) ×ˢ {a}
    rw [hB, hΦa _ hhalfJ]
    exact ⟨⟨u ((1 / 2) * s), ⟨(1 / 2) * s, hhalf, rfl⟩, rfl⟩, rfl⟩
  · rintro y ⟨⟨r, ⟨q, hq, huq⟩, hηr⟩, hya⟩
    obtain ⟨s, hs, hsq⟩ := half_interval.bijOn.surjOn hq
    have hqJ : q ∈ J := by constructor <;> linarith [hq.1, hq.2]
    refine ⟨s, hs, ?_⟩
    change B (a, s) = y
    change (1 / 2 : ℝ) * s = q at hsq
    change y.2 = a at hya
    rw [hB, hsq, hΦa q hqJ, huq]
    exact Prod.ext hηr hya.symm

/-- The original two end arcs determine the output end images.
The only width is selected here from actual continuity at the common
point; no end chart or joining rectangle is an external input. -/
theorem exists_actual_matching_strip
    {S : Set E} (hS : IsPLSphere 1 S) {z : E} (hz : z ∈ S)
    {c₀ c₁ : ℝ → E}
    (hc₀ : IsPLHomeomorphOn c₀ J (c₀ '' J))
    (hc₁ : IsPLHomeomorphOn c₁ J (c₁ '' J))
    (hc₀S : MapsTo c₀ J S) (hc₁S : MapsTo c₁ J S)
    (hc₀0 : c₀ 0 = z) (hc₁0 : c₁ 0 = z)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ (ε : ℝ) (V : Set (E × ℝ)) (B : ℝ × ℝ → E × ℝ),
      0 < ε ∧ ε < 1 ∧ IsPLHomeomorphOn B Rect V ∧ V ⊆ S ×ˢ I ∧
      (∀ t ∈ I, B (t, 0) = (z, t)) ∧
      (fun s : ℝ => B (0, s)) '' J = (c₀ '' Icc (-ε) ε) ×ˢ {(0 : ℝ)} ∧
      (fun s : ℝ => B (1, s)) '' J = (c₁ '' Icc (-ε) ε) ×ˢ {(1 : ℝ)} ∧
      (∀ p ∈ Rect, (B p).2 ∈ Icc (0 : ℝ) a ↔ p.1 ∈ Icc (0 : ℝ) a) ∧
      (∀ p ∈ Rect, (B p).2 ∈ Icc a b ↔ p.1 ∈ Icc a b) ∧
      (∀ p ∈ Rect, (B p).2 ∈ Icc b 1 ↔ p.1 ∈ Icc b 1) ∧
      (∀ p ∈ Rect, (B p).2 = 0 ↔ p.1 = 0) ∧
      ∀ p ∈ Rect, (B p).2 = 1 ↔ p.1 = 1 := by
  obtain ⟨A, η, hη, hAS, hη0, hηnhds⟩ := CircleLocalArc.exists_actual_chart hS hz
  obtain ⟨ε, hε, hε1, hc₀η, hc₁η⟩ :=
    exists_common_small_width hηnhds hc₀ hc₁ hc₀S hc₁S hc₀0 hc₁0
  obtain ⟨u, hu, hum, hu0, hup, huimage⟩ :=
    exists_endpoint_extension hη hη0 hc₀ hc₀0 hε hε1 hc₀η
  obtain ⟨v, hv, hvm, hv0, hvp, hvimage⟩ :=
    exists_endpoint_extension hη hη0 hc₁ hc₁0 hε hε1 hc₁η
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦc, -, hΦlow, hΦmid, hΦhigh, hΦzero, hΦone⟩ :=
    ThreeBandIntervalInterpolation.exists_with_middle_fixed ha hab hb hu hv
      hum hu0 hup hvm hv0 hvp
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) I I :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  let L : ℝ × ℝ → ℝ × ℝ := fun p => ((1 / 2) * p.2, p.1)
  have hL : IsPLHomeomorphOn L Rect (H ×ˢ I) :=
    swap_rectangle.trans (half_interval.prodMap hid)
  have hHsub : H ×ˢ I ⊆ J ×ˢ I := by
    rintro p ⟨hp, ht⟩
    exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, ht⟩
  have hΦr := hΦ.restrict
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hHsub
  have hmidpoly : IsPolyhedron (Φ '' (H ×ˢ I)) :=
    ((isPLBall_two_prod
      (isPLBall_Icc (show -(1 / 2 : ℝ) < 1 / 2 from by norm_num))
      (isPLBall_Icc zero_lt_one)).of_isPLHomeomorphOn hΦr).isPolyhedron
  have hmidSub : Φ '' (H ×ˢ I) ⊆ J ×ˢ I :=
    image_subset_iff.mpr (hΦ.bijOn.mapsTo.mono_left hHsub)
  let B : ℝ × ℝ → E × ℝ := Prod.map η id ∘ Φ ∘ L
  let V : Set (E × ℝ) := Prod.map η id '' (Φ '' (H ×ˢ I))
  have hB : IsPLHomeomorphOn B Rect V :=
    (hL.trans hΦr).trans ((hη.prodMap hid).restrict hmidpoly hmidSub)
  have hV : V ⊆ S ×ˢ I := by
    rintro y ⟨p, hp, rfl⟩
    have hpJI := hmidSub hp
    exact ⟨hAS (hη.bijOn.mapsTo hpJI.1), hpJI.2⟩
  have hLeval (p : ℝ × ℝ) : B p = Prod.map η id (Φ ((1 / 2) * p.2, p.1)) := rfl
  have hLall (p : ℝ × ℝ) (hp : p ∈ Rect) : L p ∈ J ×ˢ I :=
    hHsub (hL.bijOn.mapsTo hp)
  refine ⟨ε, V, B, hε, hε1, hB, hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hLeval]
    change Prod.map η id (Φ ((1 / 2) * 0, t)) = (z, t)
    rw [mul_zero, hΦc t ht]
    exact Prod.ext hη0 rfl
  · rw [endpoint_image hΦ0 B hLeval, huimage]
  · rw [endpoint_image hΦ1 B hLeval, hvimage]
  · intro p hp
    exact hΦlow (L p) (hLall p hp)
  · intro p hp
    exact hΦmid (L p) (hLall p hp)
  · intro p hp
    exact hΦhigh (L p) (hLall p hp)
  · intro p hp
    exact hΦzero (L p) (hLall p hp)
  · intro p hp
    exact hΦone (L p) (hLall p hp)

end RauzyN4.MatchedCircleStrip
