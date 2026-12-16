import RauzyN4.SurfaceProperArcStripBasic
import RauzyN4.TwoStripBicollar
import RauzyN4.IntervalLocalEmbeddingExtension
import RauzyN4.ThreeBandIntervalInterpolation

/-!
The end arcs of actual surface strips can be matched after one
internally chosen positive shrinking.  The early strip is adjusted
inside itself by actual PL interval inverses and a relative rectangle
homeomorphism.  No compatibility of endpoint parameters is assumed.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceStripEndMatching

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

abbrev interval : Set ℝ := Icc (0 : ℝ) 1
abbrev width : Set ℝ := Icc (-1 : ℝ) 1
abbrev rectangle : Set (ℝ × ℝ) := interval ×ˢ width
private abbrev halfWidth : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2)

def endImage (G : ℝ × ℝ → E) (a : ℝ) : Set E :=
  (fun s : ℝ => G (a, s)) '' width

theorem end_product {W : Set E} {G : ℝ × ℝ → E}
    (hG : IsPLHomeomorphOn G rectangle W) {a : ℝ} (ha : a ∈ interval) :
    IsPLHomeomorphOn (fun s : ℝ => G (a, s)) width (endImage G a) := by
  have hp := isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const a (P := width)
  have hs := TwoStripMonodromy.swap_rectangle (-1) 1 a a
  rw [Icc_self] at hs
  have hpair := hp.trans hs
  have hsub : ({a} : Set ℝ) ×ˢ width ⊆ rectangle := by
    intro p hp
    exact ⟨(show p.1 = a from hp.1).symm ▸ ha, hp.2⟩
  have h := hpair.trans (hG.restrict
    ((isHPolytope_singleton a).isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  have he : G '' (({a} : Set ℝ) ×ˢ width) = endImage G a := by
    rw [← hpair.image_eq, image_image]
    rfl
  exact he ▸ h

theorem scale_width {ε : ℝ} (hε : 0 < ε) :
    IsPLHomeomorphOn (fun s : ℝ => ε * s) width (Icc (-ε) ε) := by
  have h := isPLHomeomorphOn_mul_add_Icc (m := ε) (c := 0)
    (a := -1) (b := 1) (a' := -ε) (b' := ε) hε (by ring) (by ring)
  exact h.congr (fun s _ => by change ε * s = ε * s + 0; rw [add_zero])

/-- An interior point of an actual end arc has an end-arc neighborhood
in the entire intrinsic surface boundary.  This follows from the
actual strip neighborhood and properness, without a circle chart. -/
theorem open_end_mem_nhdsWithin
    {P B W : Set E} {G : ℝ × ℝ → E}
    (hG : IsPLHomeomorphOn G rectangle W) (hBP : B ⊆ P)
    {a b : ℝ} (ha : a ∈ interval) (hb : b ∈ interval) (hab : a ≠ b)
    (hproper : ∀ p ∈ rectangle, G p ∈ B ↔ p.1 = a ∨ p.1 = b)
    (hW : W ∈ 𝓝[P] (G (a, 0))) :
    (fun s : ℝ => G (a, s)) '' Ioo (-1 : ℝ) 1 ∈ 𝓝[B] (G (a, 0)) := by
  have hz : (0 : ℝ) ∈ width := by norm_num
  have hm : (-1 : ℝ) ∈ width := by norm_num
  have hp : (1 : ℝ) ∈ width := by norm_num
  have hbClosed : IsClosed (endImage G b) :=
    ((isPLBall_Icc (by norm_num : (-1 : ℝ) < 1)).of_isPLHomeomorphOn
      (end_product hG hb)).isPolyhedron.isClosed
  let Bad : Set E := endImage G b ∪ {G (a, -1), G (a, 1)}
  have hBad : IsClosed Bad := hbClosed.union (isClosed_singleton.union isClosed_singleton)
  have hzBad : G (a, 0) ∉ Bad := by
    rintro (⟨s, hs, hse⟩ | hm' | hp')
    · have he := hG.bijOn.injOn ⟨hb, hs⟩ ⟨ha, hz⟩ hse
      exact hab (congrArg Prod.fst he).symm
    · have he := hG.bijOn.injOn ⟨ha, hz⟩ ⟨ha, hm⟩ hm'
      have hs := congrArg Prod.snd he
      norm_num at hs
    · have he := hG.bijOn.injOn ⟨ha, hz⟩ ⟨ha, hp⟩ hp'
      have hs := congrArg Prod.snd he
      norm_num at hs
  have hW' : W ∈ 𝓝[B] (G (a, 0)) := (nhdsWithin_mono _ hBP) hW
  have havoid : Badᶜ ∈ 𝓝[B] (G (a, 0)) :=
    mem_nhdsWithin_of_mem_nhds (hBad.isOpen_compl.mem_nhds hzBad)
  apply Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hW' havoid) self_mem_nhdsWithin)
  rintro y ⟨⟨hyW, hyBad⟩, hyB⟩
  obtain ⟨p, hpR, hpy⟩ := hG.bijOn.surjOn hyW
  have hpB : G p ∈ B := hpy.symm ▸ hyB
  rcases (hproper p hpR).mp hpB with hpa | hpb
  · have hpoint : G (a, p.2) = y :=
      (congrArg G (show (a, p.2) = p from Prod.ext hpa.symm rfl)).trans hpy
    have hpm : p.2 ≠ -1 := by
      intro he
      apply hyBad
      right
      left
      exact hpoint.symm.trans (congrArg (fun s => G (a, s)) he)
    have hpp : p.2 ≠ 1 := by
      intro he
      apply hyBad
      right
      right
      exact hpoint.symm.trans (congrArg (fun s => G (a, s)) he)
    exact ⟨p.2, ⟨lt_of_le_of_ne hpR.2.1 hpm.symm,
      lt_of_le_of_ne hpR.2.2 hpp⟩, hpoint⟩
  · exact (hyBad (Or.inl ⟨p.2, hpR.2,
      (congrArg G (show (b, p.2) = p from Prod.ext hpb.symm rfl)).trans hpy⟩)).elim

/-- Two actual end curves shrink simultaneously into their actual
prescribed relative neighborhoods. -/
theorem exists_common_small_width
    {S U₀ U₁ : Set E} {z₀ z₁ : E} {c₀ c₁ : ℝ → E}
    (hU₀ : U₀ ∈ 𝓝[S] z₀) (hU₁ : U₁ ∈ 𝓝[S] z₁)
    (hc₀ : IsPLHomeomorphOn c₀ width (c₀ '' width))
    (hc₁ : IsPLHomeomorphOn c₁ width (c₁ '' width))
    (hc₀S : MapsTo c₀ width S) (hc₁S : MapsTo c₁ width S)
    (hc₀0 : c₀ 0 = z₀) (hc₁0 : c₁ 0 = z₁) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      MapsTo c₀ (Icc (-ε) ε) U₀ ∧ MapsTo c₁ (Icc (-ε) ε) U₁ := by
  obtain ⟨O₀, hO₀, hz₀, hO₀U⟩ := mem_nhdsWithin.mp hU₀
  obtain ⟨O₁, hO₁, hz₁, hO₁U⟩ := mem_nhdsWithin.mp hU₁
  have hc₀at := hc₀.isPiecewiseAffineOn.continuousOn.continuousAt
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
  have hc₁at := hc₁.isPiecewiseAffineOn.continuousOn.continuousAt
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
  have hn₀ : c₀ ⁻¹' O₀ ∈ 𝓝 (0 : ℝ) :=
    hc₀at.preimage_mem_nhds (hc₀0.symm ▸ hO₀.mem_nhds hz₀)
  have hn₁ : c₁ ⁻¹' O₁ ∈ 𝓝 (0 : ℝ) :=
    hc₁at.preimage_mem_nhds (hc₁0.symm ▸ hO₁.mem_nhds hz₁)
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
  have hJ {s : ℝ} (hs : s ∈ Icc (-ε) ε) : s ∈ width := by
    constructor <;> linarith [hs.1, hs.2]
  exact ⟨ε, hε, hε1,
    fun s hs => hO₀U ⟨(hδsub (hball hs)).1, hc₀S (hJ hs)⟩,
    fun s hs => hO₁U ⟨(hδsub (hball hs)).2, hc₁S (hJ hs)⟩⟩

private theorem exists_end_reparameterization
    {A C : Set E} {η c : ℝ → E}
    (hη : IsPLHomeomorphOn η width A)
    (hc : IsPLHomeomorphOn c width C) (hc0 : c 0 = η 0)
    (hcη : MapsTo c width (η '' Ioo (-1 : ℝ) 1)) :
    ∃ u : ℝ → ℝ, IsPLHomeomorphOn u width width ∧
      u (-1) = -1 ∧ u 0 = 0 ∧ u 1 = 1 ∧ η '' (u '' halfWidth) = C := by
  have hC : IsPolyhedron C :=
    ((isPLBall_Icc (by norm_num : (-1 : ℝ) < 1)).of_isPLHomeomorphOn hc).isPolyhedron
  have hCA : C ⊆ A := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := hc.bijOn.surjOn hy
    obtain ⟨t, ht, hte⟩ := hcη hs
    exact hte ▸ hη.bijOn.mapsTo ⟨ht.1.le, ht.2.le⟩
  let w : ℝ → ℝ := Function.invFunOn η width ∘ c
  have hw' := hc.trans (hη.symm.restrict hC hCA)
  have hw : IsPLHomeomorphOn w width (w '' width) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      hw'.isPiecewiseAffineOn hw'.bijOn.injOn.bijOn_image
  have hw0 : w 0 = 0 := by
    change Function.invFunOn η width (c 0) = 0
    rw [hc0]
    exact hη.bijOn.invOn_invFunOn.1 (by norm_num)
  have hwin : MapsTo w width (Ioo (-1 : ℝ) 1) := by
    intro s hs
    obtain ⟨t, ht, hte⟩ := hcη hs
    change Function.invFunOn η width (c s) ∈ Ioo (-1 : ℝ) 1
    rw [← hte, hη.bijOn.invOn_invFunOn.1 ⟨ht.1.le, ht.2.le⟩]
    exact ht
  obtain ⟨u, hu, hum, hu0, hup, huH⟩ :=
    IntervalLocalEmbeddingExtension.exists_extension hw hw0 hwin
  refine ⟨u, hu, hum, hu0, hup, ?_⟩
  calc
    η '' (u '' halfWidth) = (η ∘ w) '' width := by
      rw [huH, image_image]
      rfl
    _ = c '' width := by
      apply EqOn.image_eq
      intro s hs
      exact hη.bijOn.invOn_invFunOn.2 (hCA (hc.bijOn.mapsTo hs))
    _ = C := hc.image_eq

/-- The actual strip is narrowed with exactly the two specified end
images.  The entire central arc stays pointwise fixed, and the strict
boundary condition follows from the actual rectangle reparameterization. -/
theorem exists_substrip_with_end_images
    {W B C₀ C₁ : Set E} {G : ℝ × ℝ → E} {c₀ c₁ : ℝ → E}
    (hG : IsPLHomeomorphOn G rectangle W)
    (hproper : ∀ p ∈ rectangle, G p ∈ B ↔ p.1 = 0 ∨ p.1 = 1)
    (hc₀ : IsPLHomeomorphOn c₀ width C₀) (hc₁ : IsPLHomeomorphOn c₁ width C₁)
    (hc₀0 : c₀ 0 = G (0, 0)) (hc₁0 : c₁ 0 = G (1, 0))
    (hc₀G : MapsTo c₀ width ((fun s : ℝ => G (0, s)) '' Ioo (-1 : ℝ) 1))
    (hc₁G : MapsTo c₁ width ((fun s : ℝ => G (1, s)) '' Ioo (-1 : ℝ) 1)) :
    ∃ (W' : Set E) (G' : ℝ × ℝ → E),
      IsPLHomeomorphOn G' rectangle W' ∧ W' ⊆ W ∧
      (∀ t ∈ interval, G' (t, 0) = G (t, 0)) ∧
      (∀ p ∈ rectangle, G' p ∈ B ↔ p.1 = 0 ∨ p.1 = 1) ∧
      endImage G' 0 = C₀ ∧ endImage G' 1 = C₁ := by
  obtain ⟨u, hu, hum, hu0, hup, huimage⟩ :=
    exists_end_reparameterization (end_product hG (by norm_num)) hc₀ hc₀0 hc₀G
  obtain ⟨v, hv, hvm, hv0, hvp, hvimage⟩ :=
    exists_end_reparameterization (end_product hG (by norm_num)) hc₁ hc₁0 hc₁G
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦc, -, -, -, -, hΦzero, hΦone⟩ :=
    ThreeBandIntervalInterpolation.exists_with_middle_fixed
      (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
      hu hv hum hu0 hup hvm hv0 hvp
  have hh : IsPLHomeomorphOn (fun s : ℝ => (1 / 2) * s) width halfWidth :=
    scale_width (by norm_num)
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) interval interval :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  let L : ℝ × ℝ → ℝ × ℝ := fun p => ((1 / 2) * p.2, p.1)
  have hL : IsPLHomeomorphOn L rectangle (halfWidth ×ˢ interval) :=
    (TwoStripMonodromy.swap_rectangle 0 1 (-1) 1).trans (hh.prodMap hid)
  have hHsub : halfWidth ×ˢ interval ⊆ width ×ˢ interval := by
    rintro p ⟨hp, ht⟩
    exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, ht⟩
  have hΦr := hΦ.restrict
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hHsub
  have hpiece := (hL.trans hΦr).trans
    ((TwoStripMonodromy.swap_rectangle (-1) 1 0 1).restrict
      ((isPLBall_two_prod (isPLBall_Icc (by norm_num : -(1 / 2 : ℝ) < 1 / 2))
        (isPLBall_Icc zero_lt_one)).of_isPLHomeomorphOn hΦr).isPolyhedron
      (image_subset_iff.mpr (hΦ.bijOn.mapsTo.mono_left hHsub)))
  let P : Set (ℝ × ℝ) := Prod.swap '' (Φ '' (halfWidth ×ˢ interval))
  have hPpoly : IsPolyhedron P :=
    ((isPLBall_two_prod (isPLBall_Icc zero_lt_one)
      (isPLBall_Icc (by norm_num : (-1 : ℝ) < 1))).of_isPLHomeomorphOn hpiece).isPolyhedron
  have hPsub : P ⊆ rectangle := by
    rintro p ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    have hq := hΦ.bijOn.mapsTo (hHsub hr)
    exact ⟨hq.2, hq.1⟩
  let W' : Set E := G '' P
  let G' : ℝ × ℝ → E := fun p => G (Prod.swap (Φ (L p)))
  have hG' : IsPLHomeomorphOn G' rectangle W' := hpiece.trans (hG.restrict hPpoly hPsub)
  have heval (t s : ℝ) : G' (t, s) = G (Prod.swap (Φ ((1 / 2) * s, t))) := rfl
  have hend (a : ℝ) (w : ℝ → ℝ)
      (hΦa : ∀ x ∈ width, Φ (x, a) = (w x, a)) :
      endImage G' a = (fun s : ℝ => G (a, s)) '' (w '' halfWidth) := by
    apply Subset.antisymm
    · rintro y ⟨s, hs, rfl⟩
      have hhalf := hh.bijOn.mapsTo hs
      have hhalfJ : (1 / 2 : ℝ) * s ∈ width :=
        ⟨by linarith [hhalf.1], by linarith [hhalf.2]⟩
      change G' (a, s) ∈ (fun r : ℝ => G (a, r)) '' (w '' halfWidth)
      rw [heval, hΦa _ hhalfJ]
      exact ⟨w ((1 / 2) * s), ⟨(1 / 2) * s, hhalf, rfl⟩, rfl⟩
    · rintro y ⟨r, ⟨s, hs, hws⟩, hGy⟩
      obtain ⟨t, ht, hts⟩ := hh.bijOn.surjOn hs
      have hsJ : s ∈ width := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨t, ht, ?_⟩
      change G' (a, t) = y
      change (1 / 2 : ℝ) * t = s at hts
      rw [heval, hts, hΦa s hsJ, hws]
      exact hGy
  refine ⟨W', G', hG', image_subset_iff.mpr (hG.bijOn.mapsTo.mono_left hPsub), ?_, ?_,
    (hend 0 u hΦ0).trans huimage, (hend 1 v hΦ1).trans hvimage⟩
  · intro t ht
    rw [heval, mul_zero, hΦc t ht]
    rfl
  · intro p hp
    have hLp : L p ∈ width ×ˢ interval := hHsub (hL.bijOn.mapsTo hp)
    have hq := hΦ.bijOn.mapsTo hLp
    have hmem : Prod.swap (Φ (L p)) ∈ rectangle := ⟨hq.2, hq.1⟩
    change G (Prod.swap (Φ (L p))) ∈ B ↔ _
    rw [hproper _ hmem]
    change ((Φ (L p)).2 = 0 ∨ (Φ (L p)).2 = 1) ↔ _
    rw [hΦzero _ hLp, hΦone _ hLp]

end RauzyN4.SurfaceStripEndMatching
