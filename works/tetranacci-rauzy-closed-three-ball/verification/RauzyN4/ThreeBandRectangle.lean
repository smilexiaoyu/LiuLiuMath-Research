import RauzyN4.PinnedLoopCompatible

/-!
Three actual marked rectangles glue with their entire parameters
preserved.  The resulting rectangle retains the two specified
internal levels exactly, rather than only retaining its outer rim.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ThreeBandRectangle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect : Set (ℝ × ℝ) := J ×ˢ I

def edge (F : ℝ × ℝ → E) (u : ℝ) : Set E :=
  (fun s : ℝ => F (s, u)) '' J

/-- Join two actual rectangles and retain both complete maps under
one affine change of the longitudinal parameter. -/
theorem exists_joined_rectangles
    {P Q : Set E} {F G : ℝ × ℝ → E}
    (hF : IsPLHomeomorphOn F Rect P) (hG : IsPLHomeomorphOn G Rect Q)
    (hjoin : ∀ s ∈ J, F (s, 1) = G (s, 0))
    (hmeet : P ∩ Q = edge F 1)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ H : ℝ × ℝ → E, IsPLHomeomorphOn H Rect (P ∪ Q) ∧
      (∀ s ∈ J, ∀ u ∈ I, H (s, c * u) = F (s, u)) ∧
      ∀ s ∈ J, ∀ u ∈ I, H (s, c + (1 - c) * u) = G (s, u) := by
  let a : ℝ → ℝ := fun u => c * u
  let b : ℝ → ℝ := fun u => (1 - c) * u + c
  have ha : IsPLHomeomorphOn a I (Icc (0 : ℝ) c) := by
    simpa only [add_zero] using isPLHomeomorphOn_mul_add_Icc
      (m := c) (c := 0) (a := 0) (b := 1) (a' := 0) (b' := c)
      hc (by ring) (by ring)
  have hb : IsPLHomeomorphOn b I (Icc c 1) :=
    isPLHomeomorphOn_mul_add_Icc (m := 1 - c) (c := c)
      (a := 0) (b := 1) (a' := c) (b' := 1) (sub_pos.mpr hc1) (by ring) (by ring)
  let L : ℝ × ℝ → E := F ∘ Prod.map id (Function.invFunOn a I)
  let R : ℝ × ℝ → E := G ∘ Prod.map id (Function.invFunOn b I)
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) J J :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  have hL : IsPLHomeomorphOn L (J ×ˢ Icc (0 : ℝ) c) P :=
    (hid.prodMap ha.symm).trans hF
  have hR : IsPLHomeomorphOn R (J ×ˢ Icc c 1) Q :=
    (hid.prodMap hb.symm).trans hG
  have hLpoint (s u : ℝ) (hu : u ∈ I) : L (s, c * u) = F (s, u) := by
    change F (s, Function.invFunOn a I (a u)) = F (s, u)
    rw [ha.bijOn.invOn_invFunOn.1 hu]
  have hRpoint (s u : ℝ) (hu : u ∈ I) : R (s, c + (1 - c) * u) = G (s, u) := by
    change G (s, Function.invFunOn b I (c + (1 - c) * u)) = G (s, u)
    rw [show c + (1 - c) * u = b u by dsimp only [b]; ring,
      hb.bijOn.invOn_invFunOn.1 hu]
  have hLedge (s : ℝ) : L (s, c) = F (s, 1) := by
    simpa only [mul_one] using hLpoint s 1 (by norm_num)
  have hRedge (s : ℝ) : R (s, c) = G (s, 0) := by
    simpa only [mul_zero, add_zero] using hRpoint s 0 (by norm_num)
  have hagree : EqOn L R ((J ×ˢ Icc (0 : ℝ) c) ∩ (J ×ˢ Icc c 1)) := by
    rintro ⟨s, u⟩ ⟨hl, hr⟩
    have hu : u = c := le_antisymm hl.2.2 hr.2.1
    subst u
    exact (hLedge s).trans ((hjoin s hl.1).trans (hRedge s).symm)
  have hsurj : SurjOn L ((J ×ˢ Icc (0 : ℝ) c) ∩ (J ×ˢ Icc c 1)) (P ∩ Q) := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := hmeet.subset hx
    exact ⟨(s, c), ⟨⟨hs, hc.le, le_rfl⟩, hs, le_rfl, hc1.le⟩,
      (hLedge s).trans hsx⟩
  obtain ⟨H, hH, hHL, hHR⟩ := exists_isPLHomeomorphOn_union
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    hL hR hagree hsurj
  rw [← prod_union, Icc_union_Icc_eq_Icc hc.le hc1.le] at hH
  refine ⟨H, hH, ?_, ?_⟩
  · intro s hs u hu
    exact (hHL ⟨hs, ha.bijOn.mapsTo hu⟩).trans (hLpoint s u hu)
  · intro s hs u hu
    have hbmem : c + (1 - c) * u ∈ Icc c 1 := by
      rw [show c + (1 - c) * u = b u by dsimp only [b]; ring]
      exact hb.bijOn.mapsTo hu
    exact (hHR ⟨hs, hbmem⟩).trans (hRpoint s u hu)

/-- The two old seams remain literal levels `a` and `b`; each of
the three original face parameters is retained on its whole band. -/
theorem exists_three_marked_bands
    {P₀ P₁ P₂ : Set E} {F₀ F₁ F₂ : ℝ × ℝ → E}
    (hF₀ : IsPLHomeomorphOn F₀ Rect P₀)
    (hF₁ : IsPLHomeomorphOn F₁ Rect P₁)
    (hF₂ : IsPLHomeomorphOn F₂ Rect P₂)
    (hjoin₀ : ∀ s ∈ J, F₀ (s, 1) = F₁ (s, 0))
    (hjoin₁ : ∀ s ∈ J, F₁ (s, 1) = F₂ (s, 0))
    (hmeet₀ : P₀ ∩ P₁ = edge F₀ 1)
    (hmeet₁ : P₁ ∩ P₂ = edge F₁ 1) (hdis : Disjoint P₀ P₂)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ H : ℝ × ℝ → E, IsPLHomeomorphOn H Rect ((P₀ ∪ P₁) ∪ P₂) ∧
      (∀ s ∈ J, ∀ u ∈ I, H (s, a * u) = F₀ (s, u)) ∧
      (∀ s ∈ J, ∀ u ∈ I, H (s, a + (b - a) * u) = F₁ (s, u)) ∧
      ∀ s ∈ J, ∀ u ∈ I, H (s, b + (1 - b) * u) = F₂ (s, u) := by
  have hb0 : 0 < b := ha.trans hab
  have hab0 : 0 < a / b := div_pos ha hb0
  have hab1 : a / b < 1 := (div_lt_one hb0).mpr hab
  obtain ⟨G, hG, hG₀, hG₁⟩ := exists_joined_rectangles hF₀ hF₁ hjoin₀ hmeet₀ hab0 hab1
  have hGtop (s : ℝ) (hs : s ∈ J) : G (s, 1) = F₁ (s, 1) := by
    have hh := hG₁ s hs 1 (by norm_num)
    rw [show a / b + (1 - a / b) * 1 = (1 : ℝ) by ring] at hh
    exact hh
  have hGedge : edge G 1 = edge F₁ 1 :=
    (show EqOn (fun s => G (s, 1)) (fun s => F₁ (s, 1)) J from hGtop).image_eq
  have hmeet : (P₀ ∪ P₁) ∩ P₂ = edge G 1 := by
    rw [union_inter_distrib_right, hdis.inter_eq, empty_union, hmeet₁, hGedge]
  obtain ⟨H, hH, hHleft, hHright⟩ :=
    exists_joined_rectangles hG hF₂ (fun s hs => (hGtop s hs).trans (hjoin₁ s hs))
      hmeet hb0 hb
  refine ⟨H, hH, ?_, ?_, hHright⟩
  · intro s hs u hu
    have hu' : (a / b) * u ∈ I := by
      constructor
      · exact mul_nonneg hab0.le hu.1
      · exact (mul_le_mul_of_nonneg_left hu.2 hab0.le).trans (by linarith)
    have hfactor : b * ((a / b) * u) = a * u := by field_simp [hb0.ne'] <;> ring
    rw [← hfactor, hHleft s hs _ hu', hG₀ s hs u hu]
  · intro s hs u hu
    have hu' : a / b + (1 - a / b) * u ∈ I := by
      have hl : 0 ≤ (1 - a / b) * u := mul_nonneg (sub_nonneg.mpr hab1.le) hu.1
      have hh := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hab1.le)
      constructor <;> linarith
    have hfactor : b * (a / b + (1 - a / b) * u) = a + (b - a) * u := by
      field_simp [hb0.ne'] <;> ring
    rw [← hfactor, hHleft s hs _ hu', hG₁ s hs u hu]

end RauzyN4.ThreeBandRectangle
