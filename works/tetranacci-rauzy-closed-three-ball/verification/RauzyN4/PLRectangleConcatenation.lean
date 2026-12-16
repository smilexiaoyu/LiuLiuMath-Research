import RauzyN4.SurfaceStripEndMatching

/-!
Actual PL rectangles are concatenated along their whole matching edge.
The produced map retains both full parameter rectangles pointwise.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.SurfaceStripEndMatching

namespace RauzyN4.PLRectangleConcatenation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J

theorem exists_concat_with_parameters
    {P Q : Set E} {A B : ℝ × ℝ → E}
    (hA : IsPLHomeomorphOn A Rect P) (hB : IsPLHomeomorphOn B Rect Q)
    (hend : ∀ u ∈ J, A (1, u) = B (0, u))
    (hmeet : P ∩ Q = endImage A 1) :
    ∃ C : ℝ × ℝ → E, IsPLHomeomorphOn C Rect (P ∪ Q) ∧
      (∀ t ∈ I, ∀ u ∈ J, C (t / 2, u) = A (t, u)) ∧
      ∀ t ∈ I, ∀ u ∈ J, C ((t + 1) / 2, u) = B (t, u) := by
  have h₁ := isPLHomeomorphOn_mul_add_Icc (two_pos : (0 : ℝ) < 2)
    (show (2 : ℝ) * 0 + 0 = 0 by ring)
    (show (2 : ℝ) * (1 / 2) + 0 = 1 by ring)
  have h₂ := isPLHomeomorphOn_mul_add_Icc (two_pos : (0 : ℝ) < 2)
    (show (2 : ℝ) * (1 / 2) + -1 = 0 by ring)
    (show (2 : ℝ) * 1 + -1 = 1 by ring)
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) J J :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  have hF₁ := (h₁.prodMap hid).trans hA
  have hF₂ := (h₂.prodMap hid).trans hB
  have hinter : (Icc (0 : ℝ) (1 / 2) ×ˢ J) ∩
      (Icc (1 / 2 : ℝ) 1 ×ˢ J) = ({(1 / 2 : ℝ)} ×ˢ J) := by
    ext p
    simp only [mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, hu⟩, ⟨h2, _⟩, _⟩
      exact ⟨le_antisymm h1 h2, hu⟩
    · rintro ⟨ht, hu⟩
      rw [ht]
      exact ⟨⟨by norm_num, hu⟩, by norm_num, hu⟩
  obtain ⟨C, hC, hCL, hCR⟩ := exists_isPLHomeomorphOn_union
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    hF₁ hF₂ (by
      rw [hinter]
      rintro ⟨t, u⟩ ⟨ht, hu⟩
      change A (2 * t + 0, u) = B (2 * t + -1, u)
      have ht' : t = (1 / 2 : ℝ) := ht
      rw [ht', show (2 : ℝ) * (1 / 2) + 0 = 1 by ring,
        show (2 : ℝ) * (1 / 2) + -1 = 0 by ring]
      exact hend u hu)
    (by
      rw [hinter, hmeet]
      rintro y ⟨u, hu, hue⟩
      refine ⟨(1 / 2, u), ⟨rfl, hu⟩, ?_⟩
      change A (2 * (1 / 2) + 0, u) = y
      rw [show (2 : ℝ) * (1 / 2) + 0 = 1 by ring]
      exact hue)
  rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hC
  refine ⟨C, hC, ?_, ?_⟩
  · intro t ht u hu
    rw [hCL (show (t / 2, u) ∈ Icc (0 : ℝ) (1 / 2) ×ˢ J from
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hu⟩)]
    change A (2 * (t / 2) + 0, u) = A (t, u)
    rw [show 2 * (t / 2) + 0 = t by ring]
  · intro t ht u hu
    rw [hCR (show ((t + 1) / 2, u) ∈ Icc (1 / 2 : ℝ) 1 ×ˢ J from
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hu⟩)]
    change B (2 * ((t + 1) / 2) + -1, u) = B (t, u)
    rw [show 2 * ((t + 1) / 2) + -1 = t by ring]

theorem eqOn_of_three_pieces {F : Type*} {f g : ℝ → F}
    (h0 : ∀ t ∈ I, f (t / 4) = g (t / 4))
    (h1 : ∀ t ∈ I, f ((t + 1) / 4) = g ((t + 1) / 4))
    (h2 : ∀ t ∈ I, f ((t + 1) / 2) = g ((t + 1) / 2)) : EqOn f g I := by
  intro t ht
  by_cases ht0 : t ≤ 1 / 4
  · have h := h0 (4 * t) ⟨by linarith [ht.1], by linarith⟩
    rwa [show 4 * t / 4 = t by ring] at h
  · by_cases ht1 : t ≤ 1 / 2
    · have h := h1 (4 * t - 1) ⟨by linarith, by linarith⟩
      rwa [show (4 * t - 1 + 1) / 4 = t by ring] at h
    · have h := h2 (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
      rwa [show (2 * t - 1 + 1) / 2 = t by ring] at h

end RauzyN4.PLRectangleConcatenation
