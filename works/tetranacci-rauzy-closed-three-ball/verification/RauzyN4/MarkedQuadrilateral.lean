import RauzyN4.MarkedDiskRectangle

/-!
An actual PL disk with four specified boundary arcs admits a square
parameter preserving all four arc parameters pointwise.  The three
successive sides are first joined as actual PL arcs; no boundary
homeomorphism or rectangle chart is supplied by the caller.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MarkedQuadrilateral

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev I : Set ℝ := Icc (0 : ℝ) 1

/-- Join two actually embedded PL arcs at their only common endpoint,
retaining each full original parameter on its half of the result. -/
theorem exists_joined_arc
    {P Q : Set E} {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α I P) (hβ : IsPLHomeomorphOn β I Q)
    (hjoin : α 1 = β 0) (hmeet : P ∩ Q = {α 1}) :
    ∃ γ : ℝ → E, IsPLHomeomorphOn γ I (P ∪ Q) ∧
      (∀ t ∈ I, γ (t / 2) = α t) ∧
      ∀ t ∈ I, γ ((t + 1) / 2) = β t := by
  have hleftTime : IsPLHomeomorphOn (fun t : ℝ => 2 * t)
      (Icc (0 : ℝ) (1 / 2)) I := by
    simpa only [add_zero] using isPLHomeomorphOn_mul_add_Icc
      (m := 2) (c := 0) (a := 0) (b := 1 / 2) (a' := 0) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hrightTime : IsPLHomeomorphOn (fun t : ℝ => 2 * t - 1)
      (Icc (1 / 2 : ℝ) 1) I := by
    simpa only [sub_eq_add_neg] using isPLHomeomorphOn_mul_add_Icc
      (m := 2) (c := -1) (a := 1 / 2) (b := 1) (a' := 0) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
  let L : ℝ → E := fun t => α (2 * t)
  let R : ℝ → E := fun t => β (2 * t - 1)
  have hL : IsPLHomeomorphOn L (Icc (0 : ℝ) (1 / 2)) P := hleftTime.trans hα
  have hR : IsPLHomeomorphOn R (Icc (1 / 2 : ℝ) 1) Q := hrightTime.trans hβ
  have hLR : EqOn L R (Icc (0 : ℝ) (1 / 2) ∩ Icc (1 / 2 : ℝ) 1) := by
    intro t ht
    have he : t = 1 / 2 := le_antisymm ht.1.2 ht.2.1
    rw [he]
    change α (2 * (1 / 2)) = β (2 * (1 / 2) - 1)
    norm_num
    exact hjoin
  have hsurj : SurjOn L (Icc (0 : ℝ) (1 / 2) ∩ Icc (1 / 2 : ℝ) 1) (P ∩ Q) := by
    intro y hy
    have hy' : y = α 1 := hmeet.subset hy
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    change α (2 * (1 / 2)) = y
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact hy'.symm
  obtain ⟨γ, hγ, hγL, hγR⟩ := exists_isPLHomeomorphOn_union
    isHPolytope_Icc.isPolyhedron isHPolytope_Icc.isPolyhedron hL hR hLR hsurj
  rw [Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hγ
  refine ⟨γ, hγ, ?_, ?_⟩
  · intro t ht
    rw [hγL (show t / 2 ∈ Icc (0 : ℝ) (1 / 2) from
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    change α (2 * (t / 2)) = α t
    congr 1
    ring
  · intro t ht
    rw [hγR (show (t + 1) / 2 ∈ Icc (1 / 2 : ℝ) 1 from
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    change β (2 * ((t + 1) / 2) - 1) = β t
    congr 1
    ring

/-- The top edge is parameterized from its right corner to its left
corner; the other three edge parameters have their usual increasing
square coordinate.  All four given maps are preserved pointwise. -/
theorem exists_square_preserving_four_arcs
    {D L B R T : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    {ℓ b q t : ℝ → E}
    (hℓ : IsPLHomeomorphOn ℓ I L) (hb : IsPLHomeomorphOn b I B)
    (hq : IsPLHomeomorphOn q I R) (ht : IsPLHomeomorphOn t I T)
    (hc₀ : b 0 = ℓ 0) (hc₁ : b 1 = q 0)
    (hc₂ : q 1 = t 0) (hc₃ : t 1 = ℓ 1)
    (hLB : L ∩ B = {ℓ 0}) (hLR : Disjoint L R) (hLT : L ∩ T = {ℓ 1})
    (hBR : B ∩ R = {b 1}) (hBT : Disjoint B T) (hRT : R ∩ T = {q 1})
    (hboundary : r '' stdSimplexBoundary 2 = L ∪ ((B ∪ R) ∪ T)) :
    ∃ G : ℝ × ℝ → E, IsPLHomeomorphOn G spliceSquare D ∧
      (∀ u ∈ I, G (-1, 2 * u - 1) = ℓ u) ∧
      (∀ u ∈ I, G (2 * u - 1, -1) = b u) ∧
      (∀ u ∈ I, G (1, 2 * u - 1) = q u) ∧
      ∀ u ∈ I, G (1 - 2 * u, 1) = t u := by
  have hI0 : (0 : ℝ) ∈ I := by norm_num
  have hI1 : (1 : ℝ) ∈ I := by norm_num
  obtain ⟨β₀, hβ₀, hβ₀left, hβ₀right⟩ := exists_joined_arc hb hq hc₁ hBR
  have hβ₀0 : β₀ 0 = b 0 := by simpa only [zero_div] using hβ₀left 0 hI0
  have hβ₀1 : β₀ 1 = q 1 := by
    simpa only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using hβ₀right 1 hI1
  have hβ₀T : (B ∪ R) ∩ T = {β₀ 1} := by
    rw [hβ₀1, union_inter_distrib_right, hBT.inter_eq, hRT, empty_union]
  obtain ⟨β, hβ, hβleft, hβright⟩ := exists_joined_arc hβ₀ ht (hβ₀1.trans hc₂) hβ₀T
  have hβ0 : β 0 = b 0 := by
    have h := hβleft 0 hI0
    rw [zero_div, hβ₀0] at h
    exact h
  have hβ1 : β 1 = t 1 := by
    simpa only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using hβright 1 hI1
  have hLβ : L ∩ ((B ∪ R) ∪ T) = {β 0, β 1} := by
    rw [hβ0, hβ1, hc₀, hc₃, inter_union_distrib_left, inter_union_distrib_left,
      hLB, hLR.inter_eq, hLT, union_empty, singleton_union]
  have hα : IsPLHomeomorphOn ℓ I (ℓ '' I) := hℓ.image_eq.symm ▸ hℓ
  have hβ' : IsPLHomeomorphOn β I (β '' I) := hβ.image_eq.symm ▸ hβ
  have hmeet' : ℓ '' I ∩ β '' I = {β 0, β 1} := by rw [hℓ.image_eq, hβ.image_eq]; exact hLβ
  have hbd' : r '' stdSimplexBoundary 2 = ℓ '' I ∪ β '' I := by
    rw [hℓ.image_eq, hβ.image_eq]
    exact hboundary
  obtain ⟨G, hG, hGl, hGb, hGr, hGt⟩ := MarkedDiskRectangle.exists_marked_square
    hr hα hβ' (hc₀.symm.trans hβ0.symm) (hc₃.symm.trans hβ1.symm) hmeet' hbd'
    (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨G, hG, hGl, ?_, ?_, ?_⟩
  · intro u hu
    rw [hGb u hu]
    have hu' : u / 2 ∈ I := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [show (1 / 4 : ℝ) * u = (u / 2) / 2 by ring,
      hβleft (u / 2) hu', hβ₀left u hu]
  · intro u hu
    rw [hGr u hu]
    have hu' : (u + 1) / 2 ∈ I := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [show (1 / 2 - 1 / 4 : ℝ) * u + 1 / 4 = ((u + 1) / 2) / 2 by ring,
      hβleft ((u + 1) / 2) hu', hβ₀right u hu]
  · intro u hu
    rw [hGt u hu, show (1 - 1 / 2 : ℝ) * u + 1 / 2 = (u + 1) / 2 by ring,
      hβright u hu]

end RauzyN4.MarkedQuadrilateral
