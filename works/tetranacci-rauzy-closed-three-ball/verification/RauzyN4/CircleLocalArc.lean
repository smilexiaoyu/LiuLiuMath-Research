import RauzyN4.PinnedLoopCompatible

/-!
A specified point of an actual PL circle has an internally produced
PL interval chart, with the point exactly at its marked midpoint.
The open interval image is a neighborhood in the actual circle.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CircleLocalArc

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem exists_other_point {S : Set E} (hS : IsPLSphere 1 S)
    {z : E} (hz : z ∈ S) : ∃ q ∈ S, q ≠ z := by
  letI : Nontrivial loopCircle := by
    refine ⟨⟨ZMod.toAddCircle (0 : ZMod 2), ZMod.toAddCircle (1 : ZMod 2), ?_⟩⟩
    intro h
    exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (ZMod.toAddCircle_injective 2 h)
  obtain ⟨g, -, hgb⟩ := exists_loopCircle_param_of_isPLSphere_one hS
  obtain ⟨θ₀, -, hθ₀⟩ := hgb.surjOn hz
  obtain ⟨θ, hθ⟩ := exists_ne θ₀
  refine ⟨g θ, hgb.mapsTo (mem_univ θ), ?_⟩
  intro heq
  exact hθ (hgb.injOn (mem_univ θ) (mem_univ θ₀) (heq.trans hθ₀.symm))

private theorem exists_arc_with_point_interior {S : Set E}
    (hS : IsPLSphere 1 S) {z : E} (hz : z ∈ S) :
    ∃ (A B : Set E) (γ : ℝ → E),
      IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) A ∧
      A ∪ B = S ∧ IsClosed B ∧ A ∩ B = {γ 0, γ 1} ∧
      z ∈ A ∧ z ∉ B := by
  obtain ⟨q, hq, hqz⟩ := exists_other_point hS hz
  obtain ⟨A₀, B₀, α, β, hα, hβ, hα0, hα1, -, -, hcover₀, -⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hS hz hq hqz.symm
  let p := α (1 / 2)
  have hpA : p ∈ A₀ := hα.bijOn.mapsTo (by norm_num)
  have hp : p ∈ S := hcover₀.subset (Or.inl hpA)
  have hpz : p ≠ z := by
    intro heq
    have hh := hα.bijOn.injOn (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (by norm_num : (0 : ℝ) ∈ Icc 0 1) (heq.trans hα0.symm)
    norm_num at hh
  have hpq : p ≠ q := by
    intro heq
    have hh := hα.bijOn.injOn (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (by norm_num : (1 : ℝ) ∈ Icc 0 1) (heq.trans hα1.symm)
    norm_num at hh
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ0, hγ1, hδ0, hδ1, hcover, hmeet⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hS hp hq hpq
  have hznot : z ∉ A ∩ B := by
    intro hh
    rcases hmeet.subset hh with hz0 | hz1
    · exact hpz hz0.symm
    · exact hqz hz1.symm
  have hAcl : IsClosed A :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ).isPolyhedron.isClosed
  have hBcl : IsClosed B :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hδ).isPolyhedron.isClosed
  rcases hcover.symm.subset hz with hzA | hzB
  · exact ⟨A, B, γ, hγ, hcover, hBcl,
      by rw [hγ0, hγ1]; exact hmeet, hzA, fun hzB => hznot ⟨hzA, hzB⟩⟩
  · exact ⟨B, A, δ, hδ, (union_comm _ _).trans hcover, hAcl,
      by rw [hδ0, hδ1]; exact (inter_comm _ _).trans hmeet,
      hzB, fun hzA => hznot ⟨hzA, hzB⟩⟩

/-- The midpoint is the specified original point, rather than a
freely chosen point of the same circle. -/
theorem exists_actual_chart {S : Set E} (hS : IsPLSphere 1 S)
    {z : E} (hz : z ∈ S) :
    ∃ (A : Set E) (η : ℝ → E),
      IsPLHomeomorphOn η (Icc (-1 : ℝ) 1) A ∧ A ⊆ S ∧ η 0 = z ∧
      η '' Ioo (-1 : ℝ) 1 ∈ 𝓝[S] z := by
  obtain ⟨A, B, γ, hγ, hcover, hBcl, hmeet, hzA, hzB⟩ :=
    exists_arc_with_point_interior hS hz
  obtain ⟨s, hs, hγs⟩ := hγ.bijOn.surjOn hzA
  have hs0 : s ≠ 0 := by
    intro heq
    apply hzB
    have h0 := (hmeet.symm.subset (Or.inl rfl)).2
    rwa [← heq, hγs] at h0
  have hs1 : s ≠ 1 := by
    intro heq
    apply hzB
    have h1 := (hmeet.symm.subset (Or.inr rfl)).2
    rwa [← heq, hγs] at h1
  obtain ⟨u, hu, hu0, hu1, humid⟩ :=
    exists_isPLHomeomorphOn_Icc_fixing_endpoints
      (show (1 / 2 : ℝ) ∈ Ioo 0 1 from by norm_num)
      (show s ∈ Ioo (0 : ℝ) 1 from
        ⟨lt_of_le_of_ne hs.1 hs0.symm, lt_of_le_of_ne hs.2 hs1⟩)
  let v : ℝ → ℝ := fun t => (1 / 2 : ℝ) * t + 1 / 2
  have hv : IsPLHomeomorphOn v (Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    isPLHomeomorphOn_mul_add_Icc (m := 1 / 2) (c := 1 / 2)
      (a := -1) (b := 1) (a' := 0) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
  let η : ℝ → E := γ ∘ u ∘ v
  have hη : IsPLHomeomorphOn η (Icc (-1 : ℝ) 1) A := (hv.trans hu).trans hγ
  have hη0 : η 0 = z := by
    change γ (u ((1 / 2 : ℝ) * 0 + 1 / 2)) = z
    rw [mul_zero, zero_add, humid, hγs]
  have hηl : η (-1) = γ 0 := by
    change γ (u ((1 / 2 : ℝ) * -1 + 1 / 2)) = γ 0
    rw [show (1 / 2 : ℝ) * -1 + 1 / 2 = 0 by norm_num, hu0]
  have hηr : η 1 = γ 1 := by
    change γ (u ((1 / 2 : ℝ) * 1 + 1 / 2)) = γ 1
    rw [show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num, hu1]
  refine ⟨A, η, hη, fun _ hx => hcover.subset (Or.inl hx), hη0, ?_⟩
  refine mem_nhdsWithin.mpr ⟨Bᶜ, hBcl.isOpen_compl, hzB, ?_⟩
  intro x hx
  rw [hη.image_Ioo_eq_sdiff_endpoints (by norm_num), hηl, hηr]
  have hxA : x ∈ A := (hcover.symm.subset hx.2).resolve_right hx.1
  refine ⟨hxA, ?_⟩
  intro hxends
  exact hx.1 ((hmeet.symm.subset hxends).2)

end RauzyN4.CircleLocalArc
