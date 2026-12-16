import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

/- A prescribed small translation on a compact core, supported in an open set.
This is stronger than the existing point move because it gives an exact
translation on the whole core. -/

open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingSupportedPointGerm

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Uses `exists_piecewiseAffine_lipschitz_cutoff` and
`isPLHomeomorphOn_id_add_of_lipschitz`. -/
theorem exists_supported_local_translation_on_compact
    {C U : Set E} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    {x : E} (hxC : x ∈ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, dist y x < δ →
      ∃ q : E ≃ₜ E,
        DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphOn q univ univ ∧
        EqOn q id Uᶜ ∧
        EqOn q (fun z => z + (y - x)) C ∧ q x = y := by
  classical
  obtain ⟨φ, k, hφpl, hφlip, _hφbounds, hφC, hφU⟩ :=
    exists_piecewiseAffine_lipschitz_cutoff hC hU hCU
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδ, fun y hy => ?_⟩
  let a : E := y - x
  have ha : ‖a‖ < δ := by
    simpa only [a, dist_eq_norm] using hy
  have hsmall : k * ‖a‖₊ < 1 := by
    change (k : ℝ) * ‖a‖ < 1
    by_cases hk : (k : ℝ) = 0
    · simp [hk]
    · have hkpos : 0 < (k : ℝ) := lt_of_le_of_ne k.coe_nonneg (Ne.symm hk)
      have hmul : (k : ℝ) * ‖a‖ < (k : ℝ) * δ :=
        mul_lt_mul_of_pos_left ha hkpos
      have hδeq : δ * ((k : ℝ) + 1) = 1 := by
        dsimp [δ]
        field_simp
      have hfrac : (k : ℝ) * δ < 1 := by
        nlinarith [hδeq, k.coe_nonneg]
      exact hmul.trans hfrac
  let f : E → E := fun z => φ z • a
  have hfpl : IsPiecewiseAffineOn f univ :=
    hφpl.affine_comp (LinearMap.toSpanSingleton ℝ E a).toAffineMap
  have hflip : LipschitzWith (k * ‖a‖₊) f := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change dist (φ u • a) (φ v • a) ≤
      (↑(k * ‖a‖₊) : ℝ) * dist u v
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
    calc
      ‖φ u - φ v‖ * ‖a‖ ≤ ((k : ℝ) * dist u v) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (hφlip.dist_le_mul u v) (norm_nonneg _)
      _ = (k : ℝ) * ‖a‖ * dist u v := by ring
  have hq0 : IsPLHomeomorphOn (fun z : E => z + f z) univ univ :=
    isPLHomeomorphOn_id_add_of_lipschitz hfpl hflip hsmall
  let q : E ≃ₜ E :=
    (Homeomorph.Set.univ E).symm.trans
      (hq0.homeomorph.trans (Homeomorph.Set.univ E))
  refine ⟨q, hq0, ?_, ?_, ?_⟩
  · intro z hz
    change z + φ z • a = z
    rw [hφU hz, zero_smul, add_zero]
  · intro z hz
    change z + φ z • a = z + (y - x)
    rw [hφC hz, one_smul]
  · change x + φ x • a = y
    rw [hφC hxC, one_smul]
    dsimp [a]
    abel

/-- Closed-ball specialization; `closedBall_subset_ball'` supplies the margin,
and the resulting δ is the cutoff/Lipschitz margin. -/
theorem exists_supported_ball_translation_germ
    {c x : E} {R ρ : ℝ} (hρ : 0 < ρ)
    (hcore : closedBall x ρ ⊆ ball c R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, dist y x < δ →
      ∃ q : E ≃ₜ E,
        DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphOn q univ univ ∧
        EqOn q id (ball c R)ᶜ ∧
        EqOn q (fun z => z + (y - x)) (closedBall x ρ) ∧ q x = y := by
  exact exists_supported_local_translation_on_compact
    (isCompact_closedBall x ρ) Metric.isOpen_ball hcore
    (mem_closedBall_self hρ.le)

theorem exists_supported_ball_translation_germ_of_margin
    {c x : E} {R ρ : ℝ} (hρ : 0 < ρ)
    (hmargin : ρ + dist x c < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, dist y x < δ →
      ∃ q : E ≃ₜ E,
        DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphOn q univ univ ∧
        EqOn q id (ball c R)ᶜ ∧
        EqOn q (fun z => z + (y - x)) (closedBall x ρ) ∧ q x = y := by
  exact exists_supported_ball_translation_germ hρ (closedBall_subset_ball' hmargin)

end
end RauzyN4.BingSupportedPointGerm

/- Sources (read-only): DifferentialGeometry/.../PiecewiseLinear/
GeneralPosition.lean:251-293 (`exists_piecewiseAffine_lipschitz_cutoff`) and
295-351 (`isPLHomeomorphOn_id_add_of_lipschitz`); the existing arbitrary point
move is AmbientPointMove.lean:41-102. -/
