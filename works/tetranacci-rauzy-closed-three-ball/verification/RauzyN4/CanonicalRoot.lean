import RauzyN4.Algebra

/-! Exact identification of the canonical positive Tetranacci root. -/
noncomputable section
namespace RauzyN4

theorem reciprocal_positive_root_unique {x : ℝ} (hx : 0<x)
    (hr : reciprocalPolynomial x=0) : x=b := by
  dsimp [reciprocalPolynomial] at hr
  rcases lt_trichotomy x b with h|h|h
  · have h2 := pow_le_pow_left₀ hx.le h.le 2
    have h3 := pow_le_pow_left₀ hx.le h.le 3
    have h4 := pow_le_pow_left₀ hx.le h.le 4
    linarith [b_quartic]
  · exact h
  · have h2 := pow_le_pow_left₀ b_pos.le h.le 2
    have h3 := pow_le_pow_left₀ b_pos.le h.le 3
    have h4 := pow_le_pow_left₀ b_pos.le h.le 4
    linarith [b_quartic]

theorem beta_positive_root_unique {t : ℝ} (ht : 0<t)
    (hp : t^4-t^3-t^2-t-1=0) : t=beta := by
  have hn : t ≠ 0 := ne_of_gt ht
  have hi : reciprocalPolynomial t⁻¹=0 := by
    unfold reciprocalPolynomial
    field_simp [hn]
    nlinarith [hp]
  have he : t⁻¹=b := reciprocal_positive_root_unique (inv_pos.mpr ht) hi
  rw [beta_eq_inv,← he,inv_inv]

end RauzyN4
