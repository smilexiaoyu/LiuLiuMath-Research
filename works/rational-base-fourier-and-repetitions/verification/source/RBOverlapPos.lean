import RBShiftOverlap

namespace RationalBase.Base

theorem widthBound_lt_q (b : Base) : b.widthBound<(b.q:ℝ) := by
  have hh : (1:ℝ)≤(b.p:ℝ)-(b.q:ℝ) := by
    have h : b.q+1≤b.p := b.qltp
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (by omega : 1+b.q≤b.p))
  have hq : (0:ℝ)<b.q := Nat.cast_pos.mpr b.q_pos
  have he : (b.q:ℝ)≤(b.q:ℝ)*((b.p:ℝ)-(b.q:ℝ)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (le_of_lt hq)
  change ((b.q:ℝ)-1)/((b.p:ℝ)-(b.q:ℝ))<(b.q:ℝ)
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

end RationalBase.Base
