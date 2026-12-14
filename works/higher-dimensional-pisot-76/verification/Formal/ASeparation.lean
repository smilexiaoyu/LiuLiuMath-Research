import AStars

/-! Quantitative separation of actual anchor differences. The two additional
subtractions in the Meyer difference-set test are included explicitly.
-/
noncomputable section
open Set
namespace Aperiodic76.Concrete

def StarBound (Bx By : ℝ) (x : P) : Prop :=
  ∃ zx zy : QR, x.re = eval alpha zx ∧ x.im = eval beta zy ∧
    |eval alphaStar zx| ≤ Bx ∧ |eval betaStar zy| ≤ By

theorem StarBound.sub {Bx By Cx Cy : ℝ} {x y : P}
    (hx : StarBound Bx By x) (hy : StarBound Cx Cy y) :
    StarBound (Bx + Cx) (By + Cy) (x - y) := by
  obtain ⟨zx, wx, hzx, hwx, hzsx, hwsx⟩ := hx
  obtain ⟨zy, wy, hzy, hwy, hzsy, hwsy⟩ := hy
  refine ⟨zx - zy, wx - wy, ?_, ?_, ?_, ?_⟩
  · simp [Complex.sub_re, hzx, hzy]
  · simp [Complex.sub_im, hwx, hwy]
  · rw [eval_sub]
    calc
      |eval alphaStar zx - eval alphaStar zy| ≤
          |eval alphaStar zx| + |eval alphaStar zy| := by
        simpa [sub_eq_add_neg] using abs_add_le (eval alphaStar zx) (-eval alphaStar zy)
      _ ≤ Bx + Cx := add_le_add hzsx hzsy
  · rw [eval_sub]
    calc
      |eval betaStar wx - eval betaStar wy| ≤
          |eval betaStar wx| + |eval betaStar wy| := by
        simpa [sub_eq_add_neg] using abs_add_le (eval betaStar wx) (-eval betaStar wy)
      _ ≤ By + Cy := add_le_add hwsx hwsy

theorem starBound_small_eq_zero {x : P} (hx : StarBound 48 16 x)
    (hnorm : ‖x‖ < 1 / 48) : x = 0 := by
  obtain ⟨z, w, hz, hw, hzs, hws⟩ := hx
  have hz0 : z = 0 := by
    by_contra hn
    have hs : |eval ((2 : ℤ) - alpha) z| ≤ 48 := by simpa [alphaStar] using hzs
    have hb := eval_abs_lower 2 alpha (by simpa using alpha_sq)
      alpha_irrational z hn 48 (by norm_num) hs
    have hp := Complex.abs_re_le_norm x
    rw [hz] at hp
    linarith
  have hw0 : w = 0 := by
    by_contra hn
    have hs : |eval ((1 : ℤ) - beta) w| ≤ 16 := by simpa [betaStar] using hws
    have hb := eval_abs_lower 1 beta (by simpa using beta_sq)
      beta_irrational w hn 16 (by norm_num) hs
    have hp := Complex.abs_im_le_norm x
    rw [hw] at hp
    linarith
  apply Complex.ext
  · simpa [hz0] using hz
  · simpa [hw0] using hw

theorem starBound_separated {x : P} (hx : StarBound 48 16 x) (hne : x ≠ 0) :
    1 / 48 ≤ ‖x‖ := by
  by_contra h
  exact hne (starBound_small_eq_zero hx (lt_of_not_ge h))

theorem starBound_small_eq_zero_24 {x : P} (hx : StarBound 24 8 x)
    (hnorm : ‖x‖ < 1 / 24) : x = 0 := by
  obtain ⟨z, w, hz, hw, hzs, hws⟩ := hx
  have hz0 : z = 0 := by
    by_contra hn
    have hs : |eval ((2 : ℤ) - alpha) z| ≤ 24 := by simpa [alphaStar] using hzs
    have hb := eval_abs_lower 2 alpha (by simpa using alpha_sq)
      alpha_irrational z hn 24 (by norm_num) hs
    have hp := Complex.abs_re_le_norm x
    rw [hz] at hp
    linarith
  have hw0 : w = 0 := by
    by_contra hn
    have hs : |eval ((1 : ℤ) - beta) w| ≤ 8 := by simpa [betaStar] using hws
    have hb := eval_abs_lower 1 beta (by simpa using beta_sq)
      beta_irrational w hn 8 (by norm_num) hs
    have hp := Complex.abs_im_le_norm x
    rw [hw] at hp
    linarith
  apply Complex.ext
  · simpa [hz0] using hz
  · simpa [hw0] using hw

def actualDifferences (T : Patch) : Set P :=
  {v | ∃ d ∈ T, ∃ e ∈ T, v = e.2 - d.2}

def actualDoubleDifferences (T : Patch) : Set P :=
  {v | ∃ x ∈ actualDifferences T, ∃ y ∈ actualDifferences T, v = x - y}

theorem actualDifferences_starBound (K : Label → Set P) {T : Patch}
    (hT : Legal (rule K) T) {x : P} (hx : x ∈ actualDifferences T) :
    StarBound 12 4 x := by
  obtain ⟨d, hd, e, he, rfl⟩ := hx
  exact legal_diff_star_coords K hT hd he

theorem actualDoubleDifferences_starBound (K : Label → Set P) {T : Patch}
    (hT : Legal (rule K) T) {x : P} (hx : x ∈ actualDoubleDifferences T) :
    StarBound 24 8 x := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hx
  have h := (actualDifferences_starBound K hT hu).sub
    (actualDifferences_starBound K hT hv)
  norm_num at h
  exact h

/-- The cross-displacement estimate used by the physical spectral bridge.
Here there is a single point of D-D, so the sharper 1/24 constant applies. -/
theorem actualDoubleDifferences_nonzero_separated (K : Label → Set P) {T : Patch}
    (hT : Legal (rule K) T) {x : P}
    (hx : x ∈ actualDoubleDifferences T) (hne : x ≠ 0) : 1 / 24 ≤ ‖x‖ := by
  by_contra h
  exact hne (starBound_small_eq_zero_24
    (actualDoubleDifferences_starBound K hT hx) (lt_of_not_ge h))

/-- The difference set itself is uniformly discrete, with the second
subtraction accounted for. Same-label return sets inherit this estimate. -/
theorem actualDoubleDifferences_separated (K : Label → Set P) {T : Patch}
    (hT : Legal (rule K) T) {x y : P}
    (hx : x ∈ actualDoubleDifferences T) (hy : y ∈ actualDoubleDifferences T)
    (hne : x ≠ y) : 1 / 48 ≤ ‖x - y‖ := by
  apply starBound_separated
  · have h := (actualDoubleDifferences_starBound K hT hx).sub
      (actualDoubleDifferences_starBound K hT hy)
    norm_num at h
    exact h
  · exact sub_ne_zero.mpr hne

#print axioms actualDoubleDifferences_separated
#print axioms actualDoubleDifferences_nonzero_separated

end Aperiodic76.Concrete
