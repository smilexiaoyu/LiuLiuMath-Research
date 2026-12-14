import AConcrete
import AArithmetic

/-! The two contracting embeddings bound every actual substitution path.
Legality then bounds every pair of actual anchors in every legal full tiling.
The conclusion about periods uses the actual translation action on those tiles.
-/
noncomputable section
open Set
namespace Aperiodic76.Concrete

theorem hDigit_coords {i : Fin 2} {h : Fin 2 × QR}
    (hh : h ∈ hDigits i) :
    ∃ b : ℤ, h.2 = (0, b) ∧ 0 ≤ b ∧ b ≤ 2 := by
  fin_cases i
  · simp [hDigits] at hh
    rcases hh with rfl | rfl | rfl <;> norm_num
  · simp [hDigits] at hh
    subst h
    norm_num

theorem vDigit_coords {j : Fin 2} {v : Fin 2 × (ℝ × ℤ)}
    (hv : v ∈ vDigits j) :
    ∃ b : ℤ, v.2.1 = eval beta (0, b) ∧
      0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ 1 := by
  fin_cases j
  · simp [vDigits] at hv
    rcases hv with rfl | rfl
    · exact ⟨0, by simp [eval], by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by simp [eval], by norm_num, by norm_num, by norm_num, by norm_num⟩
  · simp [vDigits] at hv
    subst v
    exact ⟨0, by simp [eval], by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem digit_star_coords {i : Label} {e : Tile} (he : e ∈ digits i) :
    ∃ zx zy : QR,
      e.2.re = eval alpha zx ∧ e.2.im = eval beta zy ∧
      |eval alphaStar zx| ≤ 3 ∧ |eval betaStar zy| ≤ 2 / 3 := by
  obtain ⟨h, hh, v, hv, rfl⟩ := mem_digits.mp he
  obtain ⟨b, hb, hb0, hb2⟩ := hDigit_coords hh
  obtain ⟨d, hd, hd0, hd1, hc0, hc1⟩ := vDigit_coords hv
  refine ⟨(v.2.2, 2 * b), (0, d), ?_, ?_, ?_, ?_⟩
  · simp [digitMap, hb, eval]
    ring
  · exact hd
  · have hbr0 : (0 : ℝ) ≤ b := by exact_mod_cast hb0
    have hbr2 : (b : ℝ) ≤ 2 := by exact_mod_cast hb2
    have hcr0 : (0 : ℝ) ≤ v.2.2 := by exact_mod_cast hc0
    have hcr1 : (v.2.2 : ℝ) ≤ 1 := by exact_mod_cast hc1
    have hbc : |((2 * b : ℤ) : ℝ)| ≤ 4 := by
      rw [abs_of_nonneg (by push_cast; positivity)]
      push_cast
      linarith
    calc
      |eval alphaStar (v.2.2, 2 * b)| ≤
          |(v.2.2 : ℝ)| + |((2 * b : ℤ) : ℝ)| * |alphaStar| := by
        simpa [eval, abs_mul] using
          abs_add_le (v.2.2 : ℝ) (((2 * b : ℤ) : ℝ) * alphaStar)
      _ ≤ 1 + 4 * (1 / 2 : ℝ) := add_le_add
        (by rwa [abs_of_nonneg hcr0])
        (mul_le_mul hbc (le_of_lt abs_alphaStar_lt_half)
          (abs_nonneg alphaStar) (by norm_num))
      _ = 3 := by norm_num
  · have hdr0 : (0 : ℝ) ≤ d := by exact_mod_cast hd0
    have hdr1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
    calc
      |eval betaStar (0, d)| = |(d : ℝ)| * |betaStar| := by simp [eval, abs_mul]
      _ ≤ 1 * (2 / 3 : ℝ) := mul_le_mul
        (by rwa [abs_of_nonneg hdr0])
        (le_of_lt abs_betaStar_lt_two_thirds)
        (abs_nonneg betaStar) (by norm_num)
      _ = 2 / 3 := by ring

theorem path_star_coords (K : Label → Set P) {m : Label} {n : ℕ}
    {i : Label} {x : P} (h : Path (rule K) m n i x) :
    ∃ zx zy : QR,
      x.re = eval alpha zx ∧ x.im = eval beta zy ∧
      |eval alphaStar zx| ≤ 6 ∧ |eval betaStar zy| ≤ 2 := by
  induction h with
  | root => exact ⟨0, 0, by simp, by simp, by simp, by simp⟩
  | @next n i x e h he ih =>
    obtain ⟨zx, zy, hx, hy, hxs, hys⟩ := ih
    obtain ⟨dx, dy, hex, hey, hesx, hesy⟩ := digit_star_coords he
    refine ⟨step 2 zx + dx, step 1 zy + dy, ?_, ?_, ?_, ?_⟩
    · rw [child_re, hx, hex, eval_add, eval_step 2 alpha (by simpa using alpha_sq)]
    · rw [child_im, hy, hey, eval_add, eval_step 1 beta (by simpa using beta_sq)]
    · calc
        |eval alphaStar (step 2 zx + dx)| =
            |alphaStar * eval alphaStar zx + eval alphaStar dx| := by
              rw [eval_add, eval_step 2 alphaStar (by simpa using alphaStar_sq)]
        _ ≤ |alphaStar| * |eval alphaStar zx| + |eval alphaStar dx| := by
          simpa [abs_mul] using abs_add_le (alphaStar * eval alphaStar zx)
            (eval alphaStar dx)
        _ ≤ (1 / 2 : ℝ) * 6 + 3 := add_le_add
          (mul_le_mul (le_of_lt abs_alphaStar_lt_half) hxs
            (abs_nonneg _) (by norm_num)) hesx
        _ = 6 := by norm_num
    · calc
        |eval betaStar (step 1 zy + dy)| =
            |betaStar * eval betaStar zy + eval betaStar dy| := by
              rw [eval_add, eval_step 1 betaStar (by simpa using betaStar_sq)]
        _ ≤ |betaStar| * |eval betaStar zy| + |eval betaStar dy| := by
          simpa [abs_mul] using abs_add_le (betaStar * eval betaStar zy)
            (eval betaStar dy)
        _ ≤ (2 / 3 : ℝ) * 2 + 2 / 3 := add_le_add
          (mul_le_mul (le_of_lt abs_betaStar_lt_two_thirds) hys
            (abs_nonneg _) (by norm_num)) hesy
        _ = 2 := by norm_num

theorem legal_diff_star_coords (K : Label → Set P) {T : Patch}
    (hT : Legal (rule K) T) {d e : Tile} (hd : d ∈ T) (he : e ∈ T) :
    ∃ zx zy : QR,
      (e.2 - d.2).re = eval alpha zx ∧ (e.2 - d.2).im = eval beta zy ∧
      |eval alphaStar zx| ≤ 12 ∧ |eval betaStar zy| ≤ 4 := by
  let F : Patch := {d, e}
  have hF : F.Finite := by simp [F]
  have hFT : F ⊆ T := by
    intro a ha
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> assumption
  obtain ⟨m, n, t, ho⟩ := hT.language F hF hFT
  obtain ⟨zd, wd, hdx, hdy, hdsx, hdsy⟩ :=
    path_star_coords K (ho d (by simp [F]))
  obtain ⟨ze, we, hex, hey, hesx, hesy⟩ :=
    path_star_coords K (ho e (by simp [F]))
  refine ⟨ze - zd, we - wd, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.sub_re] at hdx hex ⊢
    rw [eval_sub]
    linarith
  · simp only [Complex.sub_im] at hdy hey ⊢
    rw [eval_sub]
    linarith
  · rw [eval_sub]
    calc
      |eval alphaStar ze - eval alphaStar zd| ≤
          |eval alphaStar ze| + |eval alphaStar zd| := by
            simpa [sub_eq_add_neg] using abs_add_le (eval alphaStar ze)
              (-eval alphaStar zd)
      _ ≤ 12 := by linarith
  · rw [eval_sub]
    calc
      |eval betaStar we - eval betaStar wd| ≤
          |eval betaStar we| + |eval betaStar wd| := by
            simpa [sub_eq_add_neg] using abs_add_le (eval betaStar we)
              (-eval betaStar wd)
      _ ≤ 4 := by linarith

theorem concrete_flc (K : Label → Set P) : FLC (rule K) := by
  intro T hT R
  let X : Set QR := {z | |eval alpha z| ≤ R ∧ |eval alphaStar z| ≤ 12}
  let Y : Set QR := {z | |eval beta z| ≤ R ∧ |eval betaStar z| ≤ 4}
  have hX : X.Finite := bounded_eval_coordinates_finite alpha alphaStar R 12 (by
    dsimp [alphaStar]
    linarith [two_lt_alpha])
  have hY : Y.Finite := bounded_eval_coordinates_finite beta betaStar R 4 (by
    dsimp [betaStar]
    linarith [one_lt_beta])
  apply ((hX.prod hY).image (fun q : QR × QR => point (eval alpha q.1)
    (eval beta q.2))).subset
  rintro x ⟨hx, d, hd, e, he, rfl⟩
  obtain ⟨z, w, hz, hw, hzs, hws⟩ := legal_diff_star_coords K hT hd he
  refine ⟨(z, w), ⟨?_, ?_⟩, ?_⟩
  · change |eval alpha z| ≤ R ∧ |eval alphaStar z| ≤ 12
    refine ⟨?_, hzs⟩
    rw [← hz]
    exact (Complex.abs_re_le_norm _).trans hx
  · change |eval beta w| ≤ R ∧ |eval betaStar w| ≤ 4
    refine ⟨?_, hws⟩
    rw [← hw]
    exact (Complex.abs_im_le_norm _).trans hx
  · apply Complex.ext
    · exact hz.symm
    · exact hw.symm

theorem legal_no_nonzero_period (K : Label → Set P) {T : Patch}
    (hT : Legal (rule K) T) (v : P) (hperiod : shift v T = T) : v = 0 := by
  obtain ⟨a, ha, _⟩ := hT.cover 0
  have hstep {x : P} (hx : (a.1, x) ∈ T) : (a.1, x + v) ∈ T := by
    have hm : (a.1, x) ∈ shift v T := by rw [hperiod]; exact hx
    exact hm
  have htiles : ∀ n : ℕ, (a.1, a.2 + n • v) ∈ T := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih => simpa only [succ_nsmul, add_assoc] using hstep ih
  have hcoords : ∀ n : ℕ, ∃ zx zy : QR,
      (n : ℝ) * v.re = eval alpha zx ∧ (n : ℝ) * v.im = eval beta zy ∧
      |eval alphaStar zx| ≤ 12 ∧ |eval betaStar zy| ≤ 4 := by
    intro n
    simpa using legal_diff_star_coords K hT ha (htiles n)
  obtain ⟨z, w, hz, hw, hzs, hws⟩ := hcoords 1
  simp only [Nat.cast_one, one_mul] at hz hw
  have hxbounded : ∀ n : ℕ, |(n : ℝ) * eval alphaStar z| ≤ 12 := by
    intro n
    obtain ⟨zn, wn, hn, _, hns, _⟩ := hcoords n
    have heq : zn = n • z := by
      apply eval_injective alpha_irrational
      rw [eval_nsmul, ← hz]
      exact hn.symm
    rw [heq, eval_nsmul] at hns
    exact hns
  have hybounded : ∀ n : ℕ, |(n : ℝ) * eval betaStar w| ≤ 4 := by
    intro n
    obtain ⟨zn, wn, _, hn, _, hns⟩ := hcoords n
    have heq : wn = n • w := by
      apply eval_injective beta_irrational
      rw [eval_nsmul, ← hw]
      exact hn.symm
    rw [heq, eval_nsmul] at hns
    exact hns
  have hz0 : z = 0 := (eval_eq_zero_iff alphaStar_irrational z).mp
    (eq_zero_of_bounded_nat_mul _ _ hxbounded)
  have hw0 : w = 0 := (eval_eq_zero_iff betaStar_irrational w).mp
    (eq_zero_of_bounded_nat_mul _ _ hybounded)
  apply Complex.ext
  · simpa [hz0] using hz
  · simpa [hw0] using hw

#print axioms path_star_coords
#print axioms concrete_flc
#print axioms legal_no_nonzero_period

end Aperiodic76.Concrete
