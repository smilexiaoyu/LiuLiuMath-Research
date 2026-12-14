import AAnchorTrialCover
import AGeometryStages

/-! Coordinate estimates on the actual closed supports. The constants are
uniform in the tiling, the scale, and the two chosen net points. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete.Physical
open Hull.Trial
local notation "Q" => inflate (rule K)

/-- Center of the original AC overlap and interior point shared by all labels. -/
def z : P := point (5/2) (1/2)
def zStar : P := point (3/2) (1/2)
def C : ℝ := 6 * alpha^7

theorem support_bounds {i : Label} {p : P} (hp : p ∈ K i) :
    (0 ≤ p.re ∧ p.re ≤ 6) ∧ (0 ≤ p.im ∧ p.im ≤ 2) := by
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := K_bounds hp
  have h : hLength i.1 ≤ 5 / 2 := by
    unfold hLength
    split <;> linarith [alpha_lt_five_halves]
  have v : vLength i.2 ≤ 2 := by
    unfold vLength
    split <;> linarith [beta_lt_two]
  exact ⟨⟨hx, by linarith⟩, hy, hy'.trans v⟩

theorem anchor_bound {i : Label} {a x : P} (hx : x - a ∈ K i) : InBox 6 (a - x) := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := support_bounds hx
  simp only [InBox, Complex.sub_re, Complex.sub_im, abs_le] at *
  constructor <;> constructor <;> linarith

/-- Two positions in the same level-seven support, in normalized coordinates. -/
theorem center_bound {i : Label} {p q : P} (hp : p ∈ K i) (hq : q ∈ K i) :
    InBox C (Q 7 p - Q 7 q) := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := support_bounds hp
  obtain ⟨⟨h₅, h₆⟩, h₇, h₈⟩ := support_bounds hq
  have hr : |p.re - q.re| ≤ 6 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hi : |p.im - q.im| ≤ 6 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have ha := pow_pos alpha_pos 7
  have hb := pow_pos beta_pos 7
  have hba : beta^7 ≤ alpha^7 :=
    pow_le_pow_left₀ beta_pos.le (by linarith [beta_lt_two, two_lt_alpha]) _
  rw [← inflate_sub]
  simp only [InBox, C, inflate_re, inflate_im, Complex.sub_re, Complex.sub_im,
    abs_mul, abs_of_pos ha, abs_of_pos hb]
  rw [mul_comm (6 : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left hr ha.le, mul_le_mul hba hi (abs_nonneg _) ha.le⟩

/-- The open half-unit box lies strictly inside both cores. -/
theorem overlap_core {g p : P} (hp : Near (1/2) g p) :
    z + (p - g) ∈ interior (K AC) ∧
      z + (p - g) - point 1 0 ∈ interior (K AC) := by
  obtain ⟨hx, hy⟩ := hp
  simp only [Complex.sub_re, Complex.sub_im, abs_lt] at hx hy
  constructor <;> apply K_interior_core <;>
    norm_num [z, point, AC, hLength, vLength] <;> linarith [two_lt_alpha, one_lt_beta]

theorem z_mem : z ∈ K AC := by
  have h : Near (1/2) 0 0 := by norm_num [Near]
  simpa using interior_subset (overlap_core h).1

theorem interior_offset {a x : P} (ha : InBox 6 (a - x)) :
    InBox 8 (a + zStar - x) := by
  simp only [InBox, zStar, point_re, point_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, abs_le] at ha ⊢
  constructor <;> constructor <;> linarith

/-- The slower eigenvalue is still greater than 3/2. -/
private theorem beta_lower : 3 / 2 < beta := by
  nlinarith [beta_sq, one_lt_beta]

private theorem unscale_bound {n : ℕ} {R ε : ℝ} {x : P}
    (hε : 0 ≤ ε) (hR : R ≤ (3/2 : ℝ)^n * ε) (hx : InBox R (Q n x)) :
    InBox ε x := by
  have h (r a : ℝ) (hr : 3 / 2 ≤ r) (h₁ : |r^n * a| ≤ R) : |a| ≤ ε := by
    have hp : 0 < r^n := pow_pos (by linarith) _
    rw [abs_mul, abs_of_pos hp] at h₁
    exact (mul_le_mul_iff_right₀ hp).mp (h₁.trans (hR.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr n) hε)))
  simp only [InBox, inflate_re, inflate_im] at hx
  exact ⟨h alpha x.re (by linarith [two_lt_alpha]) hx.1, h beta x.im beta_lower.le hx.2⟩

/-- A bounded small-scale trial moves the large-scale test by at most 1/8. -/
theorem large_adjust {m n : ℕ} (hmn : n + 30 ≤ m) {j : P} (hj : InBox C j) :
    ∃ v, Q m v = Q n j ∧ InBox (1/8) v := by
  obtain ⟨v, hv⟩ := inflate_surjective (rule K) (m - n) j
  refine ⟨v, ?_, unscale_bound (n := m - n) (R := C) (by norm_num) ?_ (by rwa [hv])⟩
  · rw [← hv, inflate_comp, Nat.sub_add_cancel (by omega)]
  · have ha : alpha^7 ≤ (3:ℝ)^7 :=
      pow_le_pow_left₀ alpha_pos.le (by linarith [alpha_lt_five_halves]) _
    have hmn' : (3/2:ℝ)^30 ≤ (3/2:ℝ)^(m-n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold C
    linarith

/-- A tile anchor plus its common interior offset is within the small core. -/
theorem small_adjust {n : ℕ} (hn : 10 ≤ n) {a x : P} (ha : InBox 6 (a - x)) :
    ∃ v, Q n v = a + zStar - x ∧ InBox (1/4) v := by
  obtain ⟨v, hv⟩ := inflate_surjective (rule K) n (a + zStar - x)
  refine ⟨v, hv, unscale_bound (n := n) (R := 8) (by norm_num) ?_
    (by rw [hv]; exact interior_offset ha)⟩
  have h : (3/2:ℝ)^10 ≤ (3/2:ℝ)^n := pow_le_pow_right₀ (by norm_num) hn
  linarith

theorem near_adjust {g i v : P} {R : ℝ} (hi : Near (1/8) g i)
    (hv : InBox R v) (hR : R ≤ 1/4) : Near (1/2) g (i + v) := by
  simp only [Near, InBox, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, abs_le, abs_lt] at hi hv ⊢
  constructor <;> constructor <;> linarith

end Aperiodic76.Concrete.Physical

#print axioms Aperiodic76.Concrete.Physical.center_bound
#print axioms Aperiodic76.Concrete.Physical.overlap_core
#print axioms Aperiodic76.Concrete.Physical.large_adjust
#print axioms Aperiodic76.Concrete.Physical.small_adjust
