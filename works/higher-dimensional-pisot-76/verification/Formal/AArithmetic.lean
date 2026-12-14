import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-! Exact arithmetic for the four-prototile, fully aperiodic construction.
All coordinates refer to the actual real embeddings of two quadratic fields.
-/
noncomputable section
namespace Aperiodic76

def alpha : ℝ := 1 + Real.sqrt 2
def beta : ℝ := (1 + Real.sqrt 5) / 2
def alphaStar : ℝ := 2 - alpha
def betaStar : ℝ := 1 - beta

theorem alpha_sq : alpha ^ 2 = 2 * alpha + 1 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  dsimp [alpha]
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

theorem beta_eq_goldenRatio : beta = Real.goldenRatio := rfl

theorem beta_sq : beta ^ 2 = beta + 1 := by
  exact Real.goldenRatio_sq

theorem two_lt_alpha : 2 < alpha := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  dsimp [alpha]
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

theorem alpha_lt_five_halves : alpha < 5 / 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  dsimp [alpha]
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

theorem one_lt_alpha : 1 < alpha := by linarith [two_lt_alpha]
theorem alpha_pos : 0 < alpha := by linarith [two_lt_alpha]
theorem alpha_ne_zero : alpha ≠ 0 := ne_of_gt alpha_pos
theorem one_lt_beta : 1 < beta := Real.one_lt_goldenRatio
theorem beta_lt_two : beta < 2 := Real.goldenRatio_lt_two
theorem beta_pos : 0 < beta := by linarith [one_lt_beta]
theorem beta_ne_zero : beta ≠ 0 := ne_of_gt beta_pos

theorem alphaStar_sq : alphaStar ^ 2 = 2 * alphaStar + 1 := by
  dsimp [alphaStar]
  nlinarith [alpha_sq]

theorem betaStar_sq : betaStar ^ 2 = betaStar + 1 := by
  dsimp [betaStar]
  nlinarith [beta_sq]

theorem alpha_mul_alphaStar : alpha * alphaStar = -1 := by
  dsimp [alphaStar]
  nlinarith [alpha_sq]

theorem beta_mul_betaStar : beta * betaStar = -1 := by
  dsimp [betaStar]
  nlinarith [beta_sq]

theorem alphaStar_neg : alphaStar < 0 := by
  dsimp [alphaStar]
  linarith [two_lt_alpha]

theorem neg_half_lt_alphaStar : -(1 / 2 : ℝ) < alphaStar := by
  dsimp [alphaStar]
  linarith [alpha_lt_five_halves]

theorem betaStar_neg : betaStar < 0 := by
  dsimp [betaStar]
  linarith [one_lt_beta]

theorem neg_one_lt_betaStar : -1 < betaStar := by
  dsimp [betaStar]
  linarith [beta_lt_two]

theorem abs_alphaStar_lt_half : |alphaStar| < 1 / 2 := by
  rw [abs_of_neg alphaStar_neg]
  linarith [neg_half_lt_alphaStar]

theorem abs_alphaStar_lt_one : |alphaStar| < 1 := by
  linarith [abs_alphaStar_lt_half]

theorem abs_betaStar_lt_one : |betaStar| < 1 := by
  rw [abs_of_neg betaStar_neg]
  linarith [neg_one_lt_betaStar]

theorem beta_lt_five_thirds : beta < 5 / 3 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  dsimp [beta]
  nlinarith [Real.sqrt_nonneg (5 : ℝ)]

theorem abs_betaStar_lt_two_thirds : |betaStar| < 2 / 3 := by
  rw [abs_of_neg betaStar_neg]
  dsimp [betaStar]
  linarith [beta_lt_five_thirds]

theorem alpha_irrational : Irrational alpha := by
  simpa [alpha] using irrational_sqrt_two.intCast_add (1 : ℤ)

theorem beta_irrational : Irrational beta := Real.goldenRatio_irrational

theorem alphaStar_irrational : Irrational alphaStar := by
  simpa [alphaStar] using alpha_irrational.intCast_sub (2 : ℤ)

theorem betaStar_irrational : Irrational betaStar := by
  simpa [betaStar] using beta_irrational.intCast_sub (1 : ℤ)

abbrev QR := ℤ × ℤ

def eval (rho : ℝ) (z : QR) : ℝ := (z.1 : ℝ) + (z.2 : ℝ) * rho
def step (k : ℤ) (z : QR) : QR := (z.2, z.1 + k * z.2)
def qnorm (k : ℤ) (z : QR) : ℤ := z.1 ^ 2 + k * z.1 * z.2 - z.2 ^ 2

@[simp] theorem eval_zero (rho : ℝ) : eval rho (0 : QR) = 0 := by simp [eval]

@[simp] theorem eval_add (rho : ℝ) (z w : QR) :
    eval rho (z + w) = eval rho z + eval rho w := by
  simp [eval]
  ring

@[simp] theorem eval_neg (rho : ℝ) (z : QR) :
    eval rho (-z) = -eval rho z := by
  simp [eval]
  ring

@[simp] theorem eval_sub (rho : ℝ) (z w : QR) :
    eval rho (z - w) = eval rho z - eval rho w := by
  simp [eval]
  ring

@[simp] theorem eval_nsmul (rho : ℝ) (n : ℕ) (z : QR) :
    eval rho (n • z) = (n : ℝ) * eval rho z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, eval_add, ih]
    push_cast
    ring

@[simp] theorem eval_zsmul (rho : ℝ) (n : ℤ) (z : QR) :
    eval rho (n • z) = (n : ℝ) * eval rho z := by
  let f : QR →+ ℝ :=
    { toFun := eval rho
      map_zero' := eval_zero rho
      map_add' := eval_add rho }
  simpa [f] using f.map_zsmul n z

theorem eval_injective {rho : ℝ} (hrho : Irrational rho) :
    Function.Injective (eval rho) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  dsimp [eval] at h
  by_cases hbd : b = d
  · subst d
    have hac : a = c := by exact_mod_cast (show (a : ℝ) = c by linarith)
    simp [hac]
  · exfalso
    apply hrho.ne_rational (c - a) (b - d)
    have hn : ((b - d : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hbd
    apply (eq_div_iff hn).2
    push_cast
    linarith

theorem eval_eq_zero_iff {rho : ℝ} (hrho : Irrational rho) (z : QR) :
    eval rho z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply eval_injective hrho
    simpa using h
  · rintro rfl
    simp

theorem eval_step (k : ℤ) (rho : ℝ)
    (hrho : rho ^ 2 = (k : ℝ) * rho + 1) (z : QR) :
    eval rho (step k z) = rho * eval rho z := by
  dsimp [eval, step]
  push_cast
  have hm := congrArg (fun t : ℝ => (z.2 : ℝ) * t) hrho
  nlinarith [hm]

theorem eval_mul_conj (k : ℤ) (rho : ℝ)
    (hrho : rho ^ 2 = (k : ℝ) * rho + 1) (z : QR) :
    eval rho z * eval ((k : ℝ) - rho) z = (qnorm k z : ℝ) := by
  dsimp [eval, qnorm]
  push_cast
  ring_nf
  rw [hrho]
  ring

theorem qnorm_ne_zero (k : ℤ) (rho : ℝ)
    (hrho : rho ^ 2 = (k : ℝ) * rho + 1)
    (hi : Irrational rho) (z : QR) (hz : z ≠ 0) : qnorm k z ≠ 0 := by
  intro hn
  have hm : eval rho z * eval ((k : ℝ) - rho) z = 0 := by
    rw [eval_mul_conj k rho hrho z, hn]
    norm_num
  rcases mul_eq_zero.mp hm with h | h
  · exact hz ((eval_eq_zero_iff hi z).mp h)
  · exact hz ((eval_eq_zero_iff (hi.intCast_sub k) z).mp h)

theorem one_le_abs_eval_mul_abs_conj (k : ℤ) (rho : ℝ)
    (hrho : rho ^ 2 = (k : ℝ) * rho + 1)
    (hi : Irrational rho) (z : QR) (hz : z ≠ 0) :
    1 ≤ |eval rho z| * |eval ((k : ℝ) - rho) z| := by
  have hn := qnorm_ne_zero k rho hrho hi z hz
  have hni : (1 : ℤ) ≤ |qnorm k z| := by
    have := abs_pos.mpr hn
    omega
  have hnr : (1 : ℝ) ≤ |(qnorm k z : ℝ)| := by exact_mod_cast hni
  rwa [← eval_mul_conj k rho hrho z, abs_mul] at hnr

theorem eval_abs_lower (k : ℤ) (rho : ℝ)
    (hrho : rho ^ 2 = (k : ℝ) * rho + 1)
    (hi : Irrational rho) (z : QR) (hz : z ≠ 0)
    (C : ℝ) (hC : 0 < C) (hstar : |eval ((k : ℝ) - rho) z| ≤ C) :
    1 / C ≤ |eval rho z| := by
  apply (div_le_iff₀ hC).2
  have h := one_le_abs_eval_mul_abs_conj k rho hrho hi z hz
  nlinarith [abs_nonneg (eval rho z)]

theorem eq_zero_of_bounded_nat_mul (x C : ℝ)
    (h : ∀ n : ℕ, |(n : ℝ) * x| ≤ C) : x = 0 := by
  by_contra hx
  have ha : 0 < |x| := abs_pos.mpr hx
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |x|)
  have hg : C < (n : ℝ) * |x| := (div_lt_iff₀ ha).mp hn
  have hb := h n
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hb
  linarith

theorem bounded_eval_coordinates_finite (rho sigma R B : ℝ)
    (hne : rho ≠ sigma) :
    {z : QR | |eval rho z| ≤ R ∧ |eval sigma z| ≤ B}.Finite := by
  let Cb : ℝ := (|R| + |B|) / |rho - sigma|
  let Ca : ℝ := |R| + Cb * |rho|
  obtain ⟨N, hN⟩ := exists_nat_gt (max Ca Cb)
  have haN : Ca < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hbN : Cb < N := lt_of_le_of_lt (le_max_right _ _) hN
  apply ((Set.finite_Icc (-(N : ℤ)) N).prod
    (Set.finite_Icc (-(N : ℤ)) N)).subset
  intro z hz
  have hgap : 0 < |rho - sigma| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hb : |(z.2 : ℝ)| ≤ Cb := by
    apply (le_div_iff₀ hgap).2
    calc
      |(z.2 : ℝ)| * |rho - sigma| = |eval rho z - eval sigma z| := by
        rw [← abs_mul]
        congr 1
        dsimp [eval]
        ring
      _ ≤ |eval rho z| + |eval sigma z| := by
        simpa [sub_eq_add_neg] using abs_add_le (eval rho z) (-eval sigma z)
      _ ≤ |R| + |B| := add_le_add (hz.1.trans (le_abs_self R))
        (hz.2.trans (le_abs_self B))
  have ha : |(z.1 : ℝ)| ≤ Ca := by
    calc
      |(z.1 : ℝ)| = |eval rho z - (z.2 : ℝ) * rho| := by
        congr 1
        dsimp [eval]
        ring
      _ ≤ |eval rho z| + |(z.2 : ℝ) * rho| := by
        simpa [sub_eq_add_neg] using abs_add_le (eval rho z) (-((z.2 : ℝ) * rho))
      _ ≤ |R| + Cb * |rho| := by
        rw [abs_mul]
        exact add_le_add (hz.1.trans (le_abs_self R))
          (mul_le_mul_of_nonneg_right hb (abs_nonneg rho))
  have hai : |z.1| ≤ (N : ℤ) := by
    exact_mod_cast (le_of_lt (ha.trans_lt haN))
  have hbi : |z.2| ≤ (N : ℤ) := by
    exact_mod_cast (le_of_lt (hb.trans_lt hbN))
  exact ⟨abs_le.mp hai, abs_le.mp hbi⟩

def powQR (k : ℤ) : ℕ → QR
  | 0 => (1, 0)
  | n + 1 => step k (powQR k n)

theorem eval_powQR (k : ℤ) (rho : ℝ)
    (hrho : rho ^ 2 = (k : ℝ) * rho + 1) (n : ℕ) :
    eval rho (powQR k n) = rho ^ n := by
  induction n with
  | zero => simp [powQR, eval]
  | succ n ih =>
    rw [powQR, eval_step k rho hrho, ih, pow_succ]
    ring

theorem powQR_two_odd (n : ℕ) :
    ((powQR 2 n).1 + (powQR 2 n).2) % 2 = 1 := by
  induction n with
  | zero => norm_num [powQR]
  | succ n ih =>
    simp only [powQR, step]
    omega

theorem alpha_pow_not_two_eval (n : ℕ) (z : QR) :
    alpha ^ n ≠ 2 * eval alpha z := by
  intro h
  have hc : powQR 2 n = (2 * z.1, 2 * z.2) := by
    apply eval_injective alpha_irrational
    rw [eval_powQR 2 alpha (by simpa using alpha_sq), h]
    simp [eval]
    ring
  have ho := powQR_two_odd n
  rw [hc] at ho
  change (2 * z.1 + 2 * z.2) % 2 = 1 at ho
  omega

theorem alpha_pow_add_two_eval_ne_zero (n : ℕ) (z : QR) :
    alpha ^ n + 2 * eval alpha z ≠ 0 := by
  intro h
  apply alpha_pow_not_two_eval n (-z)
  rw [eval_neg]
  linarith

#print axioms alpha_pow_add_two_eval_ne_zero
#print axioms qnorm_ne_zero

end Aperiodic76
