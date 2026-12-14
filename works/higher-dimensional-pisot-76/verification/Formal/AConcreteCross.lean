import AAnchorTrialCover
import APathWitness
import ASeparation

/-! Actual return vectors at every scale, and separation in the two physical
coordinates. These estimates use just the digits and the legal language. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete
open Hull.Trial

/-- Select the first horizontal column and the bottom row. Even a D parent
has a C child, with its actual horizontal shear. -/
theorem one_step_AC (B : Label → Set P) (i : Label) :
    ∃ x, Path (rule B) i 1 AC x := by
  have he : (AC, point (if i.2 = 0 then 0 else 1) 0) ∈ (rule B).digits i := by
    rcases i with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [digits, hDigits, vDigits, digitMap, eval, point]
  exact ⟨_, (Path.root (r := rule B) (m := i)).next he⟩

/-- A fixed two-step prefix works for all four possible parents. -/
theorem two_steps_AC (B : Label → Set P) (i : Label) :
    ∃ x, Path (rule B) i 2 AC x := by
  obtain ⟨_, p⟩ := one_step_AC B i
  obtain ⟨_, q⟩ := one_step_AC B AC
  exact ⟨_, p.append q⟩

private theorem some_suffix (B : Label → Set P) (i : Label) (n : ℕ) :
    ∃ j x, Path (rule B) i n j x := by
  induction n with
  | zero => exact ⟨i, 0, .root⟩
  | succ n ih =>
    obtain ⟨j, _, p⟩ := ih
    obtain ⟨_, q⟩ := one_step_AC B j
    exact ⟨AC, _, p.append q⟩

/-- Append one and the same concrete suffix to both paths of the return. -/
theorem inflated_actual_return (B : Label → Set P) (n : ℕ) :
    Return (rule B) (inflate (rule B) n returnVector) := by
  obtain ⟨m, k, i, a, b, ha, hb, he⟩ := actual_return B
  obtain ⟨j, d, hd⟩ := some_suffix B i n
  exact ⟨m, k+n, j, _, _, ha.append hd, hb.append hd, by rw [he, inflate_sub]; abel⟩

theorem inflated_return_stars (B : Label → Set P) (n : ℕ) :
    StarBound 12 4 (inflate (rule B) n returnVector) := by
  obtain ⟨m, k, i, a, b, ha, hb, he⟩ := inflated_actual_return B n
  have h₁ : StarBound 6 2 a := path_star_coords B ha
  have h₂ : StarBound 6 2 b := path_star_coords B hb
  have h := h₂.sub h₁
  norm_num at h
  rwa [he]

/-- In the max-coordinate metric, a nonzero such displacement has a
coordinate of size at least 1/24. No Euclidean norm conversion is needed. -/
theorem starBound_near_zero {x : P} (hx : StarBound 24 8 x)
    (hr : |x.re| < 1 / 24) (hi : |x.im| < 1 / 24) : x = 0 := by
  obtain ⟨z, w, hz, hw, hzs, hws⟩ := hx
  have hz0 : z = 0 := by
    by_contra hn
    have hs : |eval ((2 : ℤ) - alpha) z| ≤ 24 := by simpa [alphaStar] using hzs
    have hl := eval_abs_lower 2 alpha (by simpa using alpha_sq)
      alpha_irrational z hn 24 (by norm_num) hs
    rw [hz] at hr
    exact hr.not_ge hl
  have hw0 : w = 0 := by
    by_contra hn
    have hs : |eval ((1 : ℤ) - beta) w| ≤ 8 := by simpa [betaStar] using hws
    have hl := eval_abs_lower 1 beta (by simpa using beta_sq)
      beta_irrational w hn 8 (by norm_num) hs
    rw [hw] at hi
    linarith
  apply Complex.ext
  · simpa [hz0] using hz
  · simpa [hw0] using hw

/-- The small-window test is valid even at scale zero. -/
theorem concrete_crossSeparation (B : Label → Set P) (n₀ : ℕ) :
    Hull.CrossSeparation (rule B) (fun n => inflate (rule B) n returnVector) n₀ (1/100) := by
  intro n _ U l a ha j b hb hnear
  rw [Hull.mem_act] at hb
  have hdiff : StarBound 12 4 (b + inflate (rule B) n returnVector - a) :=
    legal_diff_star_coords B U.2 ha hb
  have h := hdiff.sub (inflated_return_stars B n)
  rw [show b + inflate (rule B) n returnVector - a - inflate (rule B) n returnVector =
      b - a by abel] at h
  norm_num at h
  exact sub_eq_zero.mp (starBound_near_zero h (hnear.1.trans (by norm_num))
    (hnear.2.trans (by norm_num)))

end Aperiodic76.Concrete

#print axioms Aperiodic76.Concrete.two_steps_AC
#print axioms Aperiodic76.Concrete.inflated_actual_return
#print axioms Aperiodic76.Concrete.concrete_crossSeparation
