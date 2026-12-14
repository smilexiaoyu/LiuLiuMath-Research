import LiuLiuMath.CRC.PhysicalAPI

/-!
# Physical times of the integer translates

The time of a cut is a signed sum of lengths, with cut zero at the origin.
The recurrence on all of ℤ gives the change of base formula. A positive
lower bound on the finite alphabet supplies cuts on both sides of any time.
-/

noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VFlow
open Suspension Set Topology

variable {A : Type} {σ : A → List A}

theorem translate_zero (x : Subshift σ) : translate x 0 = x := by
  apply Subtype.ext
  funext j
  exact congrArg x.val (add_zero j)

theorem translate_add (x : Subshift σ) (m n : ℤ) :
    translate x (m + n) = translate (translate x m) n := by
  apply Subtype.ext
  funext j
  exact congrArg x.val (show j + (m + n) = j + n + m by omega)

theorem translate_succ (x : Subshift σ) (n : ℤ) :
    translate x (n + 1) = (symbolic σ).shift (translate x n) :=
  translate_add x n 1

theorem translate_at_zero (x : Subshift σ) (n : ℤ) : (translate x n).val 0 = x.val n :=
  congrArg x.val (zero_add n)

theorem continuous_translate [TopologicalSpace A] (n : ℤ) :
    Continuous (fun x : Subshift σ => translate x n) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun j => coord (j + n)

variable (S : RealSubstitution A)

/-- Time of the origin of the translate by `n`, relative to the origin of `x`. -/
def cut (x : Subshift S.σ) (n : ℤ) : ℝ :=
  Int.inductionOn' (motive := fun _ => ℝ) n 0 0
    (fun k _ t => t + S.ℓ (x.val k))
    (fun k _ t => t - S.ℓ (x.val (k - 1)))

theorem cut_zero (x : Subshift S.σ) : cut S x 0 = 0 := by
  rw [cut, Int.inductionOn'_self]

theorem cut_succ (x : Subshift S.σ) (n : ℤ) :
    cut S x (n + 1) = cut S x n + S.ℓ (x.val n) := by
  rcases le_or_gt 0 n with h | h
  · unfold cut
    rw [Int.inductionOn'_add_one h]
  · have he : cut S x (n + 1 - 1) = cut S x (n + 1) - S.ℓ (x.val (n + 1 - 1)) := by
      unfold cut
      rw [Int.inductionOn'_sub_one (show n + 1 ≤ 0 by omega)]
    rw [add_sub_cancel_right] at he
    rw [he, sub_add_cancel]

theorem cut_pred (x : Subshift S.σ) (n : ℤ) :
    cut S x (n - 1) = cut S x n - S.ℓ (x.val (n - 1)) := by
  apply eq_sub_iff_add_eq.mpr
  rw [← cut_succ, sub_add_cancel]

theorem cut_add (x : Subshift S.σ) (m n : ℤ) :
    cut S x (m + n) = cut S x m + cut S (translate x m) n := by
  induction n using Int.induction_on with
  | zero => rw [add_zero, cut_zero, add_zero]
  | succ n ih =>
    rw [← add_assoc, cut_succ, ih, cut_succ, add_assoc]
    rw [show (translate x m).val n = x.val (m + n) from congrArg x.val (add_comm _ _)]
  | pred n ih =>
    rw [← add_sub_assoc, cut_pred, ih, cut_pred, add_sub_assoc]
    rw [show (translate x m).val (-(n : ℤ) - 1) = x.val (m + -(n : ℤ) - 1) from
      congrArg x.val (by omega)]

theorem cut_strictMono (x : Subshift S.σ) : StrictMono (cut S x) := by
  apply strictMono_int_of_lt_succ
  intro n
  rw [cut_succ]
  exact lt_add_of_pos_right _ (S.pos _)

theorem continuous_cut [TopologicalSpace A] [DiscreteTopology A] (n : ℤ) :
    Continuous (fun x : Subshift S.σ => cut S x n) := by
  have hc (j : ℤ) : Continuous (fun x : Subshift S.σ => S.ℓ (x.val j)) :=
    (continuous_of_discreteTopology (f := S.ℓ)).comp (coord j)
  induction n using Int.induction_on with
  | zero => simp only [cut_zero]; exact continuous_const
  | succ n ih => simp only [cut_succ]; exact ih.add (hc _)
  | pred n ih => simp only [cut_pred]; exact ih.sub (hc _)

/-- A time belongs to a half-open cell even if the subshift is not known
to be nonempty a priori. -/
theorem exists_cell [Finite A] (x : Subshift S.σ) (u : ℝ) :
    ∃ n : ℤ, cut S x n ≤ u ∧ u < cut S x (n + 1) := by
  let : Nonempty A := ⟨x.val 0⟩
  obtain ⟨a, ha⟩ := Finite.exists_min S.ℓ
  have hm : Monotone (fun n : ℤ => cut S x n - n * S.ℓ a) := by
    apply monotone_int_of_le_succ
    intro n
    rw [cut_succ, Int.cast_add, Int.cast_one, add_mul, one_mul]
    linarith [ha (x.val n)]
  obtain ⟨N, hN⟩ := exists_nat_gt (|u| / S.ℓ a)
  have h := (div_lt_iff₀ (S.pos a)).mp hN
  have hp := hm (Int.natCast_nonneg N)
  have hn := hm (neg_nonpos.mpr (Int.natCast_nonneg N))
  simp only [cut_zero, Int.cast_zero, Int.cast_neg, Int.cast_natCast, zero_mul, sub_zero,
    neg_mul] at hp hn
  have hu : u < cut S x N := by linarith [le_abs_self u]
  have hl : cut S x (-(N : ℤ)) ≤ u := by linarith [neg_le_abs u]
  obtain ⟨n, hle, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k => cut S x k ≤ u)
    ⟨N, fun k hk => ((cut_strictMono S x).lt_iff_lt.mp (hk.trans_lt hu)).le⟩
    ⟨_, hl⟩
  exact ⟨n, hle, lt_of_not_ge (fun he => (show n < n + 1 by omega).not_ge (hmax _ he))⟩

end LiuLiuMath.CRC.RealSubstitution.VFlow
