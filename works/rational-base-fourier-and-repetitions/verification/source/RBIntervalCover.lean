import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace RationalBase

noncomputable def finiteIntervalSum (F : Nat→ℂ) (X L : Nat) : ℂ :=
  ∑ n ∈ Finset.range L,F (X+n)

theorem norm_finiteIntervalSum_le (F : Nat→ℂ) (h : ∀ n, ‖F n‖≤1) (X L : Nat) :
    ‖finiteIntervalSum F X L‖≤L := by
  unfold finiteIntervalSum
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range L,(1:ℝ) := Finset.sum_le_sum (fun n _ => h (X+n))
    _ = _ := by simp

theorem finiteIntervalSum_append (F : Nat→ℂ) (X L R : Nat) :
    finiteIntervalSum F X (L+R)=finiteIntervalSum F X L+finiteIntervalSum F (X+L) R := by
  unfold finiteIntervalSum
  rw [Finset.sum_range_add]
  simp only [Nat.add_comm,Nat.add_left_comm]

theorem aligned_outer_bound (F : Nat→ℂ) (h : ∀ n, ‖F n‖≤1) (X L P : Nat) (hp : 0<P) :
    ∃ t H : Nat, H*P≤L+2*P ∧
      ‖finiteIntervalSum F X L‖≤‖finiteIntervalSum F (P*t) (H*P)‖+2*(P:ℝ) := by
  let t := X/P
  let l := X%P
  let H := (l+L)/P+1
  let r := P-(l+L)%P
  have hx : P*t+l=X := by
    unfold t l
    rw [Nat.add_comm]
    exact Nat.mod_add_div X P
  have hl : l≤P := le_of_lt (Nat.mod_lt _ hp)
  have hr : r≤P := Nat.sub_le _ _
  have he : H*P=l+L+r := by
    have hh := Nat.mod_add_div (l+L) P
    have hlt := Nat.mod_lt (l+L) hp
    unfold H r
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm ((l+L)/P) P]
    omega
  refine ⟨t,H,by omega,?_⟩
  let A := finiteIntervalSum F (P*t) l
  let B := finiteIntervalSum F X L
  let C := finiteIntervalSum F (P*t+(l+L)) r
  have habc : finiteIntervalSum F (P*t) (H*P)=A+B+C := by
    rw [he,finiteIntervalSum_append,finiteIntervalSum_append,hx]
  rw [habc]
  change ‖B‖≤‖A+B+C‖+2*(P:ℝ)
  have hre : B=(A+B+C)-A-C := by ring
  have hA := norm_finiteIntervalSum_le F h (P*t) l
  have hC := norm_finiteIntervalSum_le F h (P*t+(l+L)) r
  calc
    ‖B‖ ≤ ‖A+B+C‖+‖A‖+‖C‖ := by
      nth_rw 1 [hre]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by
      have hle : (l:ℝ)≤P := by exact_mod_cast hl
      have hre' : (r:ℝ)≤P := by exact_mod_cast hr
      change ‖A‖≤l at hA
      change ‖C‖≤r at hC
      linarith only [hA,hC,hle,hre']

#print axioms aligned_outer_bound
end RationalBase
