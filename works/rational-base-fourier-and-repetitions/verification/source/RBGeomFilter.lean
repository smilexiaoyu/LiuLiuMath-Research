import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic

open scoped BigOperators
namespace RationalBase

theorem primitive_root_filter_sum {m : Nat} {z : ℂ} (hz : IsPrimitiveRoot z m) (j : Int) :
    (∑ i ∈ Finset.range m,z^(j*(i:Int))) = if (m:Int)∣j then (m:ℂ) else 0 := by
  classical
  rw [show (∑ i ∈ Finset.range m,z^(j*(i:Int))) =
      ∑ i ∈ Finset.range m,(z^j)^i by simp_rw [zpow_mul,zpow_natCast]]
  by_cases h : (m:Int)∣j
  · simp only [h,ite_true]
    have he := (hz.zpow_eq_one_iff_dvd j).mpr h
    simp [he,Finset.card_range,nsmul_eq_mul]
  · simp only [h,ite_false]
    have hne : z^j≠1 := fun h0 => h ((hz.zpow_eq_one_iff_dvd j).mp h0)
    have hp : (z^j)^m=1 := by
      rw [←zpow_natCast,←zpow_mul,Int.mul_comm,zpow_mul,zpow_natCast,hz.pow_eq_one,one_zpow]
    have hs := geom_sum_mul (z^j) m
    rw [hp,sub_self] at hs
    exact (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hne)

theorem bounded_geometric_sum (z : ℂ) (hz : ‖z‖=1) (hne : z≠1) (N : Nat) :
    ‖∑ n ∈ Finset.range N,z^n‖ ≤ 2/‖z-1‖ := by
  have h0 : 0<‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  apply (le_div_iff₀ h0).mpr
  rw [←norm_mul,geom_sum_mul]
  have h := norm_sub_le (z^N) 1
  rw [norm_pow,hz,one_pow,norm_one] at h
  simpa only [one_add_one_eq_two] using h

#print axioms primitive_root_filter_sum
#print axioms bounded_geometric_sum
end RationalBase
