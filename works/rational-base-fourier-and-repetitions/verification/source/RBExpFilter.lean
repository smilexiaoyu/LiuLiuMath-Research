import RBPrimitiveRoot
import RBGeomFilter
import Mathlib.Data.Int.ModEq

open scoped BigOperators
namespace RationalBase

theorem residue_filter_as_exponential {H : Nat} (hH : 0<H) (A n : Nat) :
    (if n%H=A%H then (1:ℂ) else 0) =
      (H:ℂ)⁻¹*∑ j ∈ Finset.range H,
        (primitiveFrequencyRoot H)^(-(A:Int)*(j:Int))*
          Complex.exp (((2*Real.pi*(j:ℝ)/(H:ℝ):ℝ):ℂ)*(n:ℂ)*Complex.I) := by
  classical
  have hd : ((H:Int)∣(n:Int)-(A:Int)) ↔ n%H=A%H := by
    rw [←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
    exact eq_comm
  have ho := primitive_root_filter_sum (primitiveFrequencyRoot_isPrimitive H hH)
    ((n:Int)-(A:Int))
  simp only [hd] at ho
  have hHc : (H:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hH)
  have he : (H:ℂ)⁻¹*
      (if n%H=A%H then (H:ℂ) else 0)=(if n%H=A%H then (1:ℂ) else 0) := by
    split_ifs <;> simp [hHc]
  rw [←he,←ho]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have e : Complex.exp (((2*Real.pi*(j:ℝ)/(H:ℝ):ℝ):ℂ)*(n:ℂ)*Complex.I) =
      primitiveFrequencyRoot H^(n*j) := by
    rw [primitiveFrequencyRoot_power]
    congr 1
    push_cast
    ring
  rw [e]
  calc
    _ = (primitiveFrequencyRoot H)^(-(A:Int)*(j:Int)+((n*j:Nat):Int)) := by
      congr 1
      push_cast
      ring
    _ = _ := by
      have hz : primitiveFrequencyRoot H≠0 := Complex.exp_ne_zero _
      rw [zpow_add₀ hz,zpow_natCast]

theorem root_coeff_norm_one (H : Nat) (j : Int) :
    ‖(primitiveFrequencyRoot H)^j‖=1 := by
  rw [norm_zpow,primitiveFrequencyRoot_norm,one_zpow]

#print axioms residue_filter_as_exponential
end RationalBase
