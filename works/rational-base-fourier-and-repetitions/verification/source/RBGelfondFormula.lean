import RBExpFilter
import RBProgressionObstruction
import RBResonantProgression

open scoped BigOperators

namespace RationalBase

/-- The ordinary residue indicator as a finite sum of actual digit-character
powers. This normalization has no averaging over symbolic addresses. -/
theorem residue_filter_as_root_power {m : Nat} (hm : 0<m) {z : ℂ}
    (hz : IsPrimitiveRoot z m) (n y : Nat) :
    (if n%m=y%m then (1:ℂ) else 0) =
      (m:ℂ)⁻¹*∑ j ∈ Finset.range m, z^(-(y:Int)*(j:Int))*(z^j)^n := by
  classical
  have hd : ((m:Int)∣(n:Int)-(y:Int)) ↔ n%m=y%m := by
    rw [←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
    exact eq_comm
  have ho := primitive_root_filter_sum hz ((n:Int)-(y:Int))
  simp only [hd] at ho
  have hmc : (m:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hz0 := hz.ne_zero (Nat.ne_of_gt hm)
  have hnorm : (m:ℂ)⁻¹*(if n%m=y%m then (m:ℂ) else 0)=(if n%m=y%m then (1:ℂ) else 0) := by
    split_ifs <;> simp [hmc]
  rw [←hnorm,←ho]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  calc
    _ = z^(-(y:Int)*(j:Int)+((j*n:Nat):Int)) := by congr 1; push_cast; ring
    _ = _ := by rw [zpow_add₀ hz0,zpow_natCast,pow_mul]

namespace Base

theorem progressionCount_fourier_formula (b : Base) (H m A y X L : Nat) (hm : 0<m) {z : ℂ}
    (hz : IsPrimitiveRoot z m) :
    (b.progressionCount H m A y X L:ℂ) =
       (m:ℂ)⁻¹*∑ j ∈ Finset.range m,z^(-(y:Int)*(j:Int))*b.progressionTwist (z^j) H A X L := by
  classical
  let P := (Finset.range L).filter (fun i => (X+i)%H=A%H)
  have hcount : (b.progressionCount H m A y X L:ℂ) =
      ∑ i ∈ P,if b.digitSum (X+i)%m=y%m then (1:ℂ) else 0 := by
    unfold P progressionCount
    rw [←Finset.sum_filter,Finset.filter_filter]
    simp
  rw [hcount]
  simp_rw [residue_filter_as_root_power hm hz]
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold P progressionTwist
  rw [Finset.mul_sum]

#print axioms progressionCount_fourier_formula
end Base
end RationalBase
