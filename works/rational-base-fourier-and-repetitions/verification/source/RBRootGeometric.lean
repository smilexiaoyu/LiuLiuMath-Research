import RBGeomFilter

open scoped BigOperators
namespace RationalBase

theorem geometric_append (z : ℂ) (A R : Nat) :
    (∑ n ∈ Finset.range (A+R),z^n) =
      (∑ n ∈ Finset.range A,z^n)+z^A*∑ n ∈ Finset.range R,z^n := by
  rw [Finset.sum_range_add,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pow_add]

theorem finite_root_geometric_bound (z : ℂ) (hz : ‖z‖=1) {m : Nat} (hm : 0<m)
    (hpow : z^m=1) (hne : z≠1) (N : Nat) :
    ‖∑ n ∈ Finset.range N,z^n‖≤m := by
  have h0 : ∑ n ∈ Finset.range m,z^n=0 := by
    have h := geom_sum_mul z m
    rw [hpow,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hfull (a : Nat) : ∑ n ∈ Finset.range (a*m),z^n=0 := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_mul,geometric_append,ih,h0,mul_zero,zero_add]
  have E := Nat.mod_add_div N m
  rw [Nat.mul_comm m (N/m),Nat.add_comm] at E
  have e1 : ‖∑ n ∈ Finset.range N,z^n‖=‖∑ n ∈ Finset.range (N%m),z^n‖ := by
    conv => lhs; rw [←E,geometric_append,hfull,zero_add,norm_mul,norm_pow,hz,one_pow,one_mul]
  rw [e1]
  calc
    _ ≤ ∑ n ∈ Finset.range (N%m),‖z^n‖ := norm_sum_le _ _
    _ = (N%m:Nat) := by simp [norm_pow,hz]
    _ ≤ _ := by exact_mod_cast (le_of_lt (Nat.mod_lt N hm))

#print axioms finite_root_geometric_bound
end RationalBase
