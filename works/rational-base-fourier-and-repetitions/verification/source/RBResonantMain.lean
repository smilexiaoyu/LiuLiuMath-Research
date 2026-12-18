import RBGeomFilter
import RBPrimitiveRoot
import Mathlib.Data.Nat.GCD.Basic

open scoped BigOperators

namespace RationalBase

theorem admissible_root_indices (m H a j : Nat) :
    (m ∣ j*H ∧ m ∣ j*a) ↔ m ∣ j*Nat.gcd H (Nat.gcd m a) := by
  constructor
  · rintro ⟨hH,ha⟩
    have hm : m∣j*m := dvd_mul_left _ _
    have h1 := Nat.dvd_gcd hm ha
    rw [Nat.gcd_mul_left] at h1
    have h2 := Nat.dvd_gcd hH h1
    rwa [Nat.gcd_mul_left] at h2
  · intro h
    refine ⟨h.trans (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)),?_⟩
    exact h.trans (Nat.mul_dvd_mul_left _ (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))

theorem primitive_resonances_sum {m : Nat} (hm : 0<m) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (H a : Nat) (j0 : Int) :
    let g := Nat.gcd H (Nat.gcd m a)
    (∑ j ∈ (Finset.range m).filter (fun j => (z^j)^H=1 ∧ (z^j)^a=1),z^(j0*(j:Int))) =
      if (g:Int)∣j0 then (g:ℂ) else 0 := by
  classical
  let g := Nat.gcd H (Nat.gcd m a)
  have hgm : g∣m := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  obtain ⟨u,hu⟩ := hgm
  have hg : 0<g := Nat.pos_of_dvd_of_pos (show g∣m from ⟨u,hu⟩) hm
  have hu0 : 0<u := by
    by_contra h
    have he : u=0 := Nat.eq_zero_of_not_pos h
    rw [he,Nat.mul_zero] at hu
    omega
  have hr (j : Nat) : ((z^j)^H=1 ∧ (z^j)^a=1) ↔ u∣j := by
    rw [←pow_mul,←pow_mul,hz.pow_eq_one_iff_dvd,hz.pow_eq_one_iff_dvd,admissible_root_indices]
    change m∣j*g ↔ u∣j
    rw [hu,Nat.mul_comm j g,Nat.mul_dvd_mul_iff_left hg]
  have hg' : m/u=g := by rw [hu,Nat.mul_div_cancel _ hu0]
  have hroot : IsPrimitiveRoot (z^u) g := by
    have hdu : u∣m := ⟨g,by rw [hu,Nat.mul_comm]⟩
    simpa only [hg'] using hz.pow_of_dvd (Nat.ne_of_gt hu0) hdu
  have he : (∑ j ∈ (Finset.range m).filter (fun j => (z^j)^H=1 ∧ (z^j)^a=1),z^(j0*(j:Int))) =
      ∑ k ∈ Finset.range g,(z^u)^(j0*(k:Int)) := by
    symm
    refine Finset.sum_bij (fun k _ => u*k) ?_ ?_ ?_ ?_
    · intro k hk
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_,(hr _).mpr (dvd_mul_right u k)⟩
      rw [hu,Nat.mul_comm g u]
      exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk) hu0
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hu0 h
    · intro j hj
      obtain ⟨hj0,hj1⟩ := Finset.mem_filter.mp hj
      obtain ⟨k,rfl⟩ := (hr j).mp hj1
      refine ⟨k,Finset.mem_range.mpr ?_,rfl⟩
      have hq := Finset.mem_range.mp hj0
      rw [hu,Nat.mul_comm g u] at hq
      exact Nat.lt_of_mul_lt_mul_left hq
    · intro k _
      rw [←zpow_natCast,←zpow_mul]
      congr 1
      push_cast
      ring
  change _=if (g:Int)∣j0 then (g:ℂ) else 0
  rw [he,primitive_root_filter_sum hroot]

#print axioms primitive_resonances_sum
end RationalBase
