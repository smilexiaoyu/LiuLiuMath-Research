import RBKilledStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace RationalBase.Base

theorem killed_transform_contracts (b : Base) (k H m : Nat)
    (f : JointState k H m→ℚ) (M : ℚ) (hf : ∀ u, |f u|≤M) (u : JointState k H m) :
    |(((b.killedStep k H m)^(H+1)) f) u|≤(1-((b.p:ℚ)^(H+1))⁻¹)*M := by
  classical
  let D := H+1
  let z := b.zeroPath D
  let P : ℚ := (b.p:ℚ)^D
  have hP : 0<P := pow_pos (Nat.cast_pos.mpr b.p_pos) _
  have MM : 0≤M := (abs_nonneg (f u)).trans (hf u)
  let K (w : b.DigitPath D) :=
    if jointAbsorbed (b.stoppingRun k H m (b.pathFinList D w) u)
    then (0:ℚ) else f (b.stoppingRun k H m (b.pathFinList D w) u)
  have hz0 : jointAbsorbed (b.stoppingRun k H m (b.pathFinList D z) u) := by
    change jointAbsorbed (b.stoppingRun k H m (b.pathFinList D (b.zeroPath D)) u)
    rw [b.zeroPath_list,show D=H+1 from rfl,List.replicate_add,b.stoppingRun_append]
    have hs := b.stopping_zero_absorbs k H m u
    rw [b.stoppingRun_freeze k H m _ _ hs]
    exact hs
  have hKz : K z=0 := by dsimp [K]; simp only [hz0,ite_true]
  have hbound (w : b.DigitPath D) : |K w|≤M := by
    unfold K
    split_ifs
    · simpa only [abs_zero] using MM
    · exact hf _
  have he : ∑ w : b.DigitPath D,K w =
      ∑ w ∈ (Finset.univ.erase z),K w := by
    have hh := Finset.sum_erase_add (s := Finset.univ) (f := K) (Finset.mem_univ z)
    rw [hKz,add_zero] at hh
    exact hh.symm
  have hN : (Finset.univ.erase z).card=b.p^D-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z),Finset.card_univ,b.card_digitPath]
  have hs : |∑ w : b.DigitPath D,K w|≤(P-1)*M := by
    rw [he]
    calc
      _ ≤ ∑ w ∈ (Finset.univ.erase z),|K w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ (Finset.univ.erase z),M := Finset.sum_le_sum (fun w _ => hbound w)
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,hN,Nat.cast_sub (Nat.pow_pos b.p_pos),
          Nat.cast_pow,Nat.cast_one]
  rw [b.killed_transform_paths]
  change |P⁻¹ * ∑ w : b.DigitPath D,K w|≤(1-P⁻¹)*M
  rw [abs_mul,abs_of_nonneg (le_of_lt (inv_pos.mpr hP))]
  exact (mul_le_mul_of_nonneg_left hs (le_of_lt (inv_pos.mpr hP))).trans_eq (by
    rw [←mul_assoc,mul_sub,inv_mul_cancel₀ (ne_of_gt hP),mul_one])

theorem joint_killed_resolvent (b : Base) (k H m : Nat) [NeZero m] :
    Function.Bijective (1-b.killedStep k H m : Module.End ℚ (JointState k H m→ℚ)) := by
  have hP : 0<((b.p:ℚ)^(H+1)) := pow_pos (Nat.cast_pos.mpr b.p_pos) _
  have hα : (1-((b.p:ℚ)^(H+1))⁻¹)<1 := sub_lt_self _ (inv_pos.mpr hP)
  have : Nonempty (JointState k H m) := ⟨(fun _=>⟨0,Nat.succ_pos _⟩,fun _=>0)⟩
  exact rational_resolvent_of_killed_contraction (b.killedStep k H m) (H+1)
    (1-((b.p:ℚ)^(H+1))⁻¹) hα (b.killed_transform_contracts k H m)

#print axioms joint_killed_resolvent
end RationalBase.Base
