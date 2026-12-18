import RBJointPayoff
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace RationalBase.Base

theorem harmonic_iterate_fixed (b : Base) (k H m d : Nat) (f : JointState k H m→ℚ)
    (h : b.fullStep k H m f=f) :
    ((b.fullStep k H m)^d) f=f := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow_succ,mul_apply_eq_comp,h,ih]

/-- A maximum-principle proof of positivity: an actual all-zero D-word
always hits the prescribed nonnegative values on the absorbing boundary. -/
theorem harmonic_boundary_nonnegative (b : Base) (k H m : Nat) [NeZero m]
    (f : JointState k H m→ℚ) (hf : b.fullStep k H m f=f)
    (hb : ∀u,jointAbsorbed u→0≤f u) (u : JointState k H m) : 0≤f u := by
  classical
  let E := b.fullStep k H m
  have hP : 0<(b.p:ℚ)^H := pow_pos (Nat.cast_pos.mpr b.p_pos) _
  obtain ⟨v,_,hV⟩ := Finset.exists_min_image
    (Finset.univ : Finset (JointState k H m)) f ⟨u,Finset.mem_univ u⟩
  have hmin (u' : JointState k H m) : f v≤f u' := hV u' (Finset.mem_univ _)
  suffices 0≤f v from this.trans (hmin u)
  by_contra! h
  let L (w : b.DigitPath H) := f (b.stoppingRun k H m (b.pathFinList H w) v)
  have hzero : 0≤L (b.zeroPath H) := by
    unfold L
    rw [b.zeroPath_list]
    exact hb _ (b.stopping_zero_absorbs k H m v)
  have hs : (∑ _w : b.DigitPath H,f v) < ∑ w,L w :=
    Finset.sum_lt_sum (fun w _ => hmin _) ⟨b.zeroPath H,Finset.mem_univ _,h.trans_le hzero⟩
  rw [Finset.sum_const,Finset.card_univ,b.card_digitPath,nsmul_eq_mul,Nat.cast_pow] at hs
  have he := b.full_transform_paths k H m H f v
  rw [b.harmonic_iterate_fixed k H m H f hf] at he
  change f v=((b.p:ℚ)^H)⁻¹*∑ w,L w at he
  have hh : (b.p:ℚ)^H*f v=∑ w,L w := by
    rw [he,←mul_assoc,mul_inv_cancel₀ (ne_of_gt hP),one_mul]
  exact lt_irrefl _ (hs.trans_eq hh.symm)

theorem harmonic_actual_occurrence_positive (b : Base) (k H m : Nat) [NeZero m]
    (target : Fin k→ZMod m) (i : Fin k) (u : JointState k H m) (n : Nat)
    (hx : b.jointPatternAt u target n)
    (f : JointState k H m→ℚ) (hf : b.fullStep k H m f=f)
    (hb : ∀v,jointAbsorbed v→f v=uniformResiduePayoff target i v) : 0<f u := by
  classical
  have hm : 0<m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hF : ∀ v,0≤f v := fun v=>b.harmonic_boundary_nonnegative k H m f hf
    (fun a h=> (hb a h).symm ▸ (uniformResiduePayoff_bounds hm target i a).1) v
  let d := n+H
  let w := b.actualDigitPath d n
  let v := b.stoppingRun k H m (b.pathFinList d w) u
  have hV : jointAbsorbed v := by
    change jointAbsorbed (b.stoppingRun k H m (b.pathFinList d (b.actualDigitPath d n)) u)
    rw [b.pathFinList_actual]
    apply b.stopping_prefix_witness k H m d n u
    intro j
    have h := (u.1 j).isLt
    dsimp [d]
    omega
  have hreq : commonResidueRequest target v.2 i := by
    intro j
    have hdiff := b.stopping_actual_differences k H m d n u (by
      rw [←b.pathFinList_actual]
      exact hV) j i
    rw [hx j,hx i] at hdiff
    have hdiff' : v.2 j-v.2 i=target j-target i := by
      change (b.stoppingRun k H m (b.pathFinList d (b.actualDigitPath d n)) u).2 j-
        (b.stoppingRun k H m (b.pathFinList d (b.actualDigitPath d n)) u).2 i=_
      rw [b.pathFinList_actual]
      exact hdiff
    linear_combination -hdiff'
  have hpos : 0<f v := by
    rw [hb v hV,uniformResiduePayoff]
    simp only [hreq,ite_true]
    exact inv_pos.mpr (Nat.cast_pos.mpr hm)
  have hs : 0<∑ w' : b.DigitPath d,f (b.stoppingRun k H m (b.pathFinList d w') u) := by
    apply Finset.sum_pos' (fun j _=>hF _)
    exact ⟨w,Finset.mem_univ _,hpos⟩
  have he := b.full_transform_paths k H m d f u
  rw [b.harmonic_iterate_fixed k H m d f hf] at he
  rw [he]
  exact mul_pos (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr b.p_pos) _)) hs

#print axioms harmonic_boundary_nonnegative
#print axioms harmonic_actual_occurrence_positive
end RationalBase.Base
