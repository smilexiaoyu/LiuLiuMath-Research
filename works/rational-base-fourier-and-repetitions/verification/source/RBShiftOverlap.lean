import RBFiniteBranch
import RBWidthOverlap
import Mathlib.Algebra.Group.Equiv.Defs

open scoped BigOperators

namespace RationalBase.Base

noncomputable def residueShift (b : Base) (a k : Nat) : b.Residues a ≃ b.Residues a := by
  letI : NeZero (b.q^a) := ⟨pow_ne_zero _ (ne_of_gt b.q_pos)⟩
  let e : b.Residues a ≃ ZMod (b.q^a) := (ZMod.finEquiv _).toEquiv
  exact e.trans ((Equiv.addRight (k : ZMod (b.q^a))).trans e.symm)

private theorem finEquiv_coe (M : Nat) [NeZero M] (x : Fin M) :
    ZMod.finEquiv M x=(x.val:ZMod M) := by
  cases M with
  | zero => exact x.elim0
  | succ n =>
    change (show ZMod (n+1) from x) = _
    exact (ZMod.natCast_zmod_val (show ZMod (n+1) from x)).symm

theorem residueShift_congruence (b : Base) (a k : Nat) (x : b.Residues a) :
    ((b.q:Int)^a ∣ ((b.residueShift a k x).val:Int)-(x.val:Int)-(k:Int)) := by
  let _ : NeZero (b.q^a) := ⟨pow_ne_zero _ (ne_of_gt b.q_pos)⟩
  let e : b.Residues a ≃ ZMod (b.q^a) := (ZMod.finEquiv _).toEquiv
  have hex : e (b.residueShift a k x)= e x+(k:ZMod (b.q^a)) := by
    change e (e.symm (e x+(k:ZMod (b.q^a))))=_
    rw [e.apply_symm_apply]
  change ZMod.finEquiv _ (b.residueShift a k x) = ZMod.finEquiv _ x+(k:ZMod (b.q^a)) at hex
  rw [finEquiv_coe,finEquiv_coe] at hex
  rw [← Int.natCast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [hex]
  ring

noncomputable def atomOverlap (b : Base) (a k : Nat) (x : b.Residues a) : ℝ :=
  min (b.atomWeight a x) (b.atomWeight a (b.residueShift a k x))

theorem atomOverlap_nonnegative (b : Base) (a k : Nat) (x : b.Residues a) :
    0≤b.atomOverlap a k x :=
  le_min (b.atomWeight_nonnegative a x) (b.atomWeight_nonnegative a (b.residueShift a k x))

theorem atomOverlap_le_first (b : Base) (a k : Nat) (x : b.Residues a) :
    b.atomOverlap a k x≤b.atomWeight a x := min_le_left _ _

theorem atomOverlap_le_second (b : Base) (a k : Nat) (x : b.Residues a) :
    b.atomOverlap a k x≤b.atomWeight a (b.residueShift a k x) := min_le_right _ _

theorem atomWeight_as_width (b : Base) (a : Nat) (x : b.Residues a) :
    (b.q:ℝ)^a*b.atomWeight a x=b.widthWeight a (x.val:Int) := by
  unfold atomWeight widthWeight
  rw [mul_div_assoc]

theorem atomWeight_shift_as_width (b : Base) (a k : Nat) (x : b.Residues a) :
    (b.q:ℝ)^a*b.atomWeight a (b.residueShift a k x)=b.widthWeight a ((x.val:Int)+(k:Int)) := by
  have h := b.residueShift_congruence a k x
  obtain ⟨t,ht⟩ := h
  have e : ((b.residueShift a k x).val:Int)=(x.val:Int)+(k:Int)+(b.q:Int)^a*t := by omega
  rw [b.atomWeight_as_width, e]
  unfold widthWeight
  rw [b.inverseWidth_period]

/-- All the min-overlaps in the actual residue system have aggregate mass
bounded below by the canonical width estimate. -/
theorem atomOverlap_sum_bound (b : Base) (a J : Nat) (x : b.Residues a) :
    (((J:ℝ)-b.widthBound)/(1+b.widthBound))*b.atomWeight a x ≤
      ∑ j : Fin J,b.atomOverlap a (j.val+1) x := by
  let Q := (b.q:ℝ)^a
  have hQ : 0<Q := pow_pos (Nat.cast_pos.mpr b.q_pos) _
  apply (mul_le_mul_iff_of_pos_left hQ).mp
  rw [Finset.mul_sum,mul_left_comm Q,b.atomWeight_as_width]
  have h := b.width_overlap a J (x.val:Int)
  have he (k : Nat) :
      Q*b.atomOverlap a (k+1) x =
        min (b.widthWeight a (x.val:Int)) (b.widthWeight a ((x.val:Int)+(k:Int)+1)) := by
    unfold atomOverlap
    rw [mul_min_of_nonneg _ _ (le_of_lt hQ),
       b.atomWeight_as_width, b.atomWeight_shift_as_width, Int.natCast_succ]
    rw [Int.add_assoc]
  simp_rw [he]
  exact h.trans_eq
    (Fin.sum_univ_eq_sum_range (fun k : Nat => min (b.widthWeight a (x.val:Int))
      (b.widthWeight a ((x.val:Int)+(k:Int)+1))) J).symm

#print axioms residueShift_congruence
#print axioms atomOverlap_sum_bound

end RationalBase.Base
