import RBStationary
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.Basic

open scoped BigOperators
namespace RationalBase.Base

abbrev Residues (b : Base) (a : Nat) := Fin (b.q^a)



noncomputable def atomWeight (b : Base) (a : Nat) (x : b.Residues a) : ℝ :=
  (b.inverseWidth a (x.val:Int):ℝ)/(b.p:ℝ)^a

theorem leftIter_zero (b : Base) (a : Nat) : b.leftIter a 0=0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [leftIter,ih,b.leftCut_zero]

theorem atomWeight_nonnegative (b : Base) (a : Nat) (x : b.Residues a) :
    0≤b.atomWeight a x := by
  unfold atomWeight
  have hp : 0<(b.p:ℝ) := Nat.cast_pos.mpr b.p_pos
  have h := b.inverseWidth_pos a (x.val:Int)
  exact div_nonneg (by exact_mod_cast le_of_lt h) (pow_nonneg (le_of_lt hp) _)

theorem atomWeight_normalized (b : Base) (a : Nat) :
    ∑ x : b.Residues a, b.atomWeight a x=1 := by
  unfold atomWeight
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have ht : ∑ x : b.Residues a,b.inverseWidth a (x.val:Int)=(b.p:Int)^a := by
    calc
      _ = ∑ j ∈ Finset.range (b.q^a),b.inverseWidth a (j:Int) :=
        Fin.sum_univ_eq_sum_range (fun j : Nat => b.inverseWidth a (j:Int)) _
      _ = _ := by
        have h := b.interval_width_telescope a (b.q^a) 0
        simp only [Int.zero_add,Int.natCast_pow] at h
        rw [h,← Int.zero_add ((b.q:Int)^a), ← Int.mul_one ((b.q:Int)^a),
            b.leftIter_stride, b.leftIter_zero, Int.zero_add,Int.mul_one,Int.sub_zero]
  have ht' : ∑ x : b.Residues a,(b.inverseWidth a (x.val:Int):ℝ)=(b.p:ℝ)^a := by exact_mod_cast ht
  rw [ht',mul_inv_cancel₀]
  exact pow_ne_zero _ (ne_of_gt (show 0<(b.p:ℝ) from Nat.cast_pos.mpr b.p_pos))

private theorem coprime_p_q_power_succ (b : Base) (hc : Nat.Coprime b.p b.q) (a : Nat) :
    Nat.Coprime b.p (b.q^(a+1)) := (Nat.coprime_pow_right_iff (n:=a+1) (by omega) _ _).mpr hc

private theorem nonzero_q_power (b : Base) (a : Nat) : b.q^a≠0 :=
  pow_ne_zero _ (ne_of_gt b.q_pos)

private def nextInverse (b : Base) (hc : Nat.Coprime b.p b.q) (a : Nat) :
    Units (ZMod (b.q^(a+1))) := ZMod.unitOfCoprime b.p (b.coprime_p_q_power_succ hc a)

private noncomputable def nextRaw (b : Base) (hc : Nat.Coprime b.p b.q) (a : Nat)
    (x : b.Residues a) (d : Fin b.p) : ZMod (b.q^(a+1)) :=
  ((b.q:ZMod _)*(x.val:ZMod _)-(d.val:ZMod _)) * (↑(b.nextInverse hc a)⁻¹ : ZMod _)

/-- φ_d(x) is a genuine residue modulo q^(a+1), using p as a unit. -/
noncomputable def nextBranch (b : Base) (hc : Nat.Coprime b.p b.q) (a : Nat)
    (x : b.Residues a) (d : Fin b.p) : b.Residues (a+1) := by
  letI : NeZero (b.q^(a+1)) := ⟨b.nonzero_q_power _⟩
  exact ⟨(b.nextRaw hc a x d).val,ZMod.val_lt _⟩

theorem nextBranch_eq_iff (b : Base) (hc : Nat.Coprime b.p b.q) (a : Nat)
    (x : b.Residues a) (d : Fin b.p) (z : b.Residues (a+1)) :
    b.nextBranch hc a x d=z ↔
      ((b.q:Int)^(a+1)∣(b.q:Int)*(x.val:Int)-(d.val:Int)-(b.p:Int)*(z.val:Int)) := by
  let M := b.q^(a+1)
  let _ : NeZero M := ⟨b.nonzero_q_power _⟩
  let u := b.nextInverse hc a
  let f : ZMod M := (b.q:ZMod M)*(x.val:ZMod M)-(d.val:ZMod M)
  let v := b.nextRaw hc a x d
  have hu : (↑u:ZMod M)=(b.p:ZMod M) := ZMod.coe_unitOfCoprime _ _
  have hm : (↑u⁻¹:ZMod M)*(↑u:ZMod M)=1 := by simp
  have hm' : (↑u:ZMod M)*(↑u⁻¹:ZMod M)=1 := by simp
  have hv : v=f*(↑u⁻¹:ZMod M) := rfl
  have hmul : (b.p:ZMod M)*v=f := by
    rw [hv,←hu]
    calc
      _ = f*((↑u:ZMod M)*(↑u⁻¹:ZMod M)) := by ring
      _ = f := by rw [hm',mul_one]
  have vcast : ((b.nextBranch hc a x d).val:ZMod M)=v :=
    ZMod.natCast_zmod_val v
  have iff0 :
      ((b.q:Int)^(a+1)∣(b.q:Int)*(x.val:Int)-(d.val:Int)-(b.p:Int)*(z.val:Int)) ↔
        f-(b.p:ZMod M)*(z.val:ZMod M)=0 := by
    have hh := ZMod.intCast_zmod_eq_zero_iff_dvd
      ((b.q:Int)*(x.val:Int)-(d.val:Int)-(b.p:Int)*(z.val:Int)) M
    push_cast at hh
    exact hh.symm
  rw [iff0, sub_eq_zero]
  constructor
  · intro he
    rw [he] at vcast
    rw [vcast,hmul]
  · intro he
    have hz : v=(z.val:ZMod M) := by
      calc
        v = (↑u⁻¹:ZMod M)*((b.p:ZMod M)*v) := by rw [←hu,←mul_assoc,hm,one_mul]
        _ = (↑u⁻¹:ZMod M)*((b.p:ZMod M)*(z.val:ZMod M)) := by rw [hmul,he]
        _ = _ := by rw [←hu,←mul_assoc,hm,one_mul]
    apply Fin.ext
    change v.val=z.val
    rw [hz]
    exact ZMod.val_natCast_of_lt z.isLt

#print axioms atomWeight_normalized
#print axioms nextBranch_eq_iff
end RationalBase.Base

