import RBPathPhase
import RBPathExpansion
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators

namespace RationalBase.Base

theorem actualDigitPath_stride (b : Base) (d n j : Nat) :
    b.actualDigitPath d (n+b.p^d*j)=b.actualDigitPath d n := by
  induction d generalizing n j with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm (b.p^d) b.p]
    simp only [actualDigitPath,b.digit_stride,b.quotient_stride]
    rw [Nat.mul_left_comm b.q (b.p^d),ih]

theorem parentZ_nat_eq (b : Base) (d n : Nat) : b.parentZ d n=(b.parent d n:Int) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    change b.parentZ d (((b.q:Int)*(n:Int))/(b.p:Int))=(b.parent d (b.quotient n):Int)
    rw [← ih]
    congr 1

theorem parent_lt_power (b : Base) (d n : Nat) (hn : n<b.p^d) : b.parent d n<b.q^d := by
  have E : b.leftIter d (b.q^d:Nat)= (b.p^d:Nat) := by
    have hh := b.leftIter_stride d 0 1
    simpa only [zero_add,b.leftIter_zero,mul_one,Int.natCast_pow] using hh
  by_contra h
  have hq : ((b.q^d:Nat):Int)≤(b.parent d n:Int) := by exact_mod_cast Nat.le_of_not_gt h
  rw [← b.parentZ_nat_eq] at hq
  have hu := (b.parent_leftIter_adjunction d (n:Int) (b.q^d:Nat)).mp hq
  rw [E] at hu
  exact (not_le_of_gt hn) (by exact_mod_cast hu)

noncomputable def actualLowPathEquiv (b : Base) (hc : Nat.Coprime b.p b.q) (d : Nat) :
    Fin (b.p^d) ≃ b.DigitPath d := by
  let f (n : Fin (b.p^d)) := b.actualDigitPath d n.val
  have inj : Function.Injective f := by
    intro n m h
    have hnm := congrArg (b.pathNumerator d) h
    change b.pathNumerator d (b.actualDigitPath d n.val) =
      b.pathNumerator d (b.actualDigitPath d m.val) at hnm
    rw [b.actualDigitPath_numerator,b.actualDigitPath_numerator] at hnm
    have b1 := b.prefix_numerator_identity d n.val
    have b2 := b.prefix_numerator_identity d m.val
    have hb : b.q^d*n.val ≡ b.q^d*m.val [MOD b.p^d] := by
      change (b.q^d*n.val)%(b.p^d)=(b.q^d*m.val)%(b.p^d)
      simp only [b1,b2,hnm,Nat.mul_add_mod_self_left]
    have he := Nat.ModEq.cancel_left_of_coprime (hc.pow d d) hb
    change n.val%(b.p^d)=m.val%(b.p^d) at he
    rw [Nat.mod_eq_of_lt n.isLt,Nat.mod_eq_of_lt m.isLt] at he
    exact Fin.ext he
  have card : Fintype.card (Fin (b.p^d))=Fintype.card (b.DigitPath d) := by
    rw [Fintype.card_fin,b.card_digitPath]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩)

def startResidue (b : Base) : b.Residues 0 := ⟨0,by simp⟩

theorem actual_branch_parent_base (b : Base) (hc : Nat.Coprime b.p b.q) (d : Nat)
    (n : Fin (b.p^d)) :
    (b.branchPath hc 0 d b.startResidue (b.actualLowPathEquiv hc d n)).val=b.parent d n.val := by
  let z := b.branchPath hc 0 d b.startResidue (b.actualDigitPath d n.val)
  have hv := b.actualPath_compatible hc 0 d n.val b.startResidue
  change (b.q:Int)^(0+d) ∣ ((b.q:Int)^d*0-(b.prefixNumerator d n.val:Int))-(b.p:Int)^d*(z.val:Int) at hv
  rw [mul_zero,zero_sub] at hv
  rw (occs := .pos [1]) [Nat.zero_add] at hv
  change (b.q:Int)^d ∣ -(b.prefixNumerator d n.val:Int)-(b.p:Int)^d*(z.val:Int) at hv
  have he : (b.q:Int)^d*(n.val:Int) = (b.p:Int)^d*(b.parent d n.val:Int)+(b.prefixNumerator d n.val:Int) := by
    exact_mod_cast b.prefix_numerator_identity d n.val
  obtain ⟨u,hu⟩ := hv
  have hh : (b.q:Int)^d ∣ (b.p:Int)^d*((z.val:Int)-(b.parent d n.val:Int)) := by
    refine ⟨-u-(n.val:Int),?_⟩
    rw [mul_sub,mul_sub,mul_neg]
    omega
  have hh' : ((b.p^d*b.parent d n.val:Nat):Int) ≡ ((b.p^d*z.val:Nat):Int) [ZMOD ((b.q^d:Nat):Int)] := by
    apply Int.modEq_iff_dvd.mpr
    push_cast
    rw [←mul_sub]
    exact hh
  have hn := Nat.ModEq.cancel_left_of_coprime (hc.pow d d).symm
    (Int.natCast_modEq_iff.mp hh')
  change b.parent d n.val%(b.q^d)=z.val%(b.q^d) at hn
  have hz : z.val<b.q^d := by simpa only [Nat.zero_add] using z.isLt
  rw [Nat.mod_eq_of_lt (b.parent_lt_power d n.val n.isLt),Nat.mod_eq_of_lt hz] at hn
  exact hn.symm

theorem pathPayload_with_tail (b : Base) (d n : Nat) :
    (n:ℚ)=b.pathValue d (b.actualDigitPath d n)+((b.p:ℚ)/(b.q:ℚ))^d*(b.parent d n:ℚ) := by
  have hn : (b.q:ℚ)^d*(n:ℚ)=(b.p:ℚ)^d*(b.parent d n:ℚ)+(b.prefixNumerator d n:ℚ) := by
    exact_mod_cast b.prefix_numerator_identity d n
  have hq : (b.q:ℚ)^d≠0 := pow_ne_zero _ (by exact_mod_cast (ne_of_gt b.q_pos))
  rw [pathValue,b.actualDigitPath_numerator,div_pow]
  apply (mul_right_cancel₀ hq)
  field_simp [hq]
  nlinarith only [hn]

#print axioms actualLowPathEquiv
#print axioms actual_branch_parent_base
#print axioms pathPayload_with_tail
end RationalBase.Base
