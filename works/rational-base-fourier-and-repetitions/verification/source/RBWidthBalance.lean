import RBWidthOverlap

open scoped BigOperators
namespace RationalBase.Base

theorem leftCut_commutes_iter (b : Base) (a : Nat) (y : Int) :
    b.leftIter a (b.leftCut y)=b.leftIter (a+1) y := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change b.leftCut (b.leftIter a (b.leftCut y)) =
      b.leftCut (b.leftIter (a+1) y)
    rw [ih]

theorem interval_width_telescope (b : Base) (a l : Nat) (x : Int) :
    ∑ j ∈ Finset.range l,b.inverseWidth a (x+(j:Int)) =
      b.leftIter a (x+(l:Int))-b.leftIter a x := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ,ih]
    unfold inverseWidth
    push_cast
    rw [show x+((l:Int)+1) = x+(l:Int)+1 by omega]
    omega

/-- Each integer y in [C(z),C(z+1)) contributes all W_a(y)
ancestors of y to the next-level weight at z. -/
theorem true_width_balance (b : Base) (a : Nat) (z : Int) :
    ∑ j ∈ Finset.range (b.leftCut (z+1)-b.leftCut z).toNat,
        b.inverseWidth a (b.leftCut z+(j:Int)) = b.inverseWidth (a+1) z := by
  have hpos := b.leftCut_strict (show z<z+1 by omega)
  have hm : ((b.leftCut (z+1)-b.leftCut z).toNat:Int)=b.leftCut (z+1)-b.leftCut z :=
    (Int.ofNat_toNat _).trans (max_eq_left (by omega))
  rw [b.interval_width_telescope,hm,
    show b.leftCut z+(b.leftCut (z+1)-b.leftCut z)=b.leftCut (z+1) by omega,
      b.leftCut_commutes_iter, b.leftCut_commutes_iter]
  rfl

def signedDigit (b : Base) (x : Int) : Int := (b.q:Int)*x%(b.p:Int)

theorem signed_euclidean (b : Base) (x : Int) :
    (b.q:Int)*x=(b.p:Int)*b.quotientZ x+b.signedDigit x := by
  unfold signedDigit quotientZ
  have h := Int.emod_add_mul_ediv ((b.q:Int)*x) (b.p:Int)
  omega

theorem signedDigit_bounds (b : Base) (x : Int) : 0≤b.signedDigit x ∧ b.signedDigit x<(b.p:Int) := by
  have hp : 0<(b.p:Int) := by have := b.p_pos; omega
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp⟩

/-- A lifted residue x together with a valid digit d represents an incoming
branch to z exactly when x is congruent to a genuine integer parent y
having quotient z and low digit d. -/
theorem branch_is_true_inverse (b : Base) (a : Nat) (x z d : Int)
    (d0 : 0≤d) (dp : d<(b.p:Int)) :
    ((b.q:Int)^(a+1) ∣ (b.q:Int)*x-d-(b.p:Int)*z) ↔
       ∃ y:Int, b.leftCut z≤y ∧ y<b.leftCut (z+1) ∧
        b.signedDigit y=d ∧ ((b.q:Int)^a ∣ x-y) := by
  constructor
  · rintro ⟨t,ht⟩
    let y := x-(b.q:Int)^a*t
    have he : (b.q:Int)*y=(b.p:Int)*z+d := by
      dsimp [y]
      rw [Int.mul_sub,← Int.mul_assoc,← Int.pow_succ']
      omega
    have hp : 0<(b.p:Int) := by have := b.p_pos; omega
    have hquot : b.quotientZ y=z := by
      have h1 : z≤b.quotientZ y := by
        unfold quotientZ
        apply (Int.le_ediv_iff_mul_le hp).2
        rw [Int.mul_comm z,he]
        omega
      have h2 : b.quotientZ y<z+1 := by
        unfold quotientZ
        apply (Int.ediv_lt_iff_lt_mul hp).2
        rw [Int.add_mul,Int.one_mul,Int.mul_comm z,he]
        omega
      omega
    have hdigit : b.signedDigit y=d := by
      have h := b.signed_euclidean y
      rw [hquot] at h
      omega
    have hx := (b.parentZ_fiber 1 y z).mp hquot
    exact ⟨y,hx.1,hx.2,hdigit,⟨t,by dsimp [y]; omega⟩⟩
  · rintro ⟨y,hy,hy',hd,⟨t,ht⟩⟩
    have hq : b.quotientZ y=z := (b.parentZ_fiber 1 y z).mpr ⟨hy,hy'⟩
    have h := b.signed_euclidean y
    rw [hq,hd] at h
    have hx : x=y+(b.q:Int)^a*t := by omega
    refine ⟨t,?_⟩
    rw [hx,Int.mul_add,← Int.mul_assoc,← Int.pow_succ',h]
    omega

#print axioms true_width_balance
#print axioms branch_is_true_inverse
end RationalBase.Base

