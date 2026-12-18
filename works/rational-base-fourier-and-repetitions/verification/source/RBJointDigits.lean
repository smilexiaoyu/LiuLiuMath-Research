import RBDigitKernel
import RBParity

namespace RationalBase
namespace Base

/-- Numerator of the finite low-digit cut; the exact identity includes the
actual integer parent term, rather than dropping a tail at finite depth. -/
def prefixNumerator (b : Base) : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, n => b.q^d*b.digit n + b.p*prefixNumerator b d (b.quotient n)

theorem prefix_numerator_identity (b : Base) (d n : Nat) :
    b.q^d*n=b.p^d*b.parent d n+b.prefixNumerator d n := by
  induction d generalizing n with
  | zero => simp [parent,prefixNumerator]
  | succ d ih =>
    calc
      b.q^(d+1)*n = b.q^d*(b.q*n) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ = b.p*(b.q^d*b.quotient n)+b.q^d*b.digit n := by
        rw [← b.euclidean n, Nat.mul_add, Nat.mul_left_comm (b.q^d) b.p]
      _ = _ := by
        rw [ih (b.quotient n), Nat.mul_add]
        simp only [parent,prefixNumerator,Nat.pow_succ, Nat.mul_assoc]
        rw [Nat.mul_left_comm b.p (b.p^d), Nat.add_assoc,
          Nat.add_comm (b.p*b.prefixNumerator d (b.quotient n))]

theorem prefix_eq_implies_numerator_eq (b : Base) (d n n' : Nat)
    (h : b.prefixDigits d n=b.prefixDigits d n') :
    b.prefixNumerator d n=b.prefixNumerator d n' := by
  induction d generalizing n n' with
  | zero => rfl
  | succ d ih =>
    simp only [prefixDigits,List.cons.injEq] at h
    simp only [prefixNumerator,h.1,ih _ _ h.2]

theorem prefix_eq_implies_cross (b : Base) (d n n' : Nat)
    (h : b.prefixDigits d n=b.prefixDigits d n') :
    b.q^d*n+b.p^d*b.parent d n'=b.q^d*n'+b.p^d*b.parent d n := by
  have hh := b.prefix_eq_implies_numerator_eq d n n' h
  have ha := b.prefix_numerator_identity d n
  have hb := b.prefix_numerator_identity d n'
  omega

/-- Carry elimination compares the actual rooted digit-removal paths, for
every depth and every nonnegative displacement. -/
theorem parent_carry_eq (b : Base) (d n c : Nat) :
    b.parent d (n+c)=b.parent d n + b.carryAlong (b.prefixDigits d n) c := by
  induction d generalizing n c with
  | zero => rfl
  | succ d ih =>
    simp only [parent, prefixDigits, carryAlong]
    rw [(b.carry_exact n c).1,ih]

end Base

def baseThreeHalves : Base := ⟨3,2,by decide,by decide⟩

theorem normalized_eq_digitSum_mod_two (n : Nat) :
    normalized n=baseThreeHalves.digitSum n%2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [normalized_step n, baseThreeHalves.digitSum_step n]
    by_cases h : n=0
    · subst n
      simp [baseThreeHalves, normalized_zero, Base.digitSum_zero, Base.quotient, Base.digit]
    · change ((2*n)%3 + normalized ((2*n)/3))%2 =
        ((2*n)%3 + baseThreeHalves.digitSum ((2*n)/3))%2
      rw [ih ((2*n)/3) (by omega)]
      omega

#print axioms Base.prefix_numerator_identity
#print axioms Base.parent_carry_eq
#print axioms normalized_eq_digitSum_mod_two

end RationalBase

