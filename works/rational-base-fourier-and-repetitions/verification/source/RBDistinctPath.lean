import RBPathPhase
namespace RationalBase.Base

theorem terminating_path_distinct (b : Base) (D v k : Nat) (hk : 0<k)
    (hl : b.parent D v=0) (hr : b.parent D (v+k)=0) :
    b.actualDigitPath D v ≠ b.actualDigitPath D (v+k) := by
  intro h
  have he := congrArg (b.pathNumerator D) h
  rw [b.actualDigitPath_numerator,b.actualDigitPath_numerator,
    (b.terminating_cut_recovers_integer_sum D v hl).2,
    (b.terminating_cut_recovers_integer_sum D (v+k) hr).2] at he
  have hn : v=v+k := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos b.q_pos) he
  omega


#print axioms terminating_path_distinct
end RationalBase.Base
