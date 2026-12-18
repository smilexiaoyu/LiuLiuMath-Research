import Lean.Elab.Tactic

namespace RationalBase

/-- Observable integer data of the rational base p/q. -/
structure Base where
  p : Nat
  q : Nat
  qtwo : 2 ≤ q
  qltp : q < p

namespace Base

def quotient (b : Base) (n : Nat) := (b.q*n)/b.p

def digit (b : Base) (n : Nat) := (b.q*n)%b.p

theorem p_pos (b : Base) : 0 < b.p := by have := b.qtwo; have := b.qltp; omega

theorem q_pos (b : Base) : 0 < b.q := by have := b.qtwo; omega

theorem euclidean (b : Base) (n : Nat) :
    b.p*b.quotient n+b.digit n=b.q*n := Nat.div_add_mod _ _

theorem digit_lt (b : Base) (n : Nat) : b.digit n<b.p := Nat.mod_lt _ b.p_pos

theorem quotient_lt (b : Base) (n : Nat) (hn : 0<n) : b.quotient n<n := by
  apply (Nat.div_lt_iff_lt_mul b.p_pos).2
  rw [Nat.mul_comm n b.p]
  exact Nat.mul_lt_mul_of_pos_right b.qltp hn

theorem quotient_zero (b : Base) : b.quotient 0=0 := by simp [quotient]

theorem digit_zero (b : Base) : b.digit 0=0 := by simp [digit]

private theorem mul_shift (b : Base) (n j : Nat) :
    b.q*(n+b.p*j)=b.q*n+b.p*(b.q*j) := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b.q b.p, Nat.mul_assoc]

theorem quotient_stride (b : Base) (n j : Nat) :
    b.quotient (n+b.p*j)=b.quotient n+b.q*j := by
  unfold quotient
  rw [b.mul_shift, Nat.add_mul_div_left _ _ b.p_pos]

theorem digit_stride (b : Base) (n j : Nat) :
    b.digit (n+b.p*j)=b.digit n := by
  unfold digit
  rw [b.mul_shift, Nat.add_mul_mod_self_left]

/-- Number of stripped digits is a recurrence parameter, not an extra bound on n. -/
def parent (b : Base) : Nat → Nat → Nat
  | 0, n => n
  | d+1, n => parent b d (b.quotient n)

/-- Least significant digits first, including zeros once the expansion ends. -/
def prefixDigits (b : Base) : Nat → Nat → List Nat
  | 0, _ => []
  | d+1, n => b.digit n :: prefixDigits b d (b.quotient n)

theorem parent_stride (b : Base) (d n j : Nat) :
    b.parent d (n+b.p^d*j)=b.parent d n+b.q^d*j := by
  induction d generalizing n j with
  | zero => simp [parent]
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (b.p^d) b.p]
    change
      b.parent d (b.quotient (n+b.p*(b.p^d*j))) =
        b.parent d (b.quotient n)+b.q^(d+1)*j
    rw [b.quotient_stride, Nat.mul_left_comm b.q (b.p^d),
      ih (b.quotient n) (b.q*j), Nat.pow_succ, Nat.mul_assoc]

theorem prefix_stride (b : Base) (d n j : Nat) :
    b.prefixDigits d (n+b.p^d*j)=b.prefixDigits d n := by
  induction d generalizing n j with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (b.p^d) b.p]
    change
      b.digit (n+b.p*(b.p^d*j)) :: b.prefixDigits d (b.quotient (n+b.p*(b.p^d*j))) =
        b.digit n :: b.prefixDigits d (b.quotient n)
    rw [b.digit_stride, b.quotient_stride, Nat.mul_left_comm b.q (b.p^d), ih]

def digitSum (b : Base) (n : Nat) : Nat :=
  if n=0 then 0 else b.digit n+b.digitSum (b.quotient n)
termination_by n
decreasing_by exact b.quotient_lt _ (by omega)

def orbitMass (b : Base) (n : Nat) : Nat :=
  if n=0 then 0 else b.quotient n+b.orbitMass (b.quotient n)
termination_by n
decreasing_by exact b.quotient_lt _ (by omega)

theorem digitSum_zero (b : Base) : b.digitSum 0=0 := by
  rw [digitSum]
  rfl

theorem orbitMass_zero (b : Base) : b.orbitMass 0=0 := by
  rw [orbitMass]
  rfl

theorem digitSum_step (b : Base) (n : Nat) :
    b.digitSum n=b.digit n+b.digitSum (b.quotient n) := by
  by_cases hn : n=0
  · subst n
    simp [digitSum_zero, digit_zero, quotient_zero]
  · conv => lhs; rw [digitSum]
    simp [hn]

theorem orbitMass_step (b : Base) (n : Nat) :
    b.orbitMass n=b.quotient n+b.orbitMass (b.quotient n) := by
  by_cases hn : n=0
  · subst n
    simp [orbitMass_zero, quotient_zero]
  · conv => lhs; rw [orbitMass]
    simp [hn]

theorem digitSum_total (b : Base) (n : Nat) :
    b.digitSum n + b.p*b.orbitMass n = b.q*n+b.q*b.orbitMass n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n=0
    · subst n
      simp [digitSum_zero, orbitMass_zero]
    · rw [b.digitSum_step n, b.orbitMass_step n, Nat.mul_add, Nat.mul_add]
      have ha := ih (b.quotient n) (b.quotient_lt n (by omega))
      have he := b.euclidean n
      omega

/-- Exact universally quantified obstruction accompanying Theorems 1.1 and 4.1. -/
theorem digitSum_congruence (b : Base) (n : Nat) :
    b.digitSum n % (b.p-b.q)=(b.q*n) % (b.p-b.q) := by
  let w := b.orbitMass n
  have hlt := b.qltp
  have hp : b.q+(b.p-b.q)=b.p := by omega
  have hm : b.p*w=b.q*w+(b.p-b.q)*w := by
    rw [← Nat.add_mul, hp]
  have h0 : b.digitSum n+b.p*w=b.q*n+b.q*w := b.digitSum_total n
  have he : b.digitSum n+(b.p-b.q)*w=b.q*n := by omega
  have hmod := congrArg (fun t => t%(b.p-b.q)) he
  simpa only [Nat.add_mul_mod_self_left] using hmod

def carry (b : Base) (d c : Nat) := (d+b.q*c)/b.p

def shiftedDigit (b : Base) (d c : Nat) := (d+b.q*c)%b.p

theorem carry_exact (b : Base) (n c : Nat) :
    b.quotient (n+c)=b.quotient n+b.carry (b.digit n) c ∧
      b.digit (n+c)=b.shiftedDigit (b.digit n) c := by
  have he : b.q*(n+c)=(b.digit n+b.q*c)+b.p*b.quotient n := by
    rw [Nat.mul_add]
    have := b.euclidean n
    omega
  constructor
  · conv => lhs; unfold quotient; rw [he]
    rw [Nat.add_mul_div_left _ _ b.p_pos, Nat.add_comm] <;> rfl
  · conv => lhs; unfold digit; rw [he]
    rw [Nat.add_mul_mod_self_left] <;> rfl

theorem carry_nonincreasing (b : Base) {d c : Nat} (hd : d<b.p) :
    b.carry d c≤c := by
  have hm : b.q*c≤b.p*c := Nat.mul_le_mul_right _ (Nat.le_of_lt b.qltp)
  have hp : d+b.q*c<(c+1)*b.p := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm c b.p]
    omega
  have hc := (Nat.div_lt_iff_lt_mul b.p_pos).2 hp
  exact Nat.le_of_lt_succ hc

theorem zero_carry_strict (b : Base) {c : Nat} (hc : 0<c) : b.carry 0 c<c := by
  simpa [carry, quotient] using b.quotient_lt c hc

def carryAlong (b : Base) : List Nat → Nat → Nat
  | [], c => c
  | d::ds, c => carryAlong b ds (b.carry d c)

theorem carries_absorb_on_zeros (b : Base) (d c : Nat) (h : c≤d) :
    b.carryAlong (List.replicate d 0) c=0 := by
  induction d generalizing c with
  | zero =>
    have hc : c=0 := by omega
    subst c
    rfl
  | succ d ih =>
    have hc : b.carry 0 c≤d := by
      by_cases h0 : c=0
      · simp [h0, carry]
      · have := b.zero_carry_strict (show 0<c by omega)
        omega
    simpa only [List.replicate_succ, carryAlong] using ih (b.carry 0 c) hc

#print axioms Base.parent_stride
#print axioms Base.prefix_stride
#print axioms Base.digitSum_congruence
#print axioms Base.carry_exact
#print axioms Base.carries_absorb_on_zeros

end Base
end RationalBase

