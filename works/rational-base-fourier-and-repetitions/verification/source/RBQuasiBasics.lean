import RBInverseWidths
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

namespace RationalBase

section
variable {G : Type*} [CommGroup G]

def QuasiPeriod (u : Nat → G) (k : Nat) : Prop := ∃ c:G, ∀ n, u (n+k)=c*u n

theorem quasi_zero (u : Nat → G) : QuasiPeriod u 0 :=
  ⟨1, by simp⟩

theorem quasi_multiple {u : Nat → G} {k : Nat} (h : QuasiPeriod u k) (m : Nat) :
    QuasiPeriod u (k*m) := by
  obtain ⟨c,hc⟩ := h
  induction m with
  | zero => simpa using quasi_zero u
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨c*a,fun n => ?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc, hc, ha, mul_assoc]

theorem quasi_subtract {u : Nat → G} {a b : Nat}
    (ha : QuasiPeriod u a) (hb : QuasiPeriod u b) (hle : b≤a) :
    QuasiPeriod u (a-b) := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  refine ⟨d⁻¹*c,fun n => ?_⟩
  have eq := hd (n+(a-b))
  rw [show n+(a-b)+b=n+a by omega,hc] at eq
  calc
    _ = d⁻¹*(d*u (n+(a-b))) := by simp
    _ = (d⁻¹*c)*u n := by rw [← eq,mul_assoc]

theorem least_quasi_dvd {u : Nat → G} {k : Nat} (hk : 0<k)
    (h : QuasiPeriod u k) (hmin : ∀ j,0<j→QuasiPeriod u j→k≤j)
    {a : Nat} (ha : QuasiPeriod u a) : k∣a := by
  have dec : a % k + k*(a/k)=a := Nat.mod_add_div a k
  have hmod : QuasiPeriod u (a % k) := by
    have hsub := quasi_subtract ha (quasi_multiple h (a/k)) (by omega)
    simpa only [show a-k*(a/k)=a%k by omega] using hsub
  have hm : a%k=0 := by
    by_cases h0 : 0<a%k
    · have hge := hmin (a%k) h0 hmod
      have hlt := Nat.mod_lt a hk
      omega
    · omega
  exact Nat.dvd_of_mod_eq_zero hm

variable (b : Base) (ω : G)

def digitPhase (n : Nat) := ω^(b.digitSum n)

theorem digitPhase_step (n : Nat) :
    digitPhase b ω n = ω^(b.digit n)*digitPhase b ω (b.quotient n) := by
  unfold digitPhase
  rw [b.digitSum_step n,pow_add]

/-- A digit-preserving translation by p*j becomes q*j on the genuine
integer quotient. Surjectivity is needed for the converse implication. -/
theorem digitPhase_quasi_stride (j : Nat) :
    QuasiPeriod (digitPhase b ω) (b.p*j) ↔ QuasiPeriod (digitPhase b ω) (b.q*j) := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,fun y => ?_⟩
    obtain ⟨n, hn⟩ := b.quotient_surjective y
    rw [← hn]
    have e := hc n
    rw [digitPhase_step b ω (n+b.p*j), digitPhase_step b ω n, b.digit_stride,
      b.quotient_stride,mul_left_comm c] at e
    exact mul_left_cancel e
  · rintro ⟨c,hc⟩
    refine ⟨c,fun n => ?_⟩
    rw [digitPhase_step b ω (n+b.p*j), digitPhase_step b ω n, b.digit_stride,
      b.quotient_stride,hc,mul_left_comm c]

/-- Every least positive quasi-period is coprime to the numerator. A
nontrivial common divisor would be forced to divide the denominator. -/
theorem least_digitPhase_coprime_p (hpq : Nat.Coprime b.p b.q)
    {k : Nat} (hk : 0<k) (h : QuasiPeriod (digitPhase b ω) k)
    (hmin : ∀ j,0<j→QuasiPeriod (digitPhase b ω) j→k≤j) :
    Nat.Coprime k b.p := by
  change k.gcd b.p=1
  let e := k.gcd b.p
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left k b.p
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_right k b.p
  have posa : 0<a := by
    by_cases hz : a=0
    · simp [hz] at ha
      omega
    · omega
  have ea : k=e*a := ha
  have et : b.p=e*t := ht
  have shift : b.p*a=k*t := by
    calc
      _ = (e*t)*a := congrArg (fun z => z*a) et
      _ = (e*a)*t := by ring
      _ = _ := congrArg (fun z => z*t) ea.symm
  have qp := (digitPhase_quasi_stride b ω a).mp
    (shift.symm ▸ quasi_multiple h t)
  obtain ⟨j,hj⟩ := least_quasi_dvd hk h hmin qp
  have eq : b.q*a=((k.gcd b.p)*j)*a := by
    calc
      _ = k*j := hj
      _ = (e*a)*j := congrArg (fun z => z*j) ea
      _ = _ := by change (e*a)*j=(e*j)*a; ring
  have hq : b.q=(k.gcd b.p)*j := Nat.eq_of_mul_eq_mul_right posa eq
  have hd := Nat.dvd_gcd (Nat.gcd_dvd_right k b.p) (show e∣b.q from ⟨j,hq⟩)
  have hpq' : Nat.gcd b.p b.q=1 := hpq
  exact Nat.eq_one_of_dvd_one (by rwa [hpq'] at hd)

theorem least_digitPhase_coprime_q (hpq : Nat.Coprime b.p b.q)
    {k : Nat} (hk : 0<k) (h : QuasiPeriod (digitPhase b ω) k)
    (hmin : ∀ j,0<j→QuasiPeriod (digitPhase b ω) j→k≤j) :
    Nat.Coprime k b.q := by
  change k.gcd b.q=1
  let e := k.gcd b.q
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left k b.q
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_right k b.q
  have posa : 0<a := by
    by_cases hz : a=0
    · simp [hz] at ha
      omega
    · omega
  have ea : k=e*a := ha
  have et : b.q=e*t := ht
  have shift : b.q*a=k*t := by
    calc
      _ = (e*t)*a := congrArg (fun z => z*a) et
      _ = (e*a)*t := by ring
      _ = _ := congrArg (fun z => z*t) ea.symm
  have qp := (digitPhase_quasi_stride b ω a).mpr
    (shift.symm ▸ quasi_multiple h t)
  obtain ⟨j,hj⟩ := least_quasi_dvd hk h hmin qp
  have eq : b.p*a=((k.gcd b.q)*j)*a := by
    calc
      _ = k*j := hj
      _ = (e*a)*j := congrArg (fun z => z*j) ea
      _ = _ := by change (e*a)*j=(e*j)*a; ring
  have hq : b.p=(k.gcd b.q)*j := Nat.eq_of_mul_eq_mul_right posa eq
  have hd := Nat.dvd_gcd (show e∣b.p from ⟨j,hq⟩) (Nat.gcd_dvd_right k b.q)
  have hpq' : Nat.gcd b.p b.q=1 := hpq
  exact Nat.eq_one_of_dvd_one (by rwa [hpq'] at hd)

#print axioms least_quasi_dvd
#print axioms digitPhase_quasi_stride
#print axioms least_digitPhase_coprime_p
#print axioms least_digitPhase_coprime_q
end
end RationalBase

