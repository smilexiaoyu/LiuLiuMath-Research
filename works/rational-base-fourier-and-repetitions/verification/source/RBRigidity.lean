import RBQuasiBasics
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Group

namespace RationalBase

private theorem progression_covers_residues {m c : Nat}
    (hm : 0<m) (hc : m.gcd c=1) (a y : Nat) :
    ∃ t : Nat,(a+c*t)%m=y%m := by
  let F : Fin m → Fin m := fun i => ⟨(a+c*i.val)%m,Nat.mod_lt _ hm⟩
  have hi : Function.Injective F := by
    intro i j h
    have h1 : a+c*i.val ≡ a+c*j.val [MOD m] := congrArg Fin.val h
    have h2 := Nat.ModEq.add_left_cancel' a h1
    have h3 := Nat.ModEq.cancel_left_of_coprime hc h2
    apply Fin.ext
    change i.val%m=j.val%m at h3
    exact (Nat.mod_eq_of_lt i.isLt).symm.trans (h3.trans (Nat.mod_eq_of_lt j.isLt))
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective hi ⟨y%m,Nat.mod_lt _ hm⟩
  exact ⟨t.val,congrArg Fin.val ht⟩

private theorem mod_eq_values_of_periodic {A : Type*} (f : Nat→A) {k : Nat}
    (h : ∀ j,f (j+k)=f j) (i j : Nat) (he : i%k=j%k) : f i=f j := by
  have multi (n t : Nat) : f (n+k*t)=f n := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]
  rw [← (Nat.mod_add_div i k),← (Nat.mod_add_div j k),multi,multi,he]

section
variable {G : Type*} [CommGroup G] (b : Base) (ω : G)

private def ratio (δ n : Nat) := digitPhase b ω (n+δ)/digitPhase b ω n

private theorem ratio_period {k : Nat} (hk : QuasiPeriod (digitPhase b ω) k)
    (δ n : Nat) : ratio b ω δ (n+k)=ratio b ω δ n := by
  obtain ⟨c,hc⟩ := hk
  unfold ratio
  rw [show n+k+δ=n+δ+k by omega,hc,hc]
  exact mul_div_mul_left_eq_div _ _ _

private theorem shifted_quotient_digit (n k a t : Nat) (e : b.q*k=b.p*a+t) :
    b.quotient (n+k)=b.quotient n+a+(b.digit n+t)/b.p ∧
      b.digit (n+k)=(b.digit n+t)%b.p := by
  have he : b.q*(n+k)=b.digit n+t+b.p*(b.quotient n+a) := by
    rw [Nat.mul_add,e,Nat.mul_add]
    have := b.euclidean n
    omega
  constructor
  · conv => lhs; unfold Base.quotient; rw [he]
    rw [Nat.add_mul_div_left _ _ b.p_pos,Nat.add_comm]
  · conv => lhs; unfold Base.digit; rw [he]
    rw [Nat.add_mul_mod_self_left]

private theorem quasi_child_shift {k : Nat} (hk : 0<k)
    (hQ : QuasiPeriod (digitPhase b ω) k) (hcop : k.gcd b.q=1)
    (a t r d δ : Nat) (eq : b.q*k=b.p*a+t) (hd : b.digit r=d)
    (hδ : δ=a+(d+t)/b.p) :
    QuasiPeriod (digitPhase b ω) δ := by
  obtain ⟨c,hc⟩ := hQ
  let γ := (ω^((d+t)%b.p))⁻¹*c*ω^d
  refine ⟨γ,fun y => ?_⟩
  have constant_row (j : Nat) : ratio b ω δ (b.quotient r+b.q*j)=γ := by
    let n := r+b.p*j
    have hdn : b.digit n=d := (b.digit_stride r j).trans hd
    have htn : b.quotient n=b.quotient r+b.q*j := b.quotient_stride r j
    have ⟨h1,h2⟩ := shifted_quotient_digit b n k a t eq
    rw [hdn] at h1 h2
    have hshift : b.quotient (n+k)=b.quotient n+δ := by omega
    have e := hc n
    rw [digitPhase_step b ω (n+k), digitPhase_step b ω n,h2,hdn,hshift] at e
    rw [← htn]
    unfold ratio γ
    calc
      _ = ((ω^((d+t)%b.p))⁻¹*(ω^((d+t)%b.p)*digitPhase b ω (b.quotient n+δ))) /
           digitPhase b ω (b.quotient n) := by group
      _ = _ := by rw [e]; simp only [← mul_assoc,mul_div_cancel_right]
  obtain ⟨j,hj⟩ := progression_covers_residues hk hcop (b.quotient r) y
  have er := mod_eq_values_of_periodic (ratio b ω δ)
    (ratio_period b ω ⟨c,hc⟩ δ) (b.quotient r+b.q*j) y hj
  have eg : ratio b ω δ y=γ := er.symm.trans (constant_row j)
  calc
    _ = ratio b ω δ y*digitPhase b ω y := by unfold ratio; rw [div_mul_cancel]
    _ = _ := by rw [eg]

theorem existence_quasi_implies_one (hc : Nat.Coprime b.p b.q)
    (h : ∃ k,0<k ∧ QuasiPeriod (digitPhase b ω) k) :
    QuasiPeriod (digitPhase b ω) 1 := by
  classical
  let k := Nat.find h
  have hk : 0<k := (Nat.find_spec h).1
  have hQ : QuasiPeriod (digitPhase b ω) k := (Nat.find_spec h).2
  have hmin : ∀ j,0<j→QuasiPeriod (digitPhase b ω) j→k≤j := by
    intro j hj qj
    exact Nat.find_min' h ⟨hj,qj⟩
  have hkp := least_digitPhase_coprime_p b ω hc hk hQ hmin
  have hkq := least_digitPhase_coprime_q b ω hc hk hQ hmin
  let a := (b.q*k)/b.p
  let t := (b.q*k)%b.p
  have eq : b.q*k=b.p*a+t := (Nat.div_add_mod _ _).symm
  have ht : t<b.p := Nat.mod_lt _ b.p_pos
  have htz : 0<t := by
    by_contra h0
    have hd : b.p∣b.q*k := by
      have ht0 : t=0 := by omega
      exact ⟨a,by simpa only [ht0,Nat.add_zero] using eq⟩
    have hp : b.p∣k := hc.dvd_of_dvd_mul_left hd
    have hp1 : b.p∣Nat.gcd k b.p := Nat.dvd_gcd hp (Nat.dvd_refl _)
    change Nat.gcd k b.p=1 at hkp
    rw [hkp] at hp1
    have := Nat.eq_one_of_dvd_one hp1
    have := b.qtwo
    have := b.qltp
    omega
  obtain ⟨r0,e0⟩ := progression_covers_residues b.p_pos hc 0 0
  obtain ⟨r1,e1⟩ := progression_covers_residues b.p_pos hc 0 (b.p-1)
  have digit0 : b.digit r0=0 := by simpa [Base.digit] using e0
  have digit1 : b.digit r1=b.p-1 := by
    have ht' : b.p-1<b.p := by have := b.p_pos; omega
    simpa [Base.digit, Nat.mod_eq_of_lt ht'] using e1
  have h0 : 0+t<b.p := by omega
  have ha : QuasiPeriod (digitPhase b ω) a :=
    quasi_child_shift b ω hk hQ hkq a t r0 0 a eq digit0
      (by rw [Nat.div_eq_of_lt h0,Nat.add_zero])
  have h1 : (b.p-1+t)/b.p=1 := by
    apply Nat.div_eq_of_lt_le
    · simp; omega
    · change b.p-1+t<2*b.p
      omega
  have hb : QuasiPeriod (digitPhase b ω) (a+1) :=
    quasi_child_shift b ω hk hQ hkq a t r1 (b.p-1) (a+1) eq digit1
      (by rw [h1])
  simpa only [show a+1-a=1 by omega] using quasi_subtract hb ha (by omega)

theorem digitPhase_quasiperiod_iff_resonance (hc : Nat.Coprime b.p b.q) :
    (∃ k,0<k ∧ QuasiPeriod (digitPhase b ω) k) ↔ ω^(b.p-b.q)=1 := by
  constructor
  · intro h
    obtain ⟨c,hc1⟩ := existence_quasi_implies_one b ω hc h
    have pow_phase (n : Nat) : digitPhase b ω n=c^n := by
      induction n with
      | zero => simp [digitPhase,Base.digitSum_zero]
      | succ n ih => rw [hc1,ih,pow_succ,mul_comm c]
    have ep : b.quotient b.p=b.q := by
      simpa [Base.quotient_zero] using b.quotient_stride 0 1
    have ed : b.digit b.p=0 := by
      simpa [Base.digit_zero] using b.digit_stride 0 1
    have eq := digitPhase_step b ω b.p
    rw [ed,pow_zero,one_mul,ep,pow_phase,pow_phase] at eq
    have ee : c^(b.p-b.q)=1 := by
      have hp := b.qltp
      rw [show b.p=(b.p-b.q)+b.q by omega,pow_add] at eq
      exact mul_right_cancel (show c^(b.p-b.q)*c^b.q=1*c^b.q by simpa using eq)
    obtain ⟨r,hr⟩ := progression_covers_residues b.p_pos hc 0 1
    have hr1 : b.digit r=1 := by
      have p1 : 1<b.p := by have := b.qtwo; have := b.qltp; omega
      simpa [Base.digit,Nat.mod_eq_of_lt p1] using hr
    have hz := digitPhase_step b ω r
    rw [hr1,pow_one,pow_phase,pow_phase] at hz
    have hw : ω=c^r/c^(b.quotient r) := by rw [hz,mul_div_cancel_right]
    rw [hw,div_pow,← pow_mul,← pow_mul, Nat.mul_comm r,
      Nat.mul_comm (b.quotient r),pow_mul,pow_mul,ee,one_pow,one_pow,div_one]
  · intro h
    have eq (n : Nat) : digitPhase b ω n=ω^(b.q*n) := by
      let w := b.orbitMass n
      have hlt := b.qltp
      have hp : b.q+(b.p-b.q)=b.p := by omega
      have hm : b.p*w=b.q*w+(b.p-b.q)*w := by rw [←Nat.add_mul,hp]
      have h0 : b.digitSum n+b.p*w=b.q*n+b.q*w := b.digitSum_total n
      have he : b.digitSum n+(b.p-b.q)*w=b.q*n := by omega
      have ef := congrArg (fun j : Nat => ω^j) he
      simpa only [digitPhase,pow_add,pow_mul,h,one_pow,mul_one] using ef
    refine ⟨1,by omega,ω^b.q,fun n => ?_⟩
    rw [eq,eq,Nat.mul_add,Nat.mul_one,pow_add,mul_comm]
#print axioms digitPhase_quasiperiod_iff_resonance

end
end RationalBase

