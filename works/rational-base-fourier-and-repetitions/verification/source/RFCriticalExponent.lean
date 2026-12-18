import RBWindow

namespace RationalBase

theorem unnormalized_r0 (j : Nat) : unnormalized (3*j)=normalized j := by
  rw [code, show (3*j)%3=0 by omega, show (3*j)/3=j by omega]
  have := normalized_bit j
  omega

theorem unnormalized_r1 (j : Nat) : unnormalized (3*j+1)=1-normalized j := by
  rw [code, show (3*j+1)%3=1 by omega, show (3*j+1)/3=j by omega]
  have := normalized_bit j
  omega

theorem unnormalized_r2 (j : Nat) : unnormalized (3*j+2)=normalized j := by
  rw [code, show (3*j+2)%3=2 by omega, show (3*j+2)/3=j by omega]
  have := normalized_bit j
  omega

theorem z_r0 (j : Nat) : z (3*j)=1 := by
  unfold z delta
  rw [unnormalized_r0, unnormalized_r1]
  have := normalized_bit j
  omega

theorem z_r1 (j : Nat) : z (3*j+1)=1 := by
  unfold z delta
  rw [unnormalized_r1, show 3*j+1+1=3*j+2 by omega, unnormalized_r2]
  have := normalized_bit j
  omega

theorem z_r2 (j : Nat) : z (3*j+2)=y j := by
  unfold z y delta
  rw [unnormalized_r2, show 3*j+2+1=3*(j+1) by omega, unnormalized_r0]

private theorem z_zero_residue {i : Nat} (h : z i=0) : i%3=2 := by
  have cases_i : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  rcases cases_i with e|e|e
  · rw [show i=3*(i/3) by omega, z_r0] at h
    omega
  · rw [show i=3*(i/3)+1 by omega, z_r1] at h
    omega
  · exact e

private theorem z_zero_every_nine (s : Nat) : ∃ i, s≤i ∧ i<s+9 ∧ z i=0 := by
  let i := s+((11-s%9)%9)
  have hi : i%9=2 := by unfold i; omega
  refine ⟨i,by unfold i; omega, by unfold i; omega, ?_⟩
  rw [show i=3*(3*(i/9))+2 by omega, z_r2, y_r0]

private theorem unnormalized_bound_large_nonmultiple {s n P : Nat}
    (hp : 2≤P) (hm : P%3≠0) (h : EqualWindows unnormalized s P (n-P))
    (hn : 5*P<n) : False := by
  have hz := difference_window unnormalized h
  have noZeroFirst (i : Nat) (hl : s≤i) (hu : i<s+4*P) : z i≠0 := by
    intro hi
    have e : z i=z (i+P) := hz i hl (by omega)
    have h0 := z_zero_residue hi
    have h1 := z_zero_residue (e.symm.trans hi)
    omega
  have noZeroSecond (i : Nat) (hl : s+P≤i) (hu : i<s+5*P) : z i≠0 := by
    intro hi
    have e : z (i-P)=z ((i-P)+P) := hz (i-P) (by omega) (by omega)
    have ee : z (i-P)=z i := by
      simpa only [Nat.sub_add_cancel (show P≤i by omega)] using e
    have h0 := z_zero_residue hi
    have h1 := z_zero_residue (ee.trans hi)
    omega
  obtain ⟨i,hl,hu,hzero⟩ := z_zero_every_nine s
  by_cases hh : i<s+4*P
  · exact noZeroFirst i hl hh hzero
  · exact noZeroSecond i (by omega) (by omega) hzero

private theorem unnormalized_bound_shift_one {s n : Nat}
    (h : EqualWindows unnormalized s 1 (n-1)) (hn : 5<n) : False := by
  let i := s+((3-s%3)%3)
  have hi : i=3*(i/3) := by unfold i; omega
  have e := h i (by unfold i; omega) (by unfold i; omega)
  rw [hi, unnormalized_r0, unnormalized_r1] at e
  have := normalized_bit (i/3)
  omega

private theorem transfer_period {s n R : Nat}
    (hn : 15*R<n) (h : EqualWindows unnormalized s (3*R) (n-3*R)) :
    EqualWindows normalized (s/3) R (4*R+1) := by
  intro i hl hu
  let a := max s (3*i)
  have al : s≤a := Nat.le_max_left _ _
  have aq : a/3=i := by
    unfold a
    by_cases hw : s≤3*i
    · rw [Nat.max_eq_right hw]
      omega
    · rw [Nat.max_eq_left (by omega)]
      omega
  have au : a<s+(n-3*R) := by
    unfold a
    by_cases hw : s≤3*i
    · rw [Nat.max_eq_right hw]
      omega
    · rw [Nat.max_eq_left (by omega)]
      omega
  have e := h a al au
  rw [code a, code (a+3*R), aq,
    show (a+3*R)/3=i+R by omega, show (a+3*R)%3=a%3 by omega] at e
  have b0 := normalized_bit i
  have b1 := normalized_bit (i+R)
  omega

theorem unnormalized_bound (s n P : Nat) (hp : 0<P)
    (h : EqualWindows unnormalized s P (n-P)) : n≤5*P := by
  by_cases hn : n≤5*P
  · exact hn
  exfalso
  by_cases hm : P%3=0
  · let R := P/3
    have eq : P=3*R := by unfold R; omega
    rw [eq] at h
    have hc := transfer_period (show 15*R<n by omega) h
    have bound := normalized_bound (s/3) (5*R+1) R (by omega)
      (fun i hl hu => hc i hl (by omega))
    omega
  · by_cases h1 : P=1
    · subst P
      exact unnormalized_bound_shift_one h (by omega)
    · exact unnormalized_bound_large_nonmultiple (by omega) hm h (by omega)

private theorem normalized_value0 : normalized 0=0 := normalized_zero
private theorem normalized_value1 : normalized 1=0 := by
  simpa [normalized_zero] using normalized_step 1
private theorem normalized_value2 : normalized 2=1 := by
  simpa [normalized_value1] using normalized_step 2
private theorem normalized_value3 : normalized 3=1 := by
  simpa [normalized_value2] using normalized_step 3
private theorem normalized_value4 : normalized 4=1 := by
  simpa [normalized_value2] using normalized_step 4
private theorem normalized_value5 : normalized 5=0 := by
  simpa [normalized_value3] using normalized_step 5
private theorem normalized_value6 : normalized 6=1 := by
  simpa [normalized_value4] using normalized_step 6
private theorem normalized_value7 : normalized 7=1 := by
  simpa [normalized_value4] using normalized_step 7
private theorem normalized_value8 : normalized 8=1 := by
  simpa [normalized_value5] using normalized_step 8
private theorem normalized_value9 : normalized 9=1 := by
  simpa [normalized_value6] using normalized_step 9
private theorem normalized_value10 : normalized 10=1 := by
  simpa [normalized_value6] using normalized_step 10

theorem normalized_exponent_five_witness (i : Nat) (hl : 6≤i) (hu : i<11) :
    normalized i=1 := by
  have h : i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases h with e|e|e|e|e <;> subst i
  · exact normalized_value6
  · exact normalized_value7
  · exact normalized_value8
  · exact normalized_value9
  · exact normalized_value10

theorem unnormalized_101_power_five (i : Nat) (hl : 18≤i) (hu : i<33) :
    unnormalized i=1-(i%3)%2 := by
  rw [code, normalized_exponent_five_witness (i/3) (by omega) (by omega)]
  omega

/-- Theorem 7.1, with the exact digit definitions and a period of every
finite factor quantified. The explicit length-fifteen witness spells (101)^5. -/
theorem shallit_critical_exponent_five :
    CriticalExponentFive normalized ∧ CriticalExponentFive unnormalized := by
  constructor
  · constructor
    · intro s n P hp _ h
      exact normalized_bound s n P hp h
    · refine ⟨6,1,by omega,?_⟩
      intro i hl hu
      rw [normalized_exponent_five_witness i hl (by omega),
        normalized_exponent_five_witness (i+1) (by omega) (by omega)]
  · constructor
    · intro s n P hp _ h
      exact unnormalized_bound s n P hp h
    · refine ⟨18,3,by omega,?_⟩
      intro i hl hu
      rw [unnormalized_101_power_five i hl (by omega),
        unnormalized_101_power_five (i+3) (by omega) (by omega)]
      omega

#print axioms normalized_bound
#print axioms unnormalized_bound
#print axioms unnormalized_101_power_five
#print axioms shallit_critical_exponent_five

end RationalBase

