import RBParity

namespace RationalBase

/-- Coincidence of two windows of length w at shift P. -/
def EqualWindows (u : Nat → Nat) (s P w : Nat) : Prop :=
  ∀ i, s ≤ i → i < s+w → u i = u (i+P)

/-- Includes all fractional exponents; the first clause ranges over all positive
periods of every finite factor, not just exact powers. -/
def CriticalExponentFive (u : Nat → Nat) : Prop :=
  (∀ s n P, 0 < P → P ≤ n → EqualWindows u s P (n-P) → n ≤ 5*P) ∧
    ∃ s P, 0 < P ∧ EqualWindows u s P (4*P)

theorem y_cold {i : Nat} (h : i%3=0) : y i = 0 := by
  rw [show i=3*(i/3) by omega, y_r0]

theorem y_warm {i : Nat} (h : i%9=1 ∨ i%9=5) : y i = 1 := by
  rcases h with h | h
  · rw [show i=3*(3*(i/9))+1 by omega, y_r1, y_cold (by omega)]
  · rw [show i=3*(3*(i/9)+1)+2 by omega, y_r2, y_cold (by omega)]

private def nextResidue (s r m : Nat) := s + ((r+m-s%m)%m)

private theorem next9 (s r : Nat) (hr : r<9) :
    s ≤ nextResidue s r 9 ∧ nextResidue s r 9<s+9 ∧ nextResidue s r 9%9=r := by
  unfold nextResidue
  omega

private theorem next3 (s : Nat) :
    s ≤ nextResidue s 0 3 ∧ nextResidue s 0 3<s+3 ∧ nextResidue s 0 3%3=0 := by
  unfold nextResidue
  omega

private def child (i : Nat) := 3*(i/2) + 1 + i%2
private def firstParent (s : Nat) := 2*(s/3) + (if s%3=2 then 1 else 0)

private theorem child_value (i : Nat) : y (child i)=1-y i := by
  by_cases hi : i%2=0
  · rw [show child i=3*(i/2)+1 by unfold child; omega, y_r1]
    rw [show 2*(i/2)=i by omega]
  · rw [show child i=3*(i/2)+2 by unfold child; omega, y_r2]
    rw [show 2*(i/2)+1=i by omega]

private theorem child_window {s R i : Nat} (hl : firstParent s≤i)
    (hu : i<firstParent s+8*R) : s≤child i ∧ child i<s+12*R := by
  unfold firstParent at hl hu
  unfold child
  split at hl <;> split at hu <;> omega

private theorem child_in_initial_five {s i : Nat}
    (hl : firstParent s≤i) (hu : i<firstParent s+3) :
    s≤child i ∧ child i<s+5 := by
  unfold firstParent at hl hu
  unfold child
  split at hl <;> split at hu <;> omega

private theorem descend {s R : Nat} (h : EqualWindows y s (3*R) (4*(3*R))) :
    EqualWindows y (firstParent s) (2*R) (4*(2*R)) := by
  intro i hl hu
  have hc := child_window hl (show i<firstParent s+8*R by omega)
  have e := h (child i) hc.1 (by omega)
  have shift : child i+3*R=child (i+2*R) := by unfold child; omega
  rw [shift, child_value, child_value] at e
  have := y_bit i
  have := y_bit (i+2*R)
  omega

private theorem no_shift_one (s : Nat) : ¬EqualWindows y s 1 4 := by
  intro h
  have e0 := h s (by omega) (by omega)
  have e1 := h (s+1) (by omega) (by omega)
  have e2 := h (s+2) (by omega) (by omega)
  have e3 := h (s+3) (by omega) (by omega)
  have allEq (i : Nat) (hl : s≤i) (hu : i<s+5) : y i=y s := by
    have hi : i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3 ∨ i=s+4 := by omega
    rw [show s+1+1=s+2 by omega] at e1
    rw [show s+2+1=s+3 by omega] at e2
    rw [show s+3+1=s+4 by omega] at e3
    rcases hi with hi|hi|hi|hi|hi <;> rw [hi]
    · exact e0.symm
    · exact (e0.trans e1).symm
    · exact (e0.trans (e1.trans e2)).symm
    · exact (e0.trans (e1.trans (e2.trans e3))).symm
  let k := nextResidue s 0 3
  have hk := next3 s
  have zero : y s=0 := (allEq k hk.1 (by omega)).symm.trans (y_cold hk.2.2)
  let b := firstParent s
  have one (i : Nat) (hl : b≤i) (hu : i<b+3) : y i=1 := by
    have hc := child_in_initial_five hl hu
    have e := (allEq (child i) hc.1 hc.2).trans zero
    rw [child_value] at e
    have := y_bit i
    omega
  have hb := next3 b
  have ne := one (nextResidue b 0 3) hb.1 hb.2.1
  rw [y_cold hb.2.2] at ne
  omega

private theorem no_shift_two (s : Nat) : ¬ EqualWindows y s 2 8 := by
  intro h
  let i := nextResidue s 1 9
  let j := nextResidue s 3 9
  have hi := next9 s 1 (by omega)
  have hj := next9 s 3 (by omega)
  have either : i<s+8 ∨ j<s+8 := by
    unfold i j nextResidue
    omega
  rcases either with e|e
  · have ea := h i hi.1 e
    rw [y_warm (Or.inl hi.2.2), y_cold (show (i+2)%3=0 by omega)] at ea
    omega
  · have ea := h j hj.1 e
    rw [y_cold (show j%3=0 by omega), y_warm (Or.inr (show (j+2)%9=5 by omega))] at ea
    omega

private theorem mismatch_residue {P : Nat} (hP : P%3≠0) :
    ∃ r : Nat, r<9 ∧ r%3=0 ∧ ((r+P)%9=1 ∨ (r+P)%9=5) := by
  have h : P%9=1 ∨ P%9=2 ∨ P%9=4 ∨ P%9=5 ∨ P%9=7 ∨ P%9=8 := by omega
  rcases h with h|h|h|h|h|h
  · exact ⟨0, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨3, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨6, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨0, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨3, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨6, by omega, by omega, Or.inr (by omega)⟩

private theorem no_shift_large {s P : Nat} (hp : 3 ≤ P) (hm : P%3≠0) :
    ¬ EqualWindows y s P (4*P) := by
  intro h
  obtain ⟨r, hr, rc, rwarm⟩ := mismatch_residue hm
  let i := nextResidue s r 9
  have hi := next9 s r hr
  have e := h i hi.1 (by omega)
  have hc : i%3=0 := by omega
  have hw : (i+P)%9=1 ∨ (i+P)%9=5 := by omega
  rw [y_cold hc, y_warm hw] at e
  omega

theorem difference_no_window (P : Nat) (hp : 0<P) (s : Nat) :
    ¬ EqualWindows y s P (4*P) := by
  induction P using Nat.strongRecOn generalizing s with
  | ind P ih =>
    by_cases hd : P%3=0
    · let R := P/3
      have hP : P=3*R := by unfold R; omega
      have small : 2*R<P := by unfold R; omega
      intro h
      rw [hP] at h
      exact ih (2*R) small (by omega) (firstParent s) (descend h)
    · by_cases h1 : P=1
      · subst P
        exact no_shift_one s
      · by_cases h2 : P=2
        · subst P
          exact no_shift_two s
        · exact no_shift_large (by omega) hd

theorem difference_window (u : Nat → Nat) {s n P : Nat}
    (h : EqualWindows u s P (n-P)) :
    EqualWindows (delta u) s P (n-P-1) := by
  intro i hl hu
  have e0 := h i hl (by omega)
  have e1 := h (i+1) (by omega) (by omega)
  unfold delta
  rw [e0,e1,show i+1+P=i+P+1 by omega]

theorem normalized_bound (s n P : Nat) (hp : 0<P)
    (h : EqualWindows normalized s P (n-P)) : n≤5*P := by
  by_cases hn : n≤5*P
  · exact hn
  exfalso
  exact difference_no_window P hp s
    (fun i hl hu => difference_window normalized h i hl (by omega))

#print axioms difference_no_window
#print axioms normalized_bound

end RationalBase

