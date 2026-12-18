import Lean.Elab.Tactic

namespace RationalBase

/-- AFS parity, given by repeatedly stripping the Euclidean digit of 2*n. -/
def normalized (n : Nat) : Nat :=
  if n = 0 then 0 else
    ((2*n)%3 + normalized ((2*n)/3)) % 2
termination_by n
decreasing_by omega

/-- Dekking parity: least digit n mod 3, child 2*(n/3). -/
def unnormalized (n : Nat) : Nat :=
  if n = 0 then 0 else
    (n%3 + unnormalized (2*(n/3))) % 2
termination_by n
decreasing_by omega

theorem normalized_zero : normalized 0 = 0 := by
  rw [normalized]
  rfl

theorem unnormalized_zero : unnormalized 0 = 0 := by
  rw [unnormalized]
  rfl

theorem normalized_step (n : Nat) :
    normalized n = ((2*n)%3 + normalized ((2*n)/3))%2 := by
  by_cases h : n = 0
  · subst n
    simp [normalized_zero]
  · conv => lhs; rw [normalized]
    simp [h]

theorem unnormalized_step (n : Nat) :
    unnormalized n = (n%3 + unnormalized (2*(n/3)))%2 := by
  by_cases h : n = 0
  · subst n
    simp [unnormalized_zero]
  · conv => lhs; rw [unnormalized]
    simp [h]

theorem normalized_bit (n : Nat) : normalized n < 2 := by
  rw [normalized_step]
  omega

theorem unnormalized_bit (n : Nat) : unnormalized n < 2 := by
  rw [unnormalized_step]
  omega

theorem even_unnormalized (n : Nat) : unnormalized (2*n) = normalized n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      simp [normalized_zero, unnormalized_zero]
    · rw [unnormalized_step (2*n), normalized_step n, ih ((2*n)/3) (by omega)]

theorem code (n : Nat) :
    unnormalized n = ((n%3) + normalized (n/3))%2 := by
  rw [unnormalized_step, even_unnormalized]

theorem normalized_r0 (j : Nat) : normalized (3*j) = normalized (2*j) := by
  conv => lhs; rw [normalized_step]
  rw [show 2*(3*j)%3=0 by omega, show 2*(3*j)/3=2*j by omega]
  have := normalized_bit (2*j)
  omega

theorem normalized_r1 (j : Nat) : normalized (3*j+1) = normalized (2*j) := by
  conv => lhs; rw [normalized_step]
  rw [show 2*(3*j+1)%3=2 by omega, show 2*(3*j+1)/3=2*j by omega]
  have := normalized_bit (2*j)
  omega

theorem normalized_r2 (j : Nat) : normalized (3*j+2) = 1-normalized (2*j+1) := by
  conv => lhs; rw [normalized_step]
  rw [show 2*(3*j+2)%3=1 by omega, show 2*(3*j+2)/3=2*j+1 by omega]
  have := normalized_bit (2*j+1)
  omega

def delta (u : Nat → Nat) (i : Nat) := (u i + u (i+1))%2
def y := delta normalized
def z := delta unnormalized

theorem y_bit (i : Nat) : y i < 2 := by
  unfold y delta
  omega

theorem y_r0 (j : Nat) : y (3*j) = 0 := by
  unfold y delta
  rw [normalized_r0, normalized_r1]
  omega

theorem y_r1 (j : Nat) : y (3*j+1) = 1-y (2*j) := by
  unfold y delta
  rw [normalized_r1, show 3*j+1+1=3*j+2 by omega, normalized_r2]
  have := normalized_bit (2*j+1)
  omega

theorem y_r2 (j : Nat) : y (3*j+2) = 1-y (2*j+1) := by
  unfold y delta
  rw [normalized_r2, show 3*j+2+1=3*(j+1) by omega, normalized_r0,
    show 2*(j+1)=2*j+1+1 by omega]
  have := normalized_bit (2*j+1)
  omega

#print axioms even_unnormalized
#print axioms y_r2

end RationalBase

