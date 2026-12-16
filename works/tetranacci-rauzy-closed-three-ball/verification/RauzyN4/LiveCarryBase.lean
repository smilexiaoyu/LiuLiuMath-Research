import RauzyN4.IntegerCarry

/-! Full infinite bounded signed-carry semantics, before finite pruning. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 2000000

def signedStep (q : Z4) (i : Fin 3) : Z4 :=
  ![q 1,q 2,q 3,q 0-q 1-q 2-q 3+(i : ℤ)-1]

def CarrySurvives (q : Z4) : Prop := ∃ p : ℕ → Z4,
  p 0=q ∧ (∀ n,∃ i : Fin 3,p (n+1)=signedStep (p n) i) ∧ ∀ n j,|p n j| ≤ 4

theorem survives_coord {q : Z4} (h : CarrySurvives q) (j : Fin 4) : |q j| ≤ 4 := by
  rcases h with ⟨p,hp,_,hb⟩
  simpa only [hp] using hb 0 j

theorem extinct_outside {q : Z4} (j : Fin 4) (h : 4 < |q j|) : ¬CarrySurvives q :=
  fun hs => (not_le.mpr h) (survives_coord hs j)

theorem survives_next {q : Z4} (h : CarrySurvives q) : ∃ i : Fin 3,CarrySurvives (signedStep q i) := by
  rcases h with ⟨p,h0,hs,hb⟩
  obtain ⟨i,hi⟩ := hs 0
  refine ⟨i,(fun n => p (n+1)),?_,?_,fun n j => hb (n+1) j⟩
  · simpa only [h0] using hi
  · intro n
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs (n+1)

theorem extinct_from_children (q : Z4)
    (h : ∀ i : Fin 3,¬CarrySurvives (signedStep q i)) : ¬CarrySurvives q := by
  intro hs
  obtain ⟨i,hi⟩ := survives_next hs
  exact h i hi

def twentyEightCarries : Finset Z4 := {
![-1,-1,1,1],![-1,0,0,1],![-1,0,1,-1],![-1,0,1,0],![-1,1,-1,0],![-1,1,-1,1],![-1,1,0,-1],![-1,1,0,0],![-1,1,1,-1],![0,-1,0,1],![0,-1,1,-1],![0,-1,1,0],![0,-1,1,1],![0,0,-1,1],![0,0,1,-1],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,0,-1],![1,-1,-1,1],![1,-1,0,0],![1,-1,0,1],![1,-1,1,-1],![1,-1,1,0],![1,0,-1,0],![1,0,-1,1],![1,0,0,-1],![1,1,-1,-1]}

theorem eighteen_subset_carries : eighteenShifts ⊆ twentyEightCarries := by decide
theorem twentyEightCarries_card : twentyEightCarries.card=28 := by decide

theorem signedStep_digits (q : Z4) (a b : Bool) : ∃ i : Fin 3,carryNext q a b=signedStep q i := by
  cases a <;> cases b
  · exact ⟨1,by ext j; fin_cases j <;> simp [carryNext,signedStep]⟩
  · exact ⟨0,by ext j; fin_cases j <;> simp [carryNext,signedStep]⟩
  · exact ⟨2,by ext j; fin_cases j <;> simp [carryNext,signedStep]; ring⟩
  · exact ⟨1,by ext j; fin_cases j <;> simp [carryNext,signedStep]⟩

theorem intCarry_survives_at (q : Z4) (d e : Digits)
    (hb : ∀ n j,|intCarry q d e n j| ≤ 4) (n : ℕ) : CarrySurvives (intCarry q d e n) := by
  refine ⟨fun k => intCarry q d e (n+k),by simp,?_,fun k j => hb (n+k) j⟩
  intro k
  change ∃ i,intCarry q d e (n+k+1)=signedStep (intCarry q d e (n+k)) i
  rw [intCarry]
  exact signedStep_digits _ _ _

end RauzyN4
