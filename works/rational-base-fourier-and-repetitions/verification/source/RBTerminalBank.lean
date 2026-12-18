import RBPhaseLength
import Mathlib.Data.Finset.Max

namespace RationalBase

theorem Base.parent_le_remaining (b : Base) (d n : Nat) :
    b.parent d n≤n-d := by
  induction d generalizing n with
  | zero => simp [Base.parent]
  | succ d ih =>
    change b.parent d (b.quotient n)≤n-(d+1)
    by_cases hz : n=0
    · subst n
      rw [b.quotient_zero]
      have he := ih 0
      omega
    · have hq := b.quotient_lt n (by omega)
      have hi := ih (b.quotient n)
      omega

theorem Base.parent_zero_of_ge (b : Base) {d n : Nat} (h : n≤d) : b.parent d n=0 := by
  have h0 := b.parent_le_remaining d n
  omega

private theorem gap_sum_le {α : Type*} (l : List α) (w g : α → ℝ) (c : ℝ)
    (hw : ∀ j∈l,0≤w j) (hg : ∀ j∈l,g j≤c) :
    (l.map (fun j => w j*g j)).sum ≤ (l.map w).sum*c := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hg j (by simp)) (hw j (by simp)))
      (ih (fun i hi => hw i (by simp [hi])) (fun i hi => hg i (by simp [hi])))

/-- A finite bank gives two terminal comparisons at the same displacement.
Both the depth and the comparison constant are independent of the phase. -/
theorem terminating_same_shift_gain (b : Base) (hc : Nat.Coprime b.p b.q) (k : Nat)
    (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∃ D : Nat, 0<D ∧ ∀ ω : UnitPhase, ∃ v : Nat,
      b.parent D 0=0 ∧ b.parent D k=0 ∧
        b.parent D v=0 ∧ b.parent D (v+k)=0 ∧
        phaseLength (ω^(b.p-b.q))≤C*phaseLength (ω^(actualDifference b k v)) := by
  classical
  obtain ⟨l,hl⟩ := finite_gap_bank b hc k hk
  let S : Finset (Nat × Int) := insert (0,0) l.toFinset
  have hs : S.Nonempty := ⟨(0,0),by simp [S]⟩
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image S (fun w => w.1) hs
  let D := M.1+k
  let w (j : Nat × Int) : ℝ := (j.2.natAbs:ℝ)
  let C := (l.map w).sum+1
  have wnon (j : Nat × Int) : 0≤w j := Nat.cast_nonneg _
  have wsum : 0≤(l.map w).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact wnon i
  refine ⟨C,by dsimp [C]; linarith,D,by dsimp [D]; omega,fun ω=>?_⟩
  let g (j : Nat × Int) := phaseLength (ω^(actualDifference b k j.1))
  obtain ⟨v,hv,hgv⟩ := Finset.exists_max_image S g hs
  have hvsize := hmax v hv
  refine ⟨v.1,b.parent_zero_of_ge (by omega),b.parent_zero_of_ge (by dsimp [D]; omega),
    b.parent_zero_of_ge (by dsimp [D]; omega),b.parent_zero_of_ge (by dsimp [D]; omega),?_⟩
  have hsum : (l.map (fun j => w j*g j)).sum≤(l.map w).sum*g v :=
    gap_sum_le l w g (g v) (fun i _ => wnon i)
      (fun i hi => hgv i (by simp [S,hi]))
  calc
    _ ≤ (l.map (fun j => w j*g j)).sum := hl ω
    _ ≤ _ := hsum
    _ ≤ _ := by
      have hg : 0≤g v := norm_nonneg _
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hg

#print axioms terminating_same_shift_gain
end RationalBase

