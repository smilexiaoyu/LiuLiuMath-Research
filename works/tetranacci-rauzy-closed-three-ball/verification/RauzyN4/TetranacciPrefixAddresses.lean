import RauzyN4.TetranacciFixedWordBasics
import RauzyN4.BinaryNormalization

/-! Admissible binary addresses enumerate the proper prefixes of each
Tetranacci substitution block.  At a vertex with letter `a`, the preceding
`a.val` decisions were right branches.  A fourth consecutive right branch
is excluded by admissibility. -/

noncomputable section

namespace RauzyN4.TetranacciFixedWord

private theorem iterate_subst_append (n : ℕ) (u w : List Letter) :
    (subst^[n]) (u ++ w) = (subst^[n]) u ++ (subst^[n]) w := by
  induction n generalizing u w with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, subst_append, ih]

private theorem iterate_subst_zero (n : ℕ) : (subst^[n]) [0] = block n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (subst^[n+1]) [0] = subst (block n)
    rw [Function.iterate_succ_apply', ih]

private theorem first_subst_letter (a : Letter) :
    ∃ w : List Letter, subst [a] = [0] ++ w := by
  fin_cases a
  · exact ⟨[1], rfl⟩
  · exact ⟨[2], rfl⟩
  · exact ⟨[3], rfl⟩
  · exact ⟨[], rfl⟩

private theorem second_subst_letter {a : Letter} (ha : a.val + 1 < 4) :
    subst [a] = [0] ++ [(⟨a.val + 1, ha⟩ : Letter)] := by
  fin_cases a <;> first | rfl | exact ((by decide : ¬ (3 + 1 < 4)) ha).elim

private theorem wordValue_step (n : ℕ) (d : Digits) :
    wordValue (n+1) d = wordValue n d + (if d n then weight n else 0) := by
  simp only [wordValue, Finset.sum_range_succ]

private theorem prefixCount_step (n : ℕ) (d : Digits) :
    prefixCount (n+1) d = prefixCount n d + (if d n then counts n else 0) := by
  simp only [prefixCount, Finset.sum_range_succ]

private theorem prefix_in_subst_iterate (n : ℕ) (d : Digits) (hd : Admissible d) :
    ∀ a : Letter, (∀ j : ℕ, j < a.val → d (n+j) = true) →
      wordValue n d < ((subst^[n]) [a]).length ∧
        abel (((subst^[n]) [a]).take (wordValue n d)) = prefixCount n d := by
  induction n with
  | zero =>
    intro a _
    constructor
    · simp [wordValue]
    · simp [wordValue, prefixCount]
      rfl
  | succ n ih =>
    intro a hrun
    cases hbit : d n with
    | false =>
      obtain ⟨w, hw⟩ := first_subst_letter a
      have hs : (subst^[n+1]) [a] = (subst^[n]) [0] ++ (subst^[n]) w := by
        rw [Function.iterate_succ_apply, hw, iterate_subst_append]
      obtain ⟨hb, hp⟩ := ih 0 (fun j hj => (Nat.not_lt_zero j hj).elim)
      have hv : wordValue (n+1) d = wordValue n d := by
        simpa [hbit] using wordValue_step n d
      have hc : prefixCount (n+1) d = prefixCount n d := by
        simpa [hbit] using prefixCount_step n d
      constructor
      · rw [hs, hv, List.length_append]
        omega
      · rw [hs, hv, hc, List.take_append_of_le_length hb.le]
        exact hp
    | true =>
      have ha : a.val + 1 < 4 := by
        by_contra h
        have h₁ : d (n+1) = true := hrun 0 (by omega)
        have h₂ : d (n+2) = true := hrun 1 (by omega)
        have h₃ : d (n+3) = true := hrun 2 (by omega)
        exact (by decide : false ≠ true) ((hd n hbit h₁ h₂).symm.trans h₃)
      let b : Letter := ⟨a.val + 1, ha⟩
      have hr : ∀ j : ℕ, j < b.val → d (n+j) = true := by
        intro j hj
        cases j with
        | zero => simpa only [Nat.add_zero] using hbit
        | succ j =>
          change j+1 < a.val+1 at hj
          rw [show n + j.succ = n.succ + j by omega]
          exact hrun j (by omega)
      have hs : (subst^[n+1]) [a] = (subst^[n]) [0] ++ (subst^[n]) [b] := by
        rw [Function.iterate_succ_apply, second_subst_letter (a := a) ha, iterate_subst_append]
      obtain ⟨hb, hp⟩ := ih b hr
      have hlen : ((subst^[n]) [0]).length = weight n := by
        rw [iterate_subst_zero, length_block]
      have habel : abel ((subst^[n]) [0]) = counts n := by
        rw [iterate_subst_zero, abel_block]
      have hv : wordValue (n+1) d = wordValue n d + weight n := by
        simpa [hbit] using wordValue_step n d
      have hc : prefixCount (n+1) d = prefixCount n d + counts n := by
        simpa [hbit] using prefixCount_step n d
      have ht : ((subst^[n]) [0] ++ (subst^[n]) [b]).take (wordValue n d + weight n) =
          (subst^[n]) [0] ++ ((subst^[n]) [b]).take (wordValue n d) := by
        rw [Nat.add_comm (wordValue n d) (weight n), ← hlen, List.take_length_add_append]
      constructor
      · rw [hs, hv, List.length_append, hlen]
        omega
      · rw [hs, hv, hc, ht, abel_append, habel, hp, add_comm]

/-- The low `n` digits give the length and the full abelianization of a
proper prefix of the `n`th iterate of zero. -/
theorem admissible_prefix_in_block (n : ℕ) (d : Digits) (hd : Admissible d) :
    wordValue n d < (block n).length ∧
      abel ((block n).take (wordValue n d)) = prefixCount n d := by
  have h := prefix_in_subst_iterate n d hd 0 (fun j hj => (Nat.not_lt_zero j hj).elim)
  simpa only [iterate_subst_zero] using h

/-- Every proper prefix of `block n` has a no-1111 address supported below `n`. -/
theorem block_prefix_address (n k : ℕ) (hk : k < (block n).length) :
    ∃ d : Digits, Admissible d ∧ TailZero n d ∧
      abel ((block n).take k) = prefixCount n d := by
  obtain ⟨d, hd, hz, hv⟩ := bounded_representation n k (by simpa only [length_block] using hk)
  refine ⟨d, hd, hz, ?_⟩
  simpa only [hv] using (admissible_prefix_in_block n d hd).2

/-- An unrestricted binary prefix also represents a prefix of the fixed word,
using the finite equal-mass normalization theorem. -/
theorem prefixCount_realized (n : ℕ) (d : Digits) :
    ∃ j k : ℕ, k < (block j).length ∧ abel ((block j).take k) = prefixCount n d := by
  obtain ⟨j, e, he, hz, hv⟩ := every_nat_representation (wordValue n d)
  have hvt : wordValue n (truncate n d) = wordValue n d := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [truncate, Finset.mem_range.mp hk]
  have hct : prefixCount n (truncate n d) = prefixCount n d := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [truncate, Finset.mem_range.mp hk]
  have hc := finite_equal_mass_equal_counts hz (truncate_tail n d) (hv.trans hvt.symm)
  obtain ⟨hb, hp⟩ := admissible_prefix_in_block j e he
  exact ⟨j, wordValue j e, hb, hp.trans (hc.trans hct)⟩

end RauzyN4.TetranacciFixedWord
