import RauzyN4.Coverage

/-! The one-sided Tetranacci fixed word and its literal letter counts. -/

noncomputable section

namespace RauzyN4.TetranacciFixedWord

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

abbrev Letter := Fin 4

/-- The letters in the paper are represented in order by `0, 1, 2, 3`. -/
def letterImage : Letter → List Letter := ![[0, 1], [0, 2], [0, 3], [0]]

def subst (w : List Letter) : List Letter := w.flatMap letterImage

theorem subst_append (x y : List Letter) : subst (x ++ y) = subst x ++ subst y := by
  simp only [subst, List.flatMap_append]

theorem length_le_subst (w : List Letter) : w.length ≤ (subst w).length := by
  induction w with
  | nil => decide
  | cons a w ih =>
      have h : 0 < (letterImage a).length := by fin_cases a <;> decide
      change w.length + 1 ≤ (letterImage a ++ subst w).length
      rw [List.length_append]
      omega

/-- The iterates of the substitution on its prolongable first letter. -/
def block : ℕ → List Letter := Nat.rec [0] (fun _ prev => subst prev)

/-- The integer in coordinate `i` is the number of occurrences of `i` in the list. -/
def abel (w : List Letter) : Z4 := fun i => (w.count i : ℤ)

theorem abel_append (x y : List Letter) : abel (x ++ y) = abel x + abel y := by
  funext i
  simp [abel, List.count_append]

private theorem singleton_mass (a : Letter) : mass (abel [a]) = 1 := by
  fin_cases a <;> decide

theorem mass_abel (w : List Letter) : mass (abel w) = (w.length : ℤ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change mass (abel ([a] ++ w)) = ((w.length + 1 : ℕ) : ℤ)
      rw [abel_append, mass_add, singleton_mass, ih]
      push_cast <;> ring

private theorem abel_letterImage (a : Letter) :
    abel (letterImage a) = integerM (abel [a]) := by
  fin_cases a <;> funext i <;> fin_cases i <;> decide

private theorem integerM_add_counts (x y : Z4) :
    integerM (x + y) = integerM x + integerM y := by
  ext i
  fin_cases i <;> simp [integerM, mass] <;> ring

theorem abel_subst (w : List Letter) : abel (subst w) = integerM (abel w) := by
  induction w with
  | nil => funext i; fin_cases i <;> decide
  | cons a w ih =>
      change abel (letterImage a ++ subst w) = integerM (abel ([a] ++ w))
      rw [abel_append, abel_append, ih, abel_letterImage, integerM_add_counts]

theorem abel_block (n : ℕ) : abel (block n) = counts n := by
  induction n with
  | zero => funext i; fin_cases i <;> decide
  | succ n ih =>
      change abel (subst (block n)) = counts (n + 1)
      rw [abel_subst, ih] <;> rfl

theorem length_block (n : ℕ) : (block n).length = weight n := by
  have h := mass_abel (block n)
  rw [abel_block, mass_counts] at h
  exact_mod_cast h.symm

theorem length_lt_block (k : ℕ) : k < (block k).length := by
  rw [length_block]
  exact weight_ge k

theorem block_prefix_succ (n : ℕ) : List.IsPrefix (block n) (block (n + 1)) := by
  induction n with
  | zero => exact ⟨[1], rfl⟩
  | succ n ih => exact ih.flatMap letterImage

theorem block_prefix_of_le {m n : ℕ} (h : m ≤ n) :
    List.IsPrefix (block m) (block n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => exact List.prefix_rfl
  | succ j ih => exact ih.trans (block_prefix_succ (m + j))

/-- For the letter in position `i`, the `i`-th iterate already suffices. -/
def u (i : ℕ) : Letter := (block i)[i]'(length_lt_block i)

theorem u_zero : u 0 = 0 := rfl

private theorem getElem_agrees {x y : List Letter} (hp : List.IsPrefix x y)
    (i : ℕ) (hx : i < x.length) (hy : i < y.length) : x[i] = y[i] := by
  obtain ⟨tail, rfl⟩ := hp
  simp only [List.getElem_append_left hx]

theorem getElem_block_eq_u (n i : ℕ) (hi : i < (block n).length) :
    (block n)[i] = u i := by
  unfold u
  rcases le_total n i with h | h
  · exact getElem_agrees (block_prefix_of_le h) i hi (length_lt_block i)
  · exact (getElem_agrees (block_prefix_of_le h) i (length_lt_block i) hi).symm

/-- The initial `k` letters of the infinite word. -/
def wordPrefix (k : ℕ) : List Letter := List.ofFn (fun i : Fin k => u i.val)

@[simp] theorem length_wordPrefix (k : ℕ) : (wordPrefix k).length = k := by
  simp [wordPrefix]

theorem block_take_eq_wordPrefix (n k : ℕ) (hk : k ≤ (block n).length) :
    (block n).take k = wordPrefix k := by
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left hk]
  · intro i hi _
    have hik : i < k := by simpa only [List.length_take, Nat.min_eq_left hk] using hi
    simpa only [List.getElem_take, wordPrefix, List.getElem_ofFn] using
      getElem_block_eq_u n i (lt_of_lt_of_le hik hk)

theorem block_eq_wordPrefix (n : ℕ) : block n = wordPrefix (block n).length := by
  simpa only [List.take_length] using block_take_eq_wordPrefix n (block n).length le_rfl

theorem wordPrefix_isPrefix_block (n k : ℕ) (hk : k ≤ (block n).length) :
    List.IsPrefix (wordPrefix k) (block n) := by
  rw [← block_take_eq_wordPrefix n k hk]
  exact List.take_prefix _ _

theorem wordPrefix_in_some_block (k : ℕ) :
    ∃ n, k < (block n).length ∧ wordPrefix k = (block n).take k :=
  ⟨k, length_lt_block k, (block_take_eq_wordPrefix k k (length_lt_block k).le).symm⟩

/-- Every substituted prefix is exactly the prefix of the same length in `u`.
The inequality `length_le_subst` guarantees these images exhaust the infinite word. -/
theorem subst_wordPrefix (k : ℕ) :
    subst (wordPrefix k) = wordPrefix (subst (wordPrefix k)).length := by
  have hp := wordPrefix_isPrefix_block k k (length_lt_block k).le
  have hs : List.IsPrefix (subst (wordPrefix k)) (block (k + 1)) := hp.flatMap letterImage
  exact (List.prefix_iff_eq_take.mp hs).trans
    (block_take_eq_wordPrefix (k + 1) _ hs.length_le)

end RauzyN4.TetranacciFixedWord
