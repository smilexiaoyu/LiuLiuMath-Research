import RauzyNonball.Arithmetic

namespace RauzyNonball
open Finset
open scoped BigOperators

variable {n : ℕ} {R : Type*}

@[simp] theorem companion_add [AddCommMonoid R] (u v : Fin n → R) :
    companion (u+v) = companion u + companion v := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ p =>
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [sum_add_distrib]

@[simp] theorem companion_zero_vec [AddCommMonoid R] :
    companion (0 : Fin n → R) = 0 := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ p => funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] theorem companion_sub [AddCommGroup R] (u v : Fin n → R) :
    companion (u-v) = companion u - companion v := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ p => funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [sum_sub_distrib]

theorem invCompanion_sub [AddCommGroup R] (u v : Fin n → R) :
    invCompanion (u-v) = invCompanion u - invCompanion v := by
  conv_rhs => rw [← invCompanion_companion (invCompanion u - invCompanion v)]
  simp

theorem carryStep_sub (u v : Fin n → ℤ) (a b : ℤ) :
    carryStep u a - carryStep v b = carryStep (u-v) (a-b) := by
  rw [carryStep, carryStep, ← invCompanion_sub, carryStep, sub_smul]
  congr 1
  abel

theorem nu_eq_min (c : Fin n → ℤ) :
    nu c = min (∑ i, max (c i) 0) (∑ i, max (-c i) 0) := by
  have e : ∑ i, c i = (∑ i, max (c i) 0) - ∑ i, max (-c i) 0 := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by omega
  unfold nu
  omega

@[simp] theorem nu_neg (c : Fin n → ℤ) : nu (-c) = nu c := by
  rw [nu_eq_min, nu_eq_min]; simp [min_comm]

theorem nu_sub_comm (u v : Fin n → ℤ) : nu (u-v) = nu (v-u) := by
  rw [← nu_neg (v-u), neg_sub]

theorem nu_nonneg (c : Fin n → ℤ) : 0 ≤ nu c := by
  rw [nu_eq_min, le_min_iff]
  exact ⟨sum_nonneg (fun i _ => le_max_right _ _), sum_nonneg (fun i _ => le_max_right _ _)⟩

/-- Integral count-vector polynomial of a word, with its zeroth (leftmost) digit first. -/
def wordCount (n : ℕ) : List Bool → (Fin n → ℤ)
  | [] => 0
  | a :: w => (if a then unitVec else 0) + companion (wordCount n w)

theorem wordCount_append (n : ℕ) (w u : List Bool) :
    wordCount n (w++u) = wordCount n w + companion^[w.length] (wordCount n u) := by
  induction w with
  | nil => simp [wordCount]
  | cons a w ih =>
    simp only [List.cons_append, wordCount, ih, companion_add, List.length_cons,
      Function.iterate_succ_apply', add_assoc]

theorem intCast_companion (c : Fin n → ℤ) :
    (fun i => ((companion c i : ℤ) : ℝ)) = companion (fun i => (c i : ℝ)) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ p => funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The relative carry after reading two words in parallel is the inverse companion power
of their literal difference of count-vector polynomials. -/
def wordState (n : ℕ) (w : List Bool) : Fin n → ℤ :=
  invCompanion^[w.length] (wordCount n w)

theorem wordState_append_digit (n : ℕ) (w : List Bool) (b : Bool) :
    wordState n (w++[b]) = carryStep (wordState n w) (if b then 1 else 0) := by
  have hi : Function.LeftInverse (invCompanion (R := ℤ) (n := n))
      (companion (R := ℤ) (n := n)) := invCompanion_companion
  have addinv (x y : Fin n → ℤ) :
      invCompanion (x+y) = invCompanion x + invCompanion y := by
    conv_rhs => rw [← invCompanion_companion (invCompanion x + invCompanion y)]
    simp
  have addit (k : ℕ) (x y : Fin n → ℤ) :
      invCompanion^[k] (x+y) = invCompanion^[k] x + invCompanion^[k] y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, addinv, Function.iterate_succ_apply',
                       Function.iterate_succ_apply']
  unfold wordState
  rw [wordCount_append]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Function.iterate_succ_apply', addit, hi.iterate w.length (wordCount n [b])]
  cases b <;> simp [carryStep, wordCount]

/-- Subtracting a bounded comparison trajectory gives the exact eventual product identity
for the two queue markers in the source argument. -/
theorem bounded_comparison_product_zero (c q : ℕ → Fin (n+1) → ℤ) (a b : ℕ → ℤ)
    (hc : ∀ t, c (t+1) = carryStep (c t) (a t))
    (hq : ∀ t, q (t+1) = carryStep (q t) (b t))
    (digit : ∀ t, -1 ≤ a t - b t ∧ a t - b t ≤ 1)
    (bc : ∃ B : ℤ, ∀ t i, |c t i| ≤ B) (bq : ∃ B : ℤ, ∀ t i, |q t i| ≤ B) :
    ∃ T, ∀ t ≥ T,
      ((c t 0 - ∑ i, c t i) - (q t 0 - ∑ i, q t i)) *
      ((c t 0 - (∑ i, c t i) + a t) - (q t 0 - (∑ i, q t i) + b t)) = 0 := by
  obtain ⟨C,hC⟩ := bc
  obtain ⟨Q,hQ⟩ := bq
  have bd : ∃ B : ℤ, ∀ t i, |(c t - q t) i| ≤ B := by
    refine ⟨C+Q,fun t i => ?_⟩
    have h₁ := abs_le.mp (hC t i)
    have h₂ := abs_le.mp (hQ t i)
    change |c t i - q t i| ≤ C+Q
    rw [abs_le]; omega
  obtain ⟨T,hT⟩ := bounded_carry_eventually_product_zero (fun t => c t-q t)
    (fun t => a t-b t) (fun t => by rw [hc,hq,carryStep_sub]) digit bd
  refine ⟨T,fun t ht => ?_⟩
  have hh := hT t ht
  simp only [Pi.sub_apply, Finset.sum_sub_distrib] at hh
  convert hh using 1
  ring

theorem bounded_carry_eventually_flat_nu (c : ℕ → Fin n → ℤ) (d : ℕ → ℤ)
    (step : ∀ t, c (t+1) = carryStep (c t) (d t)) (digit : ∀ t, -1 ≤ d t ∧ d t ≤ 1)
    (bounded : ∃ B : ℤ, ∀ t i, |c t i| ≤ B) :
    ∃ T, ∀ t ≥ T, nu (c t) = nu (c T) := by
  obtain ⟨B,hB⟩ := bounded
  have hm : Monotone fun t => nu (c t) := monotone_nat_of_le_succ fun t => by
    rw [step]; exact nu_le_carryStep _ (digit t).1 (digit t).2
  have hb : BddAbove (Set.range fun t => nu (c t)) := by
    refine ⟨(n:ℤ)*|B|,fun y ⟨t,he⟩ => he ▸ ?_⟩
    calc
      nu (c t) ≤ ∑ i, max (c t i) 0 := sub_le_self _ (le_max_right _ _)
      _ ≤ ∑ _ : Fin n, |B| := sum_le_sum fun i _ =>
        max_le ((abs_le.mp (hB t i)).2.trans (le_abs_self _)) (abs_nonneg _)
      _ = _ := by simp
  obtain ⟨T,hT⟩ := Int.csSup_mem (Set.range_nonempty _) hb
  exact ⟨T,fun t ht => le_antisymm ((le_csSup hb (Set.mem_range_self t)).trans_eq hT.symm) (hm ht)⟩

#print axioms bounded_comparison_product_zero
#print axioms bounded_carry_eventually_flat_nu
#print axioms carryStep_sub
#print axioms nu_eq_min
#print axioms nu_sub_comm
#print axioms wordState_append_digit
end RauzyNonball
