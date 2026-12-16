import RauzyNonball.ModelCoding
import RauzyNonball.ModelSubstitution

/-! Equality of the full convergent-series tile with the closure of projected substitution prefixes. -/

noncomputable section
namespace RauzyNonball
open Set
open scoped BigOperators

def paddedDigits (w : List Bool) (j : ℕ) : Bool := w.getD j false

@[simp] theorem paddedDigits_nil (j : ℕ) : paddedDigits [] j = false := by simp [paddedDigits]

@[simp] theorem paddedDigits_cons_zero (b : Bool) (w : List Bool) :
    paddedDigits (b::w) 0 = b := List.getD_cons_zero

@[simp] theorem paddedDigits_cons_succ (b : Bool) (w : List Bool) (j : ℕ) :
    paddedDigits (b::w) (j+1) = paddedDigits w j := List.getD_cons_succ

theorem paddedDigits_frontOnes (w : List Bool) : paddedDigits w (frontOnes w) = false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [frontOnes, ih]

theorem paddedDigits_before_frontOnes (w : List Bool) (j : ℕ) (hj : j < frontOnes w) :
    paddedDigits w j = true := by
  induction w generalizing j with
  | nil => simp [frontOnes] at hj
  | cons b w ih =>
    cases b with
    | false => simp [frontOnes] at hj
    | true =>
      cases j with
      | zero => rfl
      | succ j => exact (paddedDigits_cons_succ _ _ _).trans (ih j (by simpa [frontOnes] using hj))

theorem legal_paddedDigits_iff {n : ℕ} (hn : 0 < n) (w : List Bool) :
    Legal n (paddedDigits w) ↔ AdmissibleWord n w := by
  induction w with
  | nil => exact ⟨fun _ => trivial, fun _ k => ⟨⟨0,hn⟩,by simp⟩⟩
  | cons b w ih =>
    constructor
    · intro h
      have hfront : frontOnes (b::w) < n := by
        obtain ⟨i,hi⟩ := h 0
        by_contra! hh
        have hv := paddedDigits_before_frontOnes (b::w) i.val (lt_of_lt_of_le i.isLt hh)
        simp [hv] at hi
      refine ⟨hfront, ih.mp ?_⟩
      intro k
      obtain ⟨i,hi⟩ := h (k+1)
      exact ⟨i,by simpa [Nat.succ_add] using hi⟩
    · rintro ⟨hf,hw⟩ k
      cases k with
      | zero => exact ⟨⟨_,hf⟩,by simpa using paddedDigits_frontOnes (b::w)⟩
      | succ k =>
        obtain ⟨i,hi⟩ := ih.mpr hw k
        exact ⟨i,by simpa [Nat.succ_add] using hi⟩

theorem truncate_paddedDigits (w : List Bool) :
    truncateStream (paddedDigits w) w.length = paddedDigits w := by
  funext j
  by_cases h : j < w.length
  · simp [truncateStream,h]
  · simp [truncateStream,paddedDigits,h,List.getD_eq_getElem?_getD]

theorem paddedDigits_ofFn (a : ℕ → Bool) (h : ℕ) :
    paddedDigits (List.ofFn (fun i : Fin h => a i.val)) = truncateStream a h := by
  funext j; by_cases hj : j < h <;> simp [paddedDigits,List.getD_eq_getElem?_getD,truncateStream,hj]

theorem address_paddedDigits {n : ℕ} (hn : 0 < n) (w : List Bool) :
    address n (paddedDigits w) = project n (fun i => (wordCount n w i : ℝ)) := by
  induction w with
  | nil =>
    simp [address, digitTerm, wordCount, paddedDigits]
    exact (map_zero (project n)).symm
  | cons b w ih =>
    have h := address_split hn (paddedDigits (b::w)) 1
    simp only [Finset.sum_range_one, pow_one] at h
    have ht : (fun j => paddedDigits (b::w) (1+j)) = paddedDigits w := by
      funext j; simp [Nat.add_comm 1 j]
    rw [ht, ih, H_project] at h
    have hc (i : Fin n) := congrFun (intCast_companion (wordCount n w)) i
    have he (i : Fin n) : (unitVec (R := ℤ) i : ℝ) = unitVec (R := ℝ) i := by simp [unitVec]
    cases b <;> simp [wordCount, digitTerm, hc, he, digitPoint] at h ⊢ <;>
      simpa [← map_add, Pi.add_def] using h

/-- Every proper prefix before any letter of any genuine substitution iterate contributes. -/
def substitutionPrefixValues (p : ℕ) : Set (Plane (p+1)) :=
  {x | ∃ (m : ℕ) (v : Fin (p+1) → ℤ) (i : Fin (p+1)),
    PrefixOccurrence (substIterate p m) v i ∧ project _ (fun j => (v j : ℝ)) = x}

theorem substitutionPrefixValues_eq_finiteValues (p : ℕ) :
    substitutionPrefixValues p = finiteValues (p+1) := by
  let n := p+1
  have hn : 0 < p+1 := Nat.succ_pos p
  ext x
  constructor
  · rintro ⟨m,v,i,hv,rfl⟩
    obtain ⟨w,_,hw,_,rfl⟩ := (prefixOccurrence_substIterate _ _ _ _).mp hv
    refine ⟨paddedDigits w,w.length,(legal_paddedDigits_iff hn w).mpr hw,?_⟩
    rw [← address_truncate, truncate_paddedDigits, address_paddedDigits hn]
  · rintro ⟨a,h,ha,rfl⟩
    let w := List.ofFn (fun i : Fin h => a i.val)
    have hw : AdmissibleWord (p+1) w := (legal_paddedDigits_iff hn _).mp
      (by rw [show paddedDigits w = truncateStream a h from paddedDigits_ofFn _ _]; exact ha.truncate h)
    let i : Fin (p+1) := ⟨frontOnes w,frontOnes_lt hn hw⟩
    refine ⟨h,wordCount (p+1) w,i,(prefixOccurrence_substIterate _ _ _ _).mpr
      ⟨w,List.length_ofFn,hw,rfl,rfl⟩,?_⟩
    rw [← address_paddedDigits hn, show paddedDigits w = truncateStream a h from paddedDigits_ofFn _ _,
        address_truncate]

/-- The address model is the closure of the projected count vectors of all standard substitution prefixes. -/
theorem fullTile_eq_closure_substitutionPrefixes (p : ℕ) :
    fullTile (p+1) = closure (substitutionPrefixValues p) := by
  rw [substitutionPrefixValues_eq_finiteValues, fullTile_eq_closure_finiteValues (Nat.succ_pos p)]

#print axioms legal_paddedDigits_iff
#print axioms address_paddedDigits
#print axioms fullTile_eq_closure_substitutionPrefixes
end RauzyNonball
