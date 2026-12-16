import RauzyNonball.ArithmeticLinear

/-! Proper prefixes of the genuine iterated substitution and their finite binary codes. -/

namespace RauzyNonball
open Finset
open scoped BigOperators

def substLetter (p : ℕ) : Fin (p+1) → List (Fin (p+1)) :=
  Fin.lastCases [0] (fun j => [0,j.succ])

def substitute (p : ℕ) (w : List (Fin (p+1))) := w.flatMap (substLetter p)

def substIterate (p : ℕ) (k : ℕ) : List (Fin (p+1)) := (substitute p)^[k] [0]

def letterCount {n : ℕ} (w : List (Fin n)) (i : Fin n) : ℤ := w.count i

@[simp] theorem letterCount_nil {n : ℕ} : letterCount ([] : List (Fin n)) = 0 := by
  funext i; simp [letterCount]

@[simp] theorem letterCount_append {n : ℕ} (w v : List (Fin n)) :
    letterCount (w++v) = letterCount w + letterCount v := by
  funext i; simp [letterCount]

theorem letterCount_singleton {n : ℕ} (j i : Fin n) :
    letterCount [j] i = if i=j then 1 else 0 := by
  by_cases e : i=j
  · subst i; simp [letterCount]
  · simp [letterCount, List.count_cons_of_ne (Ne.symm e), e]

@[simp] theorem letterCount_zero (p : ℕ) : letterCount ([0] : List (Fin (p+1))) = unitVec := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [letterCount_singleton, Fin.succ_ne_zero]

theorem letterCount_substLetter {p : ℕ} (j : Fin (p+1)) :
    letterCount (substLetter p j) = companion (letterCount [j]) := by
  have he (i : Fin (p+1)) : (∑ k, letterCount [i] k) = 1 := by simp [letterCount_singleton]
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) j <;> clear j
  · refine Fin.cases ?_ (fun l => ?_) i
    · rw [companion_zero, he]; simp [substLetter,letterCount_singleton]
    · have hne : Fin.last p ≠ l.castSucc := by
        intro h; have h' := congrArg Fin.val h; simp at h'; omega
      simp [substLetter,letterCount_singleton,Fin.succ_ne_zero,hne.symm]
  · have hh : letterCount (substLetter p k.castSucc) =
        letterCount ([0] : List (Fin (p+1))) + letterCount [k.succ] := by
      rw [← letterCount_append]; simp [substLetter]
    rw [hh]
    refine Fin.cases ?_ (fun l => ?_) i
    · rw [companion_zero,he]
      simp [letterCount_singleton,(Fin.succ_ne_zero k).symm]
    · simp [letterCount_singleton]

theorem letterCount_substitute {p : ℕ} (w : List (Fin (p+1))) :
    letterCount (substitute p w) = companion (letterCount w) := by
  induction w with
  | nil => simp [substitute]
  | cons i w ih =>
    change letterCount (substLetter p i ++ substitute p w) = _
    rw [letterCount_append, ih, letterCount_substLetter, ← companion_add, ← letterCount_append]
    rfl

/-- The occurrence of a letter with precisely the indicated proper prefix. -/
def Before {α : Type*} (q : List α) (j : α) (w : List α) : Prop := ∃ s, w = q ++ j :: s

private theorem before_cons {α : Type*} (q : List α) (i j : α) (w : List α) :
    Before q j (i::w) ↔ (q=[] ∧ i=j) ∨ ∃ t, q=i::t ∧ Before t j w := by
  cases q with
  | nil => simp [Before]
  | cons a q => simp [Before, and_assoc, eq_comm]

@[simp] private theorem before_empty {α : Type*} (q : List α) (i : α) : ¬ Before q i [] := by
  simp [Before]

private theorem before_singleton {α : Type*} (q : List α) (i a : α) :
    Before q i [a] ↔ q=[] ∧ i=a := by
  rw [before_cons]; simp [eq_comm]

private theorem before_pair {α : Type*} (q : List α) (i a b : α) :
    Before q i [a,b] ↔ (q=[] ∧ i=a) ∨ (q=[a] ∧ i=b) := by
  rw [before_cons]; simp only [before_singleton]; aesop

private theorem before_append {α : Type*} (q : List α) (j : α) (u v : List α) :
    Before q j (u++v) ↔ Before q j u ∨ ∃ t, q=u++t ∧ Before t j v := by
  induction u generalizing q with
  | nil => simp [Before]
  | cons a w ih =>
    simp only [List.cons_append, before_cons]
    constructor
    · rintro (h | ⟨s,rfl,hs⟩)
      · exact Or.inl (Or.inl h)
      · rcases (ih s).mp hs with h | ⟨t,rfl,h⟩
        · exact Or.inl (Or.inr ⟨s,rfl,h⟩)
        · exact Or.inr ⟨t,rfl,h⟩
    · rintro ((h | ⟨s,rfl,hs⟩) | ⟨t,rfl,ht⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s,rfl,(ih s).mpr (Or.inl hs)⟩
      · exact Or.inr ⟨w++t,rfl,(ih _).mpr (Or.inr ⟨t,rfl,ht⟩)⟩

private theorem before_flatMap {α β : Type*} (f : α → List β) (q : List β) (j : β) (w : List α) :
    Before q j (w.flatMap f) ↔
      ∃ u i s, Before u i w ∧ Before s j (f i) ∧ q=u.flatMap f++s := by
  induction w generalizing q with
  | nil => simp [Before]
  | cons a w ih =>
    rw [List.flatMap_cons, before_append]
    constructor
    · rintro (h | ⟨t,rfl,ht⟩)
      · exact ⟨[],a,q,⟨w,rfl⟩,h,rfl⟩
      · obtain ⟨u,i,s,hu,hs,rfl⟩ := (ih t).mp ht
        exact ⟨a::u,i,s,(before_cons _ _ _ _).mpr (Or.inr ⟨u,rfl,hu⟩),hs,by simp⟩
    · rintro ⟨u,i,s,hu,hs,rfl⟩
      rcases (before_cons _ _ _ _).mp hu with ⟨rfl,rfl⟩ | ⟨v,rfl,hv⟩
      · exact Or.inl hs
      · exact Or.inr ⟨v.flatMap f ++ s,by simp,(ih _).mpr ⟨v,i,s,hv,hs,rfl⟩⟩

def PrefixOccurrence {n : ℕ} (w : List (Fin n)) (v : Fin n → ℤ) (i : Fin n) : Prop :=
  ∃ q, Before q i w ∧ letterCount q = v

theorem prefixOccurrence_substitute {p : ℕ} (w : List (Fin (p+1))) (v : Fin (p+1) → ℤ)
    (i : Fin (p+1)) :
    PrefixOccurrence (substitute p w) v i ↔
      (i=0 ∧ ∃ u j, PrefixOccurrence w u j ∧ v=companion u) ∨
      ∃ j : Fin p, i=j.succ ∧ ∃ u, PrefixOccurrence w u j.castSucc ∧ v=unitVec+companion u := by
  have hc (j : Fin (p+1)) (s : List (Fin (p+1))) : Before s i (substLetter p j) ↔
      (s=[] ∧ i=0) ∨ ∃ l : Fin p, j=l.castSucc ∧ i=l.succ ∧ s=[0] := by
    induction j using Fin.lastCases with
    | last =>
      have hne (l : Fin p) : Fin.last p ≠ l.castSucc := by
        intro h; have h' := congrArg Fin.val h; simp at h'; omega
      rw [substLetter,Fin.lastCases_last,before_singleton]
      constructor
      · exact Or.inl
      · rintro (h | ⟨l,he,_⟩)
        · exact h
        · exact (hne l he).elim
    | cast l =>
      rw [substLetter,Fin.lastCases_castSucc,before_pair]
      simp only [Fin.castSucc_inj,exists_eq_left']; tauto
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨u,j,s,hu,hs,rfl⟩ := (before_flatMap _ _ _ w).mp hq
    rcases (hc j s).mp hs with ⟨rfl,rfl⟩ | ⟨l,rfl,rfl,rfl⟩
    · exact Or.inl ⟨rfl,letterCount u,j,⟨u,hu,rfl⟩,by simpa [substitute] using letterCount_substitute u⟩
    · exact Or.inr ⟨l,rfl,letterCount u,⟨u,hu,rfl⟩,by
        change letterCount (substitute p u ++ [0]) = _
        rw [letterCount_append, letterCount_substitute, letterCount_zero]
        exact add_comm _ _⟩
  · rintro (⟨rfl,_,j,⟨u,hu,rfl⟩,rfl⟩ | ⟨l,rfl,_,⟨u,hu,rfl⟩,rfl⟩)
    · refine ⟨substitute p u,(before_flatMap _ _ _ _).mpr ⟨u,j,[],hu,?_,by simp [substitute]⟩,
        letterCount_substitute u⟩
      exact (hc j []).mpr (Or.inl ⟨rfl,rfl⟩)
    · refine ⟨substitute p u ++ [0],(before_flatMap _ _ _ _).mpr ⟨u,l.castSucc,[0],hu,?_,rfl⟩,?_⟩
      · exact (hc _ _).mpr (Or.inr ⟨l,rfl,rfl,rfl⟩)
      · rw [letterCount_append, letterCount_substitute, letterCount_zero]
        exact add_comm _ _

def frontOnes : List Bool → ℕ
  | [] => 0
  | false :: _ => 0
  | true :: w => frontOnes w + 1

def AdmissibleWord (n : ℕ) : List Bool → Prop
  | [] => True
  | b :: w => frontOnes (b::w) < n ∧ AdmissibleWord n w

theorem frontOnes_lt {n : ℕ} (hn : 0 < n) {w : List Bool} (hw : AdmissibleWord n w) :
    frontOnes w < n := by cases w with | nil => exact hn | cons b w => exact hw.1

/-- The complete finite coding of every proper prefix in the n-bonacci substitution tree. -/
theorem prefixOccurrence_substIterate (p m : ℕ) (v : Fin (p+1) → ℤ) (i : Fin (p+1)) :
    PrefixOccurrence (substIterate p m) v i ↔
      ∃ w : List Bool, w.length=m ∧ AdmissibleWord (p+1) w ∧
        frontOnes w = i.val ∧ wordCount (p+1) w = v := by
  induction m generalizing v i with
  | zero =>
    change PrefixOccurrence [0] v i ↔ _
    constructor
    · rintro ⟨q,hq,hv⟩
      obtain ⟨rfl,rfl⟩ := (before_singleton q i 0).mp hq
      exact ⟨[],rfl,trivial,rfl,by simpa [wordCount] using hv⟩
    · rintro ⟨w,hw,_,hi,hv⟩
      obtain rfl := List.length_eq_zero_iff.mp hw
      have he : i=0 := Fin.ext hi.symm
      exact ⟨[],(before_singleton _ _ _).mpr ⟨rfl,he⟩,by simpa [wordCount] using hv⟩
  | succ m ih =>
    rw [substIterate, Function.iterate_succ_apply', prefixOccurrence_substitute]
    change ((i=0 ∧ ∃ u j, PrefixOccurrence (substIterate p m) u j ∧ _) ∨ _) ↔ _
    constructor
    · rintro (⟨rfl,u,j,hu,rfl⟩ | ⟨j,rfl,u,hu,rfl⟩)
      · obtain ⟨w,hw,hl,_,rfl⟩ := (ih _ _).mp hu
        exact ⟨false::w,by simp [hw],⟨by simp [frontOnes],hl⟩,rfl,by simp [wordCount]⟩
      · obtain ⟨w,hw,hl,hj,rfl⟩ := (ih _ _).mp hu
        exact ⟨true::w,by simp [hw],⟨by simp [frontOnes,hj],hl⟩,
          by simp [frontOnes,hj],by simp [wordCount]⟩
    · rintro ⟨w,hw,hl,hi,rfl⟩
      cases w with
      | nil => simp at hw
      | cons b w =>
        have hw' : w.length = m := by simpa using hw
        cases b with
        | false =>
          have hi' : i=0 := Fin.ext (by simpa [frontOnes] using hi.symm)
          let j : Fin (p+1) := ⟨frontOnes w, frontOnes_lt (by omega) hl.2⟩
          exact Or.inl ⟨hi',wordCount _ w,j,(ih _ _).mpr ⟨w,hw',hl.2,rfl,rfl⟩,
            by simp [wordCount]⟩
        | true =>
          have hj : frontOnes w < p := by simpa [frontOnes] using hl.1
          let j : Fin p := ⟨frontOnes w,hj⟩
          exact Or.inr ⟨j,Fin.ext hi.symm,wordCount _ w,(ih _ _).mpr ⟨w,hw',hl.2,rfl,rfl⟩,
            by simp [wordCount]⟩

#print axioms letterCount_substitute
#print axioms prefixOccurrence_substitute
#print axioms prefixOccurrence_substIterate
end RauzyNonball
