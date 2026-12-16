import RauzyNonball.ModelOriginalTile

/-! The increasing substitution iterates define a single infinite word, whose full prefix closure is the tile. -/

noncomputable section
namespace RauzyNonball
open List Set

private theorem substitute_iterate_append (p m : ℕ) (u v : List (Fin (p+1))) :
    (substitute p)^[m] (u++v) = (substitute p)^[m] u ++ (substitute p)^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih, substitute, List.flatMap_append]

private theorem length_le_substitute {p : ℕ} (w : List (Fin (p+1))) :
    w.length ≤ (substitute p w).length := by
  have h (i : Fin (p+1)) : 0 < (substLetter p i).length := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [substLetter]
  induction w with
  | nil => simp
  | cons i w ih =>
    change w.length+1 ≤ (substLetter p i ++ substitute p w).length
    rw [List.length_append]; have := h i; omega

private theorem length_le_substitute_iterate (p m : ℕ) (w : List (Fin (p+1))) :
    w.length ≤ ((substitute p)^[m] w).length := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans (length_le_substitute _)

theorem substIterate_succ_append {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ∃ tail : List (Fin (p+1)), 0 < tail.length ∧ substIterate p (m+1) = substIterate p m ++ tail := by
  let j : Fin p := ⟨0,hp⟩
  have he : substLetter p 0 = [0,j.succ] := by
    change substLetter p j.castSucc = _; simp [substLetter]
  refine ⟨(substitute p)^[m] [j.succ], ?_, ?_⟩
  · exact lt_of_lt_of_le (by simp : 0 < [j.succ].length) (length_le_substitute_iterate _ _ _)
  · rw [substIterate, Function.iterate_succ_apply]
    have h : substitute p [0] = [0] ++ [j.succ] := by simp [substitute, he]
    rw [h, substitute_iterate_append]
    rfl

theorem substIterate_length_lower {p : ℕ} (hp : 0 < p) (m : ℕ) :
    m+1 ≤ (substIterate p m).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨s,hs,he⟩ := substIterate_succ_append hp m
    rw [he, List.length_append]; omega

theorem substIterate_isPrefix {p k m : ℕ} (hp : 0 < p) (hk : k ≤ m) :
    substIterate p k <+: substIterate p m := by
  induction m, hk using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    obtain ⟨s,_,he⟩ := substIterate_succ_append hp m
    exact ih.trans ⟨s,he.symm⟩

/-- The infinite word obtained as the nested limit of σᵐ(0) at alphabet size p+1. -/
def fixedWord (p t : ℕ) : Fin (p+1) := (substIterate p (t+1)).getD t 0

theorem fixedWord_agrees {p : ℕ} (hp : 0 < p) (m j : ℕ) (hj : j < (substIterate p m).length) :
    fixedWord p j = (substIterate p m)[j] := by
  have hs : j < (substIterate p (j+1)).length := by have := substIterate_length_lower hp (j+1); omega
  rw [fixedWord,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hs,Option.getD_some]
  rcases le_total (j+1) m with h | h
  · exact (substIterate_isPrefix hp h).getElem hs
  · exact ((substIterate_isPrefix hp h).getElem hj).symm

def fixedPrefix (p h : ℕ) : List (Fin (p+1)) := List.ofFn fun i : Fin h => fixedWord p i.val

theorem take_substIterate_eq_fixedPrefix {p : ℕ} (hp : 0 < p) (m h : ℕ)
    (hh : h ≤ (substIterate p m).length) :
    (substIterate p m).take h = fixedPrefix p h := by
  apply List.ext_getElem
  · simp [List.length_take_of_le hh,fixedPrefix]
  · intro j hj hk
    have hj' : j < (substIterate p m).length :=
      lt_of_lt_of_le (by simpa [List.length_take_of_le hh] using hj : j < h) hh
    simp [fixedPrefix,List.getElem_take,fixedWord_agrees hp m j hj']

/-- Substituting any finite prefix of the infinite word yields a prefix of the same word. -/
theorem substitute_fixedPrefix {p : ℕ} (hp : 0 < p) (h : ℕ) :
    substitute p (fixedPrefix p h) = fixedPrefix p (substitute p (fixedPrefix p h)).length := by
  have hle : h ≤ (substIterate p h).length := Nat.le_of_lt (substIterate_length_lower hp h)
  have hpre : fixedPrefix p h <+: substIterate p h := by
    rw [← take_substIterate_eq_fixedPrefix hp h h hle]; exact List.take_prefix _ _
  have hsub : substitute p (fixedPrefix p h) <+: substIterate p (h+1) := by
    rw [substIterate,Function.iterate_succ_apply']
    exact hpre.flatMap (substLetter p)
  rw [← take_substIterate_eq_fixedPrefix hp (h+1) _ hsub.length_le]
  exact List.prefix_iff_eq_take.mp hsub

theorem exists_prefixOccurrence_iff_fixed {p : ℕ} (hp : 0 < p) (v : Fin (p+1) → ℤ) (i : Fin (p+1)) :
    (∃ m, PrefixOccurrence (substIterate p m) v i) ↔
      ∃ h, fixedWord p h = i ∧ letterCount (fixedPrefix p h) = v := by
  constructor
  · rintro ⟨m,q,⟨s,he⟩,rfl⟩
    have hh : q.length < (substIterate p m).length := by rw [he]; simp
    refine ⟨q.length,?_,?_⟩
    · have hget : (substIterate p m).getD q.length 0 = i := by
        rw [he]; simp [List.getD_eq_getElem?_getD]
      simpa [fixedWord_agrees hp m _ hh,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh] using hget
    · rw [← take_substIterate_eq_fixedPrefix hp m _ hh.le,he,List.take_left]
  · rintro ⟨h,hi,rfl⟩
    have hh : h < (substIterate p h).length := substIterate_length_lower hp h
    refine ⟨h,fixedPrefix p h,⟨(substIterate p h).drop (h+1),?_⟩,rfl⟩
    rw [← hi,fixedWord_agrees hp h h hh,← take_substIterate_eq_fixedPrefix hp h h hh.le]
    have e := List.take_append_drop h (substIterate p h)
    rw [List.drop_eq_getElem_cons hh] at e
    exact e.symm

def fixedWordPrefixValues (p : ℕ) : Set (Plane (p+1)) :=
  Set.range fun h => project (p+1) (fun i => (letterCount (fixedPrefix p h) i : ℝ))

theorem substitutionPrefixValues_eq_fixedWordPrefixValues {p : ℕ} (hp : 0 < p) :
    substitutionPrefixValues p = fixedWordPrefixValues p := by
  ext x
  constructor
  · rintro ⟨m,v,i,ho,rfl⟩
    obtain ⟨h,_,hv⟩ := (exists_prefixOccurrence_iff_fixed hp v i).mp ⟨m,ho⟩
    exact ⟨h,by dsimp only; rw [hv]⟩
  · rintro ⟨h,rfl⟩
    have ho := (exists_prefixOccurrence_iff_fixed hp (letterCount (fixedPrefix p h)) (fixedWord p h)).mpr
      ⟨h,rfl,rfl⟩
    obtain ⟨m,hm⟩ := ho
    exact ⟨m,_,_,hm,rfl⟩

/-- Original total Rauzy tile: closure of projected letter counts of all prefixes of the fixed word. -/
theorem fullTile_eq_fixedWordPrefixClosure {p : ℕ} (hp : 0 < p) :
    fullTile (p+1) = closure (fixedWordPrefixValues p) := by
  rw [fullTile_eq_closure_substitutionPrefixes, substitutionPrefixValues_eq_fixedWordPrefixValues hp]

/-- The standard fixed-word prefix-closure tile indexed by the alphabet size itself. -/
def standardFixedTile : (n : ℕ) → Set (Plane n)
  | 0 => ∅
  | p+1 => closure (fixedWordPrefixValues p)

theorem standardFixedTile_eq_fullTile {n : ℕ} (hn : 2 ≤ n) : standardFixedTile n = fullTile n := by
  cases n with
  | zero => omega
  | succ p => exact (fullTile_eq_fixedWordPrefixClosure (by omega : 0 < p)).symm

#print axioms exists_prefixOccurrence_iff_fixed
#print axioms standardFixedTile_eq_fullTile
#print axioms substIterate_succ_append
#print axioms fixedWord_agrees
#print axioms substitute_fixedPrefix
#print axioms fullTile_eq_fixedWordPrefixClosure
end RauzyNonball
