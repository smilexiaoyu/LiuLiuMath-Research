import RauzyNonball.ModelCoding

/-! A zero resets the legality automaton, giving genuine affine copies of the entire tile. -/

noncomputable section
namespace RauzyNonball
open Set Finset
open scoped BigOperators

def initialBits (a : ℕ → Bool) (h : ℕ) := List.ofFn (fun i : Fin h => a i.val)

def resetStream (a b : ℕ → Bool) (h k : ℕ) : Bool :=
  if k < h then a k else if k = h then false else b (k-(h+1))

theorem legal_resetStream {n : ℕ} {a b : ℕ → Bool}
    (ha : Legal n a) (hb : Legal n b) (h : ℕ) : Legal n (resetStream a b h) := by
  intro k
  by_cases hbefore : k+n ≤ h
  · obtain ⟨i,hi⟩ := ha k
    exact ⟨i, by simp [resetStream, show k+i.val<h by have := i.isLt; omega, hi]⟩
  by_cases hafter : h < k
  · obtain ⟨i,hi⟩ := hb (k-(h+1))
    have e : k+i.val-(h+1) = k-(h+1)+i.val := by omega
    exact ⟨i,by simp [resetStream,show ¬ k+i.val<h by omega,show k+i.val≠h by omega,e,hi]⟩
  · let i : Fin n := ⟨h-k,by omega⟩
    have e : k+i.val = h := by dsimp [i]; omega
    exact ⟨i, by simp [resetStream,e]⟩

theorem hasPrefix_initialBits_reset_iff (a c : ℕ → Bool) (h : ℕ) :
    HasPrefix (initialBits a h ++ [false]) c ↔ (∀ j < h, c j = a j) ∧ c h = false := by
  let w := initialBits a h
  have hw : w.length = h := List.length_ofFn
  have hl : (w ++ [false]).length = h+1 := by simp [hw]
  constructor
  · intro hc
    constructor
    · intro j hj
      have he := hc ⟨j,by change j < (w++[false]).length; rw [hl]; omega⟩
      change c j = (w++[false])[j] at he
      rw [List.getElem_append_left (by omega)] at he
      simpa [w,initialBits] using he
    · have he := hc ⟨h,by change h < (w++[false]).length; rw [hl]; omega⟩
      change c h = (w++[false])[h] at he
      simpa [List.getElem_append_right (by omega : w.length ≤ h), hw] using he
  · rintro ⟨hc,hf⟩ i
    have hi : i.val < h+1 := by simpa [w,initialBits] using i.isLt
    change c i.val = (w++[false])[i.val]
    by_cases hlt : i.val < h
    · rw [List.getElem_append_left (by omega)]
      simpa [w,initialBits] using hc i.val hlt
    · have e : i.val = h := by omega
      rw [List.getElem_append_right (by omega)]; simp [e,hw,hf]

private theorem sum_before_reset {n h : ℕ} {a c : ℕ → Bool}
    (hc : ∀ j < h, c j = a j) (hf : c h = false) :
    (∑ j ∈ range (h+1), digitTerm n c j) = ∑ j ∈ range h, digitTerm n a j := by
  rw [sum_range_succ]
  simp only [digitTerm,hf,Bool.false_eq_true,ite_false,add_zero]
  exact sum_congr rfl fun j hj => by rw [hc j (mem_range.mp hj)]

/-- A prefix followed by one zero admits every legal tail. -/
theorem cylinder_reset_affine {n : ℕ} (hn : 0 < n) {a : ℕ → Bool} (ha : Legal n a) (h : ℕ) :
    cylinder n (initialBits a h ++ [false]) =
      (fun x => (∑ j ∈ range h, digitTerm n a j) + (H n ^ (h+1)) x) '' fullTile n := by
  ext x
  constructor
  · rintro ⟨c,⟨hl,hp⟩,rfl⟩
    obtain ⟨hc,hf⟩ := (hasPrefix_initialBits_reset_iff a c h).mp hp
    refine ⟨address n (fun j => c (h+1+j)),⟨_,hl.shift (h+1),rfl⟩,?_⟩
    rw [address_split hn c (h+1), sum_before_reset hc hf]
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    let c := resetStream a b h
    have hc (j : ℕ) (hj : j < h) : c j = a j := by simp [c,resetStream,hj]
    have hf : c h = false := by simp [c,resetStream]
    refine ⟨c,⟨legal_resetStream ha hb h,(hasPrefix_initialBits_reset_iff ..).mpr ⟨hc,hf⟩⟩,?_⟩
    rw [address_split hn c (h+1),sum_before_reset hc hf]
    congr 2
    apply congrArg (address n)
    funext j
    have h₁ : ¬ h+1+j < h := by omega
    have h₂ : h+1+j ≠ h := by omega
    simp [c,resetStream,h₁,h₂]

def returnWord (j : ℕ) : List Bool := List.replicate j true ++ [false]

theorem reset_cylinder_subset {n : ℕ} {w : List Bool} {a : ℕ → Bool} (ha : HasPrefix w a)
    (h : ℕ) (hw : w.length ≤ h) : cylinder n (initialBits a h ++ [false]) ⊆ cylinder n w := by
  rintro _ ⟨c,⟨hc,hp⟩,rfl⟩
  refine ⟨c,⟨hc,fun i => ?_⟩,rfl⟩
  exact ((hasPrefix_initialBits_reset_iff a c h).mp hp).1 i.val (lt_of_lt_of_le i.isLt hw) |>.trans (ha i)

theorem returnCylinder_eq_affine (n : ℕ) (j : Fin n) :
    cylinder n (returnWord j.val) =
      (fun x => (∑ k ∈ range j.val, (H n ^ k) (digitPoint n)) + (H n ^ (j.val+1)) x) ''
        fullTile n := by
  let a : ℕ → Bool := fun k => decide (k < j.val)
  have ha : Legal n a := fun k => ⟨j,by simp [a]⟩
  have he : initialBits a j.val = List.replicate j.val true := by
    apply List.ext_getElem
    · simp [initialBits]
    · intro i _ _
      simp [initialBits,a]
  rw [returnWord, ← he, cylinder_reset_affine (Nat.zero_lt_of_lt j.isLt) ha]
  have hv : (∑ k ∈ range j.val, digitTerm n a k) = ∑ k ∈ range j.val, (H n ^ k) (digitPoint n) :=
    sum_congr rfl fun k hk => by simp [digitTerm,a,mem_range.mp hk]
  rw [hv]

theorem fullTile_eq_iUnion_returnCylinders (n : ℕ) :
    fullTile n = ⋃ j : Fin n, cylinder n (returnWord j.val) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a,ha,rfl⟩
    have ex : ∃ k : ℕ, a k = false := by
      obtain ⟨i,hi⟩ := ha 0; exact ⟨i,by simpa using hi⟩
    let j := Nat.find ex
    have hj : j < n := by
      obtain ⟨i,hi⟩ := ha 0
      exact lt_of_le_of_lt (Nat.find_min' ex (by simpa using hi : a i.val = false)) i.isLt
    have hbits : initialBits a j = List.replicate j true := by
      apply List.ext_getElem
      · simp [initialBits]
      · intro k hk _
        have hkj : k<j := by simpa [initialBits] using hk
        have hn := Nat.find_min ex hkj
        cases he : a k <;> simp_all [initialBits]
    apply Set.mem_iUnion.mpr
    refine ⟨⟨j,hj⟩,a,⟨ha,?_⟩,rfl⟩
    rw [returnWord, ← hbits]
    exact (hasPrefix_initialBits_reset_iff a a j).mpr ⟨fun _ _ => rfl,Nat.find_spec ex⟩
  · exact Set.iUnion_subset fun _ => cylinder_subset_fullTile _ _

#print axioms legal_resetStream
#print axioms cylinder_reset_affine
#print axioms returnCylinder_eq_affine
#print axioms fullTile_eq_iUnion_returnCylinders
end RauzyNonball
