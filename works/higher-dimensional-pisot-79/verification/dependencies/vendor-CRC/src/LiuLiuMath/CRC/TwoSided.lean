import LiuLiuMath.CRC.Coinvariants
import LiuLiuMath.CRC.Growth

/-!
# The two-sided substitution shift

A word is legal when it is a factor of an iterated substituted letter.
The shift consists of all bi-infinite sequences whose finite words
are legal. A nested extension constructs a point for every legal word.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
variable {A : Type*} {σ : A → List A}

lemma Legal.inside {l w r : List A} (h : Legal σ (l ++ w ++ r)) : Legal σ w := by
  obtain ⟨n,i,u,v,he⟩ := h
  exact ⟨n,i,u ++ l,r ++ v,by rw [he]; simp only [List.append_assoc]⟩

lemma extend_word (inside : InteriorLetters σ) (hne : ∀ n i, blockWord σ n i ≠ [])
    (w : List A) (hw : Legal σ w) : ∃ a b, Legal σ (a :: (w ++ [b])) := by
  obtain ⟨n,i,l,r,he⟩ := hw
  obtain ⟨a,b,h⟩ := inside i
  have h' := h.expand n
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,he] at h'
  let p := blockWord σ n a ++ l
  let q := r ++ blockWord σ n b
  have hp : p ≠ [] := by simp [p,hne]
  have hq : q ≠ [] := by simp [q,hne]
  obtain ⟨y,v,hv⟩ := List.exists_cons_of_ne_nil hq
  refine ⟨p.getLast hp,y,Legal.inside (l := p.dropLast) (r := v) ?_⟩
  have hh : Legal σ (p ++ w ++ q) := by
    simpa only [p,q,List.append_assoc] using h'
  have hu := List.dropLast_append_getLast hp
  rw [← hu,hv] at hh
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh

def Spells (x : ℤ → A) (k : ℤ) (w : List A) : Prop :=
  ∀ (i : ℕ) (hi : i < w.length), x (k + i) = w[i]

def Subshift (σ : A → List A) :=
  {x : ℤ → A // ∀ k w, Spells x k w → Legal σ w}

def symbolic (σ : A → List A) : Coding A (Subshift σ) where
  shift x := ⟨fun j => x.val (j+1),by
    intro k w h
    apply x.property (k+1) w
    intro i hi
    have h' := h i hi
    change x.val (k + i + 1) = w[i] at h'
    rw [show k+1+i = k+i+1 by omega]
    exact h'⟩
  symbol x := x.val 0

lemma reads_of_spells (x : Subshift σ) (w : List A) (h : Spells x.val 0 w) :
    (symbolic σ).Reads x w := by
  induction w generalizing x with
  | nil => trivial
  | cons a w ih =>
    refine ⟨?_,ih _ ?_⟩
    · change x.val 0 = a
      have h₀ := h 0 (by simp)
      rw [Nat.cast_zero, add_zero] at h₀
      exact h₀
    · intro i hi
      have hs := h (i+1) (by simpa)
      change x.val (0 + i + 1) = w[i]
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,List.getElem_cons_succ] using hs

lemma extend_point {w : List A}
    (s : ℕ → List A) (h₀ : s 0 = w)
    (hs : ∀ n, ∃ a b, s (n+1) = a :: (s n ++ [b]))
    (hl : ∀ n, Legal σ (s n)) : ∃ x : Subshift σ, Spells x.val 0 w := by
  have len (n : ℕ) : (s n).length = w.length + 2*n := by
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      obtain ⟨a,b,h⟩ := hs n
      rw [h,List.length_cons,List.length_append,ih,List.length_singleton]
      omega
  have compat (n m i : ℕ) (hm : n ≤ m) (hi : i < (s n).length) :
      (s m)[i + (m-n)]'(by rw [len] at hi ⊢; omega) = (s n)[i] := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      obtain ⟨a,b,h⟩ := hs m
      have lt : i + (m-n) < (s m).length := by rw [len] at hi ⊢; omega
      have he : i + (m+1-n) = i + (m-n) + 1 := by omega
      simp only [h,he,List.getElem_cons_succ,List.getElem_append_left lt]
      exact ih
  let x (j : ℤ) : A :=
    (s (j.natAbs+1))[(j + (j.natAbs:ℤ) + 1).toNat]'(by rw [len]; omega)
  have hx (n i : ℕ) (hi : i < (s n).length) : x (-(n:ℤ) + i) = (s n)[i] := by
    let j : ℤ := -(n:ℤ) + i
    have h : j = -(n:ℤ) + i := rfl
    let m := j.natAbs + 1
    let k := (j + (j.natAbs:ℤ) + 1).toNat
    have hk : k < (s m).length := by unfold k m; rw [len]; omega
    change (s m)[k] = _
    have h₁ := compat m (m+n) k (by omega) hk
    have h₂ := compat n (m+n) i (by omega) hi
    have he : k + (m+n-m) = i + (m+n-n) := by unfold k m; omega
    simp only [he] at h₁
    exact h₁.symm.trans h₂
  have legal (j : ℤ) (v : List A) (h : Spells x j v) : Legal σ v := by
    let n := j.natAbs + v.length + 1
    let k := (j + n).toNat
    have hk : k + v.length ≤ (s n).length := by rw [len]; unfold k n; omega
    have he : ((s n).drop k).take v.length = v := by
      apply List.ext_getElem
      · exact List.length_take_of_le (by rw [List.length_drop]; omega)
      intro i _ hi
      rw [List.getElem_take,List.getElem_drop,← hx]
      have hj : -(n:ℤ) + ((k+i : ℕ) : ℤ) = j + i := by unfold k n; omega
      rw [hj,h i hi]
    apply Legal.inside (l := (s n).take k) (r := ((s n).drop k).drop v.length)
    have hcat := List.take_append_drop v.length ((s n).drop k)
    rw [he] at hcat
    rw [List.append_assoc,hcat,List.take_append_drop]
    exact hl n
  refine ⟨⟨x,legal⟩,?_⟩
  rw [← h₀]
  intro i hi
  simpa using hx 0 i hi

theorem symbolic_realizes (inside : InteriorLetters σ) (hne : ∀ n i, blockWord σ n i ≠ []) :
    (symbolic σ).Realizes σ := by
  intro w hw
  let step (x : {v // Legal σ v}) : {v // Legal σ v} :=
    let h := extend_word inside hne x.val x.property
    ⟨h.choose :: (x.val ++ [h.choose_spec.choose]),h.choose_spec.choose_spec⟩
  let s (n : ℕ) := step^[n] ⟨w,hw⟩
  have hs (n : ℕ) : ∃ a b, (s (n+1)).val = a :: ((s n).val ++ [b]) := by
    unfold s
    rw [Function.iterate_succ_apply']
    exact ⟨_,_,rfl⟩
  obtain ⟨x,hx⟩ := extend_point (fun n => (s n).val) (w := w) rfl hs (fun n => (s n).property)
  exact ⟨x,reads_of_spells x w hx⟩

end LiuLiuMath.CRC
