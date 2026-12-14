import LiuLiuMath.CRC.ReturnAlphabet

/-! # Parsing at the successive occurrences of a marker -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open List
variable {A : Type} {a : A} {S : RealSubstitution A}

lemma first_letter {w : List A} (h : a ∈ w) :
    ∃ l r, w = l ++ a :: r ∧ a ∉ l := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    by_cases he : a = b
    · exact ⟨[],w,by simp [he]⟩
    obtain ⟨l,r,e,hl⟩ := ih (by simpa [he] using h)
    exact ⟨b::l,r,by simp [e,he,hl]⟩

theorem parse (w : List A) (h : Legal S.σ (a :: (w ++ [a]))) :
    ∃ y : List (S.Returns a), y.flatMap decode = a :: w := by
  by_cases e : a ∈ w
  · obtain ⟨l,r,he,hl⟩ := first_letter e
    have hn : Legal S.σ (a :: (l ++ [a])) := h.subword
      ⟨[],r++[a],by simp [he]⟩
    have ht : Legal S.σ (a :: (r ++ [a])) := h.subword
      ⟨a::l,[],by simp [he]⟩
    obtain ⟨y,hy⟩ := parse r ht
    exact ⟨⟨l,hl,hn⟩ :: y,by change (a :: l) ++ y.flatMap decode = _;rw [hy,he];rfl⟩
  · exact ⟨[⟨w,e,h⟩],by change (a::w) ++ [] = _;simp⟩
termination_by w.length
decreasing_by simp [he];omega

lemma same_gap {l r p q : List A} (hl : a ∉ l) (hr : a ∉ r)
    (he : l ++ a::p = r ++ a::q) : l = r := by
  rcases append_eq_append_iff.mp he with ⟨b,hb,e⟩|⟨b,hb,e⟩
  · cases b with
    | nil => simp [hb]
    | cons j u =>
      have hj := (List.cons.inj e).1
      exact (hr (by rw [hb];simp [hj])).elim
  · cases b with
    | nil => simp [hb]
    | cons j u =>
      have hj := (List.cons.inj e).1
      exact (hl (by rw [hb];simp [hj])).elim

lemma skip_gap {l w r : List A} (h : a ∉ l) (e : a :: w <:+: l ++ r) :
    a :: w <:+: r := by
  induction l with
  | nil => exact e
  | cons b l ih =>
    rw [List.cons_append] at e
    rcases infix_cons_iff.mp e with ⟨s,hs⟩|hs
    · exact (h (by simp [(List.cons.inj hs).1])).elim
    · exact ih (fun ha => h (List.mem_cons_of_mem _ ha)) hs

lemma starts_mark (x : List (S.Returns a)) : ∃ w, x.flatMap decode ++ [a] = a :: w := by
  cases x with
  | nil => exact ⟨[],rfl⟩
  | cons i v => exact ⟨_,by rw [flatMap_cons,decode,cons_append,cons_append]⟩

end LiuLiuMath.CRC.RealSubstitution
