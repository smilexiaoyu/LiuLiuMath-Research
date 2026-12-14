import LiuLiuMath.CRC.ReturnSplit

/-! # A cut inside a high image of one letter with room on both sides -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open List Filter
variable {A : Type} {S : RealSubstitution A} {a : A}

lemma three_marks {u v w : List A} (hu : a ∈ u) (hv : a ∈ v) (hw : a ∈ w) :
    ∃ p l r t, a ∉ l ∧ a ∉ r ∧
      u ++ v ++ w = p ++ a :: (l ++ a :: (r ++ a :: t)) := by
  obtain ⟨p,s,e,_⟩ := first_letter hu
  obtain ⟨l,y,h,hl⟩ := first_letter (show a ∈ s ++ v by simp [hv])
  obtain ⟨r,t,k,hr⟩ := first_letter (show a ∈ y ++ w by simp [hw])
  refine ⟨p,l,r,t,hl,hr,?_⟩
  rw [e,append_assoc p,cons_append,h,append_assoc p,cons_append,append_assoc l,cons_append,k]

theorem internal_mark [Finite A] (hρ : 1 < S.ρ) (prim : Primitive S.σ) (a : A) :
    ∃ (n : ℕ) (P l r Q : List A), 0 < n ∧ a ∉ l ∧ a ∉ r ∧
      blockWord S.σ n a = P ++ a :: (l ++ a :: (r ++ a :: Q)) ∧
      ∀ i : S.Returns a, decode i ++ [a] <:+: P := by
  have := returns_finite prim a
  have h : ∀ᶠ n : ℕ in atTop, ∀ i : S.Returns a, ∀ b,
      decode i ++ [a] <:+: blockWord S.σ n b :=
    eventually_all.mpr (fun i => all_long prim i.property.2)
  have ha : Legal S.σ [a] := ⟨0,a,[],[],rfl⟩
  obtain ⟨n,hn,hn',hn''⟩ := ((eventually_gt_atTop 0).and (h.and (all_long prim ha))).exists
  let f := blockWord S.σ n
  have mem (i) : a ∈ f i := (hn'' i).subset (by simp)
  have grow : Growing S.σ := (S.lengthAction a).growing hρ
  obtain ⟨m,hm⟩ := (grow a 4).exists
  obtain ⟨i,j,k,b,s,he⟩ : ∃ i j k b s, blockWord S.σ m a = i::j::k::b::s := by
    generalize blockWord S.σ m a = w at *
    match w with
    | i::j::k::b::s => exact ⟨i,j,k,b,s,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] => simp at hm
  obtain ⟨p,l,r,t,hl,hr,hp⟩ := three_marks (mem j) (mem k)
    (show a ∈ f b ++ s.flatMap f by simp [mem b])
  refine ⟨m+n,f i ++ p,l,r,t,by omega,hl,hr,?_,fun x =>
    infix_append_of_infix_left (hn' x i)⟩
  rw [block_add,he,append_assoc (f i),← hp]
  simp only [flatMap_cons,f,append_assoc]

end LiuLiuMath.CRC.RealSubstitution
