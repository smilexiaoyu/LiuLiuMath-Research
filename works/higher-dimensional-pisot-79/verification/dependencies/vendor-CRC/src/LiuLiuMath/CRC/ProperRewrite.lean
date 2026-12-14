import LiuLiuMath.CRC.InternalMark
import LiuLiuMath.CRC.ReturnLanguage

/-! # A positive proper substitution from one internal marker
A common prefix P moves through each decoded image by conjugacy. -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open List Filter
variable {A : Type} {S : RealSubstitution A} {a : A}

theorem rewrite_rule [Finite A] (hρ : 1 < S.ρ) (prim : Primitive S.σ) (a : A) :
    ∃ (n : ℕ) (P : List A) (τ : S.Returns a → List (S.Returns a)),
      0 < n ∧ (∃ Q, blockWord S.σ n a = P ++ a :: Q) ∧ ProperEnds τ ∧ (∀ i j, j ∈ τ i) ∧
      (∀ i, P ++ (τ i).flatMap decode = (decode i).flatMap (blockWord S.σ n) ++ P) := by
  obtain ⟨n,P,l,r,Q,hn,hl,hr,e,hp⟩ := internal_mark hρ prim a
  let f := blockWord S.σ n
  have leg : Legal S.σ (f a) := ⟨n,a,[],[],by simp [f]⟩
  change f a = _ at e
  have ll : Legal S.σ (a :: (l ++ [a])) := leg.subword
    ⟨P,r ++ a :: Q,by simp [e]⟩
  have rr : Legal S.σ (a :: (r ++ [a])) := leg.subword
    ⟨P ++ a :: l,Q,by simp [e]⟩
  let L : S.Returns a := ⟨l,hl,ll⟩
  let R : S.Returns a := ⟨r,hr,rr⟩
  let mid (i : S.Returns a) := Q ++ i.val.flatMap f ++ P
  have hleg (i : S.Returns a) : Legal S.σ (a :: (mid i ++ [a])) := by
    have h : Legal S.σ ((a :: (i.val ++ [a])).flatMap f) := i.property.2.expand n
    apply h.subword
    exact ⟨P ++ a :: (l ++ a :: r),l ++ a :: (r ++ a :: Q),by
      simp [flatMap_cons,e,mid]⟩
  choose m hm using fun i => parse (mid i) (hleg i)
  let τ (i : S.Returns a) := R :: (m i ++ [L])
  refine ⟨n,P ++ a :: l,τ,hn,⟨r ++ a :: Q,by rw [show blockWord S.σ n a = _ from e];simp⟩,⟨R,L,fun i => ⟨⟨_,rfl⟩,⟨R :: m i,rfl⟩⟩⟩,?_,?_⟩
  · intro i j
    have hj : [j] <:+: m i := parse_infix [j] (m i) (by
      rw [flatMap_singleton]
      rw [hm]
      exact infix_append_of_infix_left (infix_cons (infix_append_of_infix_right (hp j))))
    have h : j ∈ m i := hj.subset (by simp)
    simp [τ,h]
  · intro i
    change _ = (decode i).flatMap f ++ _
    simp only [τ,flatMap_cons,flatMap_append,hm]
    simp [decode,L,R,mid,e]

end LiuLiuMath.CRC.RealSubstitution
