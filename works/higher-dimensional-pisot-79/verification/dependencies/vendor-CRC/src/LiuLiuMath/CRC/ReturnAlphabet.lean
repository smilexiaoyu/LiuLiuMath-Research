import LiuLiuMath.CRC.TwoTiles
import Mathlib.Data.Set.Finite.List

/-! # Return words at a single marked letter -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC
open Set Filter List

variable {A : Type} {S : RealSubstitution A}

lemma Legal.subword {σ : A → List A} {u w : List A} (hw : Legal σ w) (h : u <:+: w) :
    Legal σ u := by
  obtain ⟨l,r,rfl⟩ := h
  exact hw.inside

namespace RealSubstitution
def Returns (S : RealSubstitution A) (a : A) :=
  {r : List A // a ∉ r ∧ Legal S.σ (a :: (r ++ [a]))}

def decode {a : A} (r : S.Returns a) := a :: r.val

lemma nonblank (S : RealSubstitution A) (n : ℕ) (a : A) : blockWord S.σ n a ≠ [] := by
  intro e
  have h := S.physical_block a n
  rw [e,total] at h
  exact (mul_pos (pow_pos S.positive n) (S.pos a)).ne h

lemma all_long (prim : Primitive S.σ) {w : List A} (hw : Legal S.σ w) :
    ∀ᶠ n : ℕ in atTop, ∀ i, w <:+: blockWord S.σ n i := by
  obtain ⟨k,hk⟩ := prim
  obtain ⟨m,j,l,r,e⟩ := hw
  filter_upwards [eventually_ge_atTop (k+m)] with n hn i
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm (k+m),← add_assoc,block_add,block_add]
  obtain ⟨b,v,hv⟩ := List.exists_cons_of_ne_nil (S.nonblank p i)
  obtain ⟨u,t,he⟩ := List.append_of_mem (hk b j)
  rw [hv,List.flatMap_cons,he,List.flatMap_append,List.flatMap_append,List.flatMap_cons,e]
  apply List.infix_append_of_infix_left
  apply List.infix_append_of_infix_right
  exact List.infix_append_of_infix_left (List.infix_append _ _ _)

lemma short_avoid {w₀ : List A} {f : A → List A} {M : ℕ}
    (hf : ∀ i, w₀ <:+: f i) (hm : ∀ i, (f i).length ≤ M)
    (u r : List A) (hr : ¬ w₀ <:+: r) (h : r <:+: u.flatMap f) : r.length ≤ M+M := by
  induction u with
  | nil =>
    simp at h
    simp [h]
  | cons i u ih =>
    rw [List.flatMap_cons] at h
    rcases infix_append_iff.mp h with e|e|⟨l,w,rfl,hl,hw⟩
    · exact (e.length_le.trans (hm i)).trans (by omega)
    · exact ih e
    rw [List.length_append]
    apply Nat.add_le_add (hl.length_le.trans (hm i))
    cases u with
    | nil => simpa using hw.length_le.trans (show (List.flatMap f []).length ≤ M by simp)
    | cons j v =>
      rw [List.flatMap_cons] at hw
      obtain ⟨p,hp⟩ := hw
      rcases List.append_eq_append_iff.mp hp with ⟨b,hb,_⟩|⟨b,hb,_⟩
      · exact (show w <+: f j from ⟨b,hb.symm⟩).length_le.trans (hm j)
      · apply False.elim
        apply hr
        rw [hb]
        exact infix_append_of_infix_right (infix_append_of_infix_left (hf j))

theorem returns_finite [Finite A] (prim : Primitive S.σ) (a : A) : Finite (S.Returns a) := by
  obtain ⟨k,hk⟩ := prim
  obtain ⟨M,hM⟩ := Finite.bddAbove_range (fun i => (blockWord S.σ k i).length)
  have hf : {r : List A | a ∉ r ∧ Legal S.σ (a :: (r ++ [a]))}.Finite := by
    apply (List.finite_length_le A (M+M)).subset
    intro r hr
    obtain ⟨n,hn,hw⟩ := ((eventually_ge_atTop k).and (all_long
      (S := S) ⟨k,hk⟩ hr.2)).exists
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hn
    have e := hw a
    rw [add_comm,block_add] at e
    exact short_avoid (f := blockWord S.σ k) (w₀ := [a]) (fun i => by
      obtain ⟨l,r,e⟩ := List.append_of_mem (hk i a)
      exact ⟨l,r,by simp [e]⟩)
      (fun i => hM (mem_range_self i)) _ r (fun h => hr.1 (h.subset (by simp)))
      ((infix_cons (infix_append_left (l₂ := [a]))).trans e)
  exact hf.to_subtype

end RealSubstitution
end LiuLiuMath.CRC
