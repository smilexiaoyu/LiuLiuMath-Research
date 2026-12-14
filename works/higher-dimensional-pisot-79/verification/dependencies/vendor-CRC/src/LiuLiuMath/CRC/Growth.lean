import LiuLiuMath.CRC.Collars
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Growth and legal interior occurrences
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC
open Filter
variable {L T A : Type*} [AddCommGroup L] [AddAction L T]

def Primitive (σ : A → List A) : Prop :=
  ∃ n, ∀ i j, j ∈ blockWord σ n i

lemma interior_of_primitive {σ : A → List A} (prim : Primitive σ) (grow : Growing σ) :
    InteriorLetters σ := by
  intro i
  obtain ⟨n,hn⟩ := prim
  obtain ⟨m,hm⟩ := (grow i 3).exists
  obtain ⟨a,b,d,w,he⟩ : ∃ a b d w, blockWord σ m i = a :: b :: d :: w := by
    cases hh : blockWord σ m i with
    | nil => simp [hh] at hm
    | cons a w =>
      rw [hh] at hm
      cases w with
      | nil => simp at hm
      | cons b w =>
        cases w with
        | nil => simp at hm
        | cons d w => exact ⟨a,b,d,w,rfl⟩
  let f := blockWord σ n
  obtain ⟨p,q,hb⟩ := List.append_of_mem (hn b i)
  have ha : f a ≠ [] := by
    intro h
    have h' : i ∈ f a := hn a i
    simp [h] at h'
  have hd : f d ≠ [] := by
    intro h
    have h' : i ∈ f d := hn d i
    simp [h] at h'
  have hl : f a ++ p ≠ [] := by simp [ha]
  have hr : q ++ f d ++ w.flatMap f ≠ [] := by simp [hd]
  obtain ⟨y,v,hv⟩ := List.exists_cons_of_ne_nil hr
  let u := (f a ++ p).dropLast
  let x := (f a ++ p).getLast hl
  have hu : u ++ [x] = f a ++ p := List.dropLast_append_getLast hl
  refine ⟨x,y,m+n,i,u,v,?_⟩
  rw [block_add,he]
  change (a :: b :: d :: w).flatMap f = _
  change f b = p ++ i :: q at hb
  calc
    _ = (f a ++ p) ++ i :: (q ++ f d ++ w.flatMap f) := by
      simp only [List.flatMap_cons,hb,List.append_assoc,List.cons_append]
    _ = _ := by rw [← hu,hv]; simp

namespace Tiles
variable (S : Tiles L T A)

lemma growing [Finite A] (hρ : 1 < S.ρ) : Growing S.σ := by
  intro i k
  obtain ⟨M,hM⟩ := (Set.finite_range (fun a => S.D.len (S.ℓ a))).bddAbove
  have less (a : A) : S.D.len (S.ℓ a) ≤ M := hM (Set.mem_range_self a)
  have hpos := S.pos i
  have hM' := hpos.trans_le (less i)
  have lengthBound (w : List A) : S.D.len (total S.ℓ w) ≤ (w.length : ℝ) * M := by
    induction w with
    | nil => simp [total]
    | cons a w ih =>
      rw [total,map_add,List.length_cons,Nat.cast_succ,add_mul,one_mul]
      linarith [less a]
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hρ).eventually
    (eventually_ge_atTop (k * M / S.D.len (S.ℓ i)))] with n hn
  have hl : total S.ℓ (blockWord S.σ n i) = itHom S.B n (S.ℓ i) := (S.block n).lengths i
  have hh := lengthBound (blockWord S.σ n i)
  rw [hl,S.length_iter] at hh
  exact Nat.cast_le (α := ℝ) |>.mp ((mul_le_mul_iff_left₀ hM').mp
    (((div_le_iff₀ hpos).mp hn).trans hh))

end Tiles
end LiuLiuMath.CRC
