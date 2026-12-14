import LiuLiuMath.CRC.Rays
/-!
# Common crossing tiles give a finite boundary correction

The two lists may be permuted at the cut. No fixed pairing is assumed
at other points of the overlap.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
variable {L T A : Type*} [AddCommGroup L] [AddAction L T] {c : ℕ}

def singletonRows (K : Fin c → L × A) : Patch L A c :=
  fun i => ((K i).1, [(K i).2])

namespace Tiles
variable (S : Tiles L T A)

def Crosses (P : Patch L A c) (z : ℝ) (K : Fin c → L × A) : Prop :=
  ∀ i, ∃ u v : List A, (P i).2 = u ++ ((K i).2 :: v) ∧
    (P i).1 + total S.ℓ u = (K i).1 ∧
    S.D.len (K i).1 ≤ z ∧ z < S.D.len ((K i).1 + S.ℓ (K i).2)

def Meet (P : Patch L A c) (r : ℝ) (Q : Patch L A c) (s : ℝ) : Prop :=
  ∃ (z : ℝ) (K : Fin c → L × A) (p : Equiv.Perm (Fin c)),
    S.FullTo P r z ∧ S.FullTo Q s z ∧ S.Crosses P z K ∧ S.Crosses Q z (K ∘ p)

lemma permute (P : Patch L A c) (p : Equiv.Perm (Fin c)) (z : ℝ) :
    S.ray (P ∘ p) z = S.ray P z := by
  refine Prod.ext (Equiv.sum_comp p (fun i => X (P i).1)) ?_
  funext t
  have h : S.value (P ∘ p) t = S.value P t :=
    Equiv.sum_comp p (fun i => (S.row (P i).1 (P i).2).2 t)
  simp only [ray,h]

theorem trim {P : Patch L A c} {z : ℝ} {K : Fin c → L × A}
    (hc : S.Crosses P z K) :
    S.ray P z - S.ray (singletonRows K) z ∈ S.E := by
  choose u v hw hx hl hr using hc
  have he : S.ray P z - S.ray (singletonRows K) z =
      ∑ i, S.row (P i).1 (u i) := by
    apply Prod.ext
    · simp only [Prod.fst_sub, Prod.fst_sum, ray, singletonRows, row_boundary, hx,
        Finset.sum_sub_distrib]
    · funext t
      simp only [Prod.snd_sub,Pi.sub_apply,Prod.snd_sum,Finset.sum_apply,ray]
      by_cases ht : S.D.time t < z
      · rw [ite_eq_left ht,ite_eq_left ht,value,value,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        have hs := S.row_support ((K i).1 + S.ℓ (K i).2) (v i) t
          (Or.inl (ht.trans (hr i)))
        simp only [singletonRows,hw i,S.row_append,hx i,S.row_cons,Prod.snd_add,
          Pi.add_apply,hs]
        have hz : S.row ((K i).1 + S.ℓ (K i).2) [] = 0 := by simp [row,word]
        rw [hz, Prod.snd_zero, Pi.zero_apply, add_zero, add_sub_cancel_right]
      · rw [ite_eq_right ht,ite_eq_right ht,sub_self]
        symm
        refine Finset.sum_eq_zero ?_
        intro i _
        apply S.row_support
        right
        rw [hx]
        exact (hl i).trans (le_of_not_gt ht)
  rw [he]
  exact S.E.sum_mem fun _ _ => S.row_mem _ _

theorem meeting {P Q : Patch L A c} {r s : ℝ} (h : S.Meet P r Q s) :
    S.ray P r - S.ray Q s ∈ S.E := by
  obtain ⟨z,K,p,hP,hQ,h₁,h₂⟩ := h
  have hp : S.ray (singletonRows (K ∘ p)) z = S.ray (singletonRows K) z :=
    S.permute (singletonRows K) p z
  have he := S.E.sub_mem (S.trim h₁) (S.trim h₂)
  rw [hp,sub_sub_sub_cancel_right] at he
  rwa [S.recut P hP, S.recut Q hQ]

end Tiles
end LiuLiuMath.CRC
