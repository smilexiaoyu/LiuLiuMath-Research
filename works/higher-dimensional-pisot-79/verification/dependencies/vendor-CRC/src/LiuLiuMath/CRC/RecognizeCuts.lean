import LiuLiuMath.CRC.RecognizeWords

/-! # Recognition by three consecutive marked letters -/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine

open Recognize

variable {A : Type*} {σ : A → List A} {q : ℕ}
  {x y z : ℤ → A} {d e : ℤ}

/-- At a cut `k`, the last letter on the left and first two on the right are marked. -/
def Triple (mark : A → Bool) (x : ℤ → A) (k : ℤ) : Prop :=
  mark (x (k-1)) = true ∧ mark (x k) = true ∧ mark (x (k+1)) = true

namespace Marker

variable (M : Marker σ q)

include M in
lemma positive_length : 0 < q := by have := M.big; omega

/-- Indexed form of the prohibition in `Marker.only`. -/
lemma no_pair (a : A) {i : ℕ} (hi : 0 < i) (hi' : i+1 < q)
    (h : M.mark ((σ a)[i]'(by rw [M.len]; omega)) = true)
    (h' : M.mark ((σ a)[i+1]'(by rw [M.len]; omega)) = true) : False := by
  let w := (σ a).map M.mark
  have hw : w.length = q := by unfold w; rw [List.length_map, M.len]
  have h₀ : i < w.length := by omega
  have h₁ : i+1 < w.length := by omega
  have e₀ : w[i] = true := by unfold w; rw [List.getElem_map]; exact h
  have e₁ : w[i+1] = true := by unfold w; rw [List.getElem_map]; exact h'
  apply M.only a ((w.drop 1).take (i-1)) (w.drop (i+2))
  calc
    w.drop 1 = (w.drop 1).take (i-1) ++ (w.drop 1).drop (i-1) :=
      (List.take_append_drop _ _).symm
    _ = _ := by
      rw [List.drop_drop, show 1 + (i-1) = i by omega,
        List.drop_eq_getElem_cons h₀, List.drop_eq_getElem_cons h₁, e₀, e₁]

lemma head_marked (a : A) (i : ℕ) (hi : i < 2) :
    M.mark ((σ a)[i]'(by rw [M.len]; have := M.big; omega)) = true := by
  have he := M.first a
  have hl : i < (((σ a).map M.mark).take 2).length := by simpa [he] using hi
  have h : (((σ a).map M.mark).take 2)[i] = true := by
    simp only [he]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  rw [List.getElem_take, List.getElem_map] at h
  exact h

lemma last_marked (a : A) :
    M.mark ((σ a)[q-1]'(by rw [M.len]; have := M.big; omega)) = true := by
  have h := M.last a
  rw [List.getLast?_eq_getElem?, List.length_map, M.len,
    List.getElem?_eq_getElem (by rw [List.length_map, M.len]; have := M.big; omega),
    List.getElem_map, Option.some.injEq] at h
  exact h

lemma triple_at_cut (h : Tiled σ q x y d) (j : ℤ) :
    Triple M.mark x (j*q-d) := by
  have hq := M.big
  have hlast := h (j-1) (q-1) (by rw [M.len]; omega)
  rw [show (j-1) * (q : ℤ) - d + ↑(q-1) = j*q-d-1 by
    rw [sub_mul, one_mul]; omega] at hlast
  have h₀ := h j 0 (by rw [M.len]; omega)
  have h₁ := h j 1 (by rw [M.len]; omega)
  rw [Nat.cast_zero, add_zero] at h₀
  rw [Nat.cast_one] at h₁
  unfold Triple
  rw [hlast, h₀, h₁]
  exact ⟨M.last_marked _, M.head_marked _ 0 (by decide), M.head_marked _ 1 (by decide)⟩

/-- A triple in a concatenation is centered exactly at a block start.
Inside a block its first or second adjacent pair would lie in the tail. -/
theorem cut_iff (h : Tiled σ q x y d) (k : ℤ) :
    Triple M.mark x k ↔ ∃ j : ℤ, k = j*q-d := by
  refine ⟨fun ht => ?_, ?_⟩
  · let j := (k+d) / q
    let i := (offset M.positive_length (k+d)).val
    have hi : i < q := (offset M.positive_length (k+d)).isLt
    have he : k = j * q - d + i := by
      have hl := locate M.positive_length (k+d)
      unfold j i
      omega
    have hq := M.big
    have hmark (l : ℕ) (hl : l < q) (hk : k-1 ≤ j*q-d+l) (hk' : j*q-d+l ≤ k+1) :
        M.mark ((σ (y j))[l]'(by rw [M.len]; exact hl)) = true := by
      rw [← h j l (by rw [M.len]; exact hl)]
      have hcases : j*q-d+l = k-1 ∨ j*q-d+l = k ∨ j*q-d+l = k+1 := by omega
      rcases hcases with h₁ | h₂ | h₃
      · rw [h₁]; exact ht.1
      · rw [h₂]; exact ht.2.1
      · rw [h₃]; exact ht.2.2
    by_cases hz : i = 0
    · exact ⟨j, by omega⟩
    by_cases hi₁ : i = 1
    · exact (M.no_pair (y j) (i := i) (by omega) (by omega)
        (hmark i hi (by omega) (by omega))
        (hmark (i+1) (by omega) (by omega) (by omega))).elim
    · exact (M.no_pair (y j) (i := i-1) (by omega) (by omega)
        (hmark (i-1) (by omega) (by omega) (by omega))
        (hmark (i-1+1) (by omega) (by omega) (by omega))).elim
  · rintro ⟨j, rfl⟩
    exact M.triple_at_cut h j

include M in
theorem unique_parent (h : Tiled σ q x y d) (g : Tiled σ q x z e)
    (hd : 0 ≤ d) (hd' : d < q) (he : 0 ≤ e) (he' : e < q) :
    d = e ∧ y = z := by
  obtain ⟨j,hj⟩ := (M.cut_iff g _).mp (M.triple_at_cut h 0)
  have ht : e = j * q + d := by rw [zero_mul] at hj; omega
  have heq : d = e := by
    have hh := congrArg (fun a : ℤ => a % q) ht
    rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hd hd',
      Int.emod_eq_of_lt he he'] at hh
    exact hh.symm
  rw [← heq] at g
  exact ⟨heq, h.same_parent g M.len M.inj⟩

end Marker
end LiuLiuMath.CRC.Nine

