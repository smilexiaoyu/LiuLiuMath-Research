/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Common initial and final supertile words give arbitrarily long actual
boundary collars.  This completes the geometric tower input; no rank
bound or Čech identification is assumed.
-/
import TowerCoordinates
import ProperTowerCech

noncomputable section
set_option autoImplicit false

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open LiuLiuMath.CRC.RealSubstitution.VFlow
open Set Function Topology

namespace Pisot79.CechBridge.PhysicalTower

section WordLengths

variable {A : Type} {σ : A → List A}

theorem flatMap_length_lower (f : A → List A) (N : ℕ)
    (hf : ∀ a, N ≤ (f a).length) (w : List A) :
    N * w.length ≤ (w.flatMap f).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        Nat.mul_add, Nat.mul_one]
      have ha := hf a
      omega

theorem block_length_lower (hl : ∀ a, 2 ≤ (σ a).length) (n : ℕ) (a : A) :
    n + 1 ≤ (blockWord σ n a).length := by
  induction n generalizing a with
  | zero => simp [blockWord]
  | succ n ih =>
      have h := flatMap_length_lower (blockWord σ n) (n + 1) ih (σ a)
      have hm := Nat.mul_le_mul_left (n + 1) (hl a)
      change n + 1 + 1 ≤ ((σ a).flatMap (blockWord σ n)).length
      omega

theorem block_common_prefix {L : A} (hp : ∀ a, ∃ w, σ a = L :: w)
    (n : ℕ) (a : A) :
    ∃ w, blockWord σ (n + 1) a = blockWord σ n L ++ w := by
  obtain ⟨w, hw⟩ := hp a
  refine ⟨w.flatMap (blockWord σ n), ?_⟩
  simp [blockWord, hw]

theorem block_common_suffix {R : A} (hp : ∀ a, ∃ w, σ a = w ++ [R])
    (n : ℕ) (a : A) :
    ∃ w, blockWord σ (n + 1) a = w ++ blockWord σ n R := by
  obtain ⟨w, hw⟩ := hp a
  refine ⟨w.flatMap (blockWord σ n), ?_⟩
  simp [blockWord, hw]

end WordLengths

section Reading

variable {A : Type} {σ : A → List A}

theorem spells_coordinate_eq {x y : Subshift σ} {w : List A}
    (hx : Spells x.val 0 w) (hy : Spells y.val 0 w)
    {j : ℤ} (hj : 0 ≤ j) (hj' : j < w.length) : x.val j = y.val j := by
  have hi : j.toNat < w.length := by omega
  have he : (j.toNat : ℤ) = j := by omega
  have h := (hx j.toNat hi).trans (hy j.toNat hi).symm
  simpa only [zero_add, he] using h

theorem reads_coordinate_eq {x y : Subshift σ} {w : List A}
    (hx : (symbolic σ).Reads x w) (hy : (symbolic σ).Reads y w)
    {j : ℤ} (hj : 0 ≤ j) (hj' : j < w.length) : x.val j = y.val j :=
  spells_coordinate_eq (spells_of_reads _ _ hx) (spells_of_reads _ _ hy) hj hj'

theorem predecessor_shift (x : Subshift σ) :
    (symbolic σ).shift (translate x (-1)) = x := by
  change translate (translate x (-1)) 1 = x
  rw [← translate_add]
  exact translate_zero x

end Reading

section Physical

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}
  (hv : S.Physical v) (P : S.Dilation v) (hP : Function.Bijective P.f)

theorem inflation_common_prefix {L : A} (hp : ∀ a, ∃ w, S.σ a = L :: w)
    (n : ℕ) (x : Subshift S.σ) :
    (symbolic S.σ).Reads (symbolicInflation hv P (n + 1) x) (blockWord S.σ n L) := by
  obtain ⟨w, hw⟩ := block_common_prefix hp n (x.val 0)
  have hr := symbolicInflation_reads hv P (n + 1) x
  rw [hw] at hr
  exact (((symbolic S.σ).reads_append _ _ _).mp hr).1

theorem inflation_common_suffix {R : A} (hp : ∀ a, ∃ w, S.σ a = w ++ [R])
    (n : ℕ) (x : Subshift S.σ) :
    ∃ y : Subshift S.σ, (symbolic S.σ).Reads y (blockWord S.σ n R) ∧
      symbolicInflation hv P (n + 1) x =
        (symbolic S.σ).shift^[(blockWord S.σ n R).length] y := by
  let z := translate x (-1)
  obtain ⟨w, hw⟩ := block_common_suffix hp n (z.val 0)
  have hr := symbolicInflation_reads hv P (n + 1) z
  rw [hw] at hr
  refine ⟨(symbolic S.σ).shift^[w.length] (symbolicInflation hv P (n + 1) z),
    (((symbolic S.σ).reads_append _ _ _).mp hr).2, ?_⟩
  have hs := symbolicInflation_shift hv P (n + 1) z
  rw [show (symbolic S.σ).shift z = x from predecessor_shift x, hw,
    List.length_append, Nat.add_comm w.length (blockWord S.σ n R).length,
    Function.iterate_add_apply] at hs
  exact hs

theorem inflation_boundary_collars (proper : ProperEnds S.σ)
    (hl : ∀ a, 2 ≤ (S.σ a).length) (k : ℕ) (x y : Subshift S.σ)
    (j : ℤ) (hj : -(k : ℤ) ≤ j) (hj' : j < k) :
    (symbolicInflation hv P (k + 1) x).val j =
      (symbolicInflation hv P (k + 1) y).val j := by
  obtain ⟨L, R, hp⟩ := proper
  have hL : k ≤ (blockWord S.σ k L).length := (Nat.le_succ k).trans (block_length_lower hl k L)
  have hR : k ≤ (blockWord S.σ k R).length := (Nat.le_succ k).trans (block_length_lower hl k R)
  by_cases hj0 : 0 ≤ j
  · exact reads_coordinate_eq
      (inflation_common_prefix hv P (fun a => (hp a).1) k x)
      (inflation_common_prefix hv P (fun a => (hp a).1) k y) hj0 (by omega)
  · obtain ⟨u, hu, hux⟩ := inflation_common_suffix hv P (fun a => (hp a).2) k x
    obtain ⟨w, hw, hwy⟩ := inflation_common_suffix hv P (fun a => (hp a).2) k y
    rw [hux, hwy, iterate_val, iterate_val]
    exact reads_coordinate_eq hu hw (by omega) (by omega)

theorem boundary_collars (proper : ProperEnds S.σ)
    (hl : ∀ a, 2 ≤ (S.σ a).length) :
    ∀ k : ℕ, ∃ n : ℕ, ∀ x y : Subshift S.σ,
      phase hv P hP n x = 0 → phase hv P hP n y = 0 →
      ∀ j : ℤ, -(k : ℤ) ≤ j → j < k → x.val j = y.val j := by
  intro k
  refine ⟨k + 1, ?_⟩
  intro x y hx hy j hj hj'
  obtain ⟨u, rfl, _⟩ := aligned_representation hv P hP (k + 1) x hx
  obtain ⟨w, rfl, _⟩ := aligned_representation hv P hP (k + 1) y hy
  exact inflation_boundary_collars hv P proper hl k u w j hj hj'

theorem whole_supertile_collars (proper : ProperEnds S.σ)
    (hl : ∀ a, 2 ≤ (S.σ a).length) :
    ∀ k : ℕ, ∃ n : ℕ, ∀ x y : Subshift S.σ,
      phase hv P hP n x = 0 → phase hv P hP n y = 0 →
      parent hv P hP n x = parent hv P hP n y →
      ∀ j : ℤ, -(k : ℤ) ≤ j →
        j < (blockWord S.σ n (parent hv P hP n x)).length + k → x.val j = y.val j := by
  intro k
  obtain ⟨n, hn⟩ := boundary_collars hv P hP proper hl k
  refine ⟨n, ?_⟩
  intro x y hx hy hp j hj hj'
  by_cases hj0 : j < 0
  · exact hn x y hx hy j hj (by omega)
  by_cases hj1 : j < (blockWord S.σ n (parent hv P hP n x)).length
  · exact spells_coordinate_eq (aligned_spells hv P hP n x hx)
      (by simpa only [hp] using aligned_spells hv P hP n y hy) (by omega) hj1
  let m := (blockWord S.σ n (parent hv P hP n x)).length
  have hx' := end_aligned hv P hP n x hx
  have hy' := end_aligned hv P hP n y hy
  rw [← hp] at hy'
  have he := hn (translate x (m : ℤ)) (translate y (m : ℤ)) hx' hy'
    (j - (m : ℤ)) (by dsimp only [m]; omega) (by dsimp only [m]; omega)
  change x.val (j - (m : ℤ) + m) = y.val (j - (m : ℤ) + m) at he
  simpa only [sub_add_cancel] using he

/-- All tower fields are now theorems about the original physical dilation. -/
def properWordTower (H : S.Atlas v) (proper : ProperEnds S.σ)
    (hl : ∀ a, 2 ≤ (S.σ a).length) : ProperWordTower S.σ where
  block := blockWord S.σ
  phase := phase hv P hP
  parent := parent hv P hP
  phase_local := phase_local hv P hP
  phase_lt := phase_lt hv P hP
  step_inside := step_inside hv P hP
  step_end := step_end hv P hP
  rewind_phase := rewind_phase hv P hP
  rewind_parent := rewind_parent hv P hP
  aligned_spells := aligned_spells hv P hP
  collars := whole_supertile_collars hv P hP proper hl
  end_aligned := end_aligned hv P hP
  occurs_parent := occurs_parent hv P hP H
  boundary_collars := boundary_collars hv P hP proper hl

#print axioms properWordTower

end Physical
end Pisot79.CechBridge.PhysicalTower
