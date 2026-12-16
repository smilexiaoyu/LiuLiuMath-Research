import RauzyNonball.GeometryPerron
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Defs

namespace RauzyNonball.Geometry

open Finset Function Set
open scoped BigOperators

private theorem stationary_of_finite_antitone {α : Type*} (v : ℕ → α) (f : α → ℤ)
    (hf : (range v).Finite) (hm : Antitone (fun t => f (v t))) :
    ∃ T, ∀ t ≥ T, f (v t) = f (v T) := by
  obtain ⟨_, ⟨T,rfl⟩, hT⟩ := Set.exists_min_image (range v) f hf (range_nonempty _)
  exact ⟨T, fun t ht => le_antisymm (hm ht) (hT _ (mem_range_self t))⟩

private theorem head_shift {p : ℕ} {v : ℕ → Fin (p+1) → ℤ}
    (h : ∀ t (i : Fin p), v (t+1) i.succ = v t i.castSucc)
    (i : Fin (p+1)) (k : ℕ) : v (k+i.val) i = v k 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    simpa only [Fin.val_succ, ← Nat.add_assoc, h, Fin.val_castSucc] using
      (show v (k+i.val+1) i.succ = v k 0 from (h _ i).trans ih)

private theorem zero_of_nonpositive {p : ℕ} {r : ℝ} (hr : 0 < r)
    {z : Fin (p+1) → ℤ} (hz : InStrip r z) (hle : ∀ i, z i ≤ 0) : z = 0 := by
  funext i
  change z i = 0
  by_contra hne
  have hi : z i < 0 := lt_of_le_of_ne (hle i) hne
  have ht (j : Fin (p+1)) : weight r j * (z j:ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (weight_pos hr j).le (by exact_mod_cast hle j)
  have hs : cornerHeight r z < 0 :=
    Finset.sum_neg' (fun j _ => ht j) ⟨i,mem_univ i,
      mul_neg_of_pos_of_neg (weight_pos hr i) (by exact_mod_cast hi)⟩
  exact (not_lt_of_ge hz.1) hs

private theorem zero_head_of_nonnegative {p : ℕ} {r : ℝ} (hr : 0 < r)
    (hroot : partialWeight r (p+1) = 1) {z : Fin (p+1) → ℤ} (hz : InStrip r z)
    (hle : ∀ i, 0 ≤ z i) : z 0 = 0 := by
  have h := Finset.single_le_sum (f := fun i => weight r i * (z i:ℝ))
    (fun i _ => mul_nonneg (weight_pos hr i).le (by exact_mod_cast hle i)) (mem_univ 0)
  rw [weight_zero hroot, one_mul] at h
  have ht := h.trans_lt hz.2
  have h1 : z 0 < 1 := by exact_mod_cast ht
  exact le_antisymm (by omega) (hle _)

/-- On every forward orbit the energy decreases, then the coordinate sum decreases
once the energy is flat. The strip excludes every resulting nonzero rotation. -/
theorem parent_orbit_reaches_zero {p : ℕ} {r : ℝ} (hr : 1/2 < r)
    (hroot : partialWeight r (p+1) = 1) (v : ℕ → Fin (p+1) → ℤ)
    (hstep : ∀ t, v (t+1) = parent r (v t)) (hstrip : ∀ t, InStrip r (v t))
    (hfinite : (range v).Finite) : ∃ t, v t = 0 := by
  have hr0 : 0 < r := by linarith
  let a (t : ℕ) := parentDigit r (v t)
  have digit t : 0 ≤ a t ∧ a t ≤ 1 := parentDigit_bounds hr (hstrip t)
  have inv t : carryStep (v (t+1)) (a t) = v t := by rw [hstep]; exact parent_carry _ _
  have hE : Antitone (fun t => energy (v t)) := antitone_nat_of_succ_le fun t => by
    have h := energy_le_carryStep (v (t+1)) (δ := a t) (by have := (digit t).1; omega) (digit t).2
    rwa [inv] at h
  obtain ⟨T, hT⟩ := stationary_of_finite_antitone v energy hfinite hE
  let s (t : ℕ) := ∑ i, v t i
  have marker (t : ℕ) : v (t+1) 0 + a t = s t := by
    simpa only [sum_carryStep] using congrArg (fun z => ∑ i, z i) (inv t)
  have fall (t : ℕ) (ht : T ≤ t) : s (t+1) ≤ s t := by
    have he := energy_carryStep_sub (v (t+1)) (a t)
    rw [inv, hT t ht, hT (t+1) (by omega), sub_self] at he
    have hflat : (v (t+1) 0 - s (t+1)) * (v (t+1) 0 - s (t+1) + a t) = 0 := by
      dsimp [s]; linarith only [he]
    have ha := digit t
    have hm := marker t
    rcases mul_eq_zero.mp hflat with hh | hh <;> omega
  have hf : (range (fun t => v (T+t))).Finite :=
    hfinite.subset (by rintro _ ⟨t,rfl⟩; exact mem_range_self _)
  have hM : Antitone (fun t => ∑ i, v (T+t) i) :=
    antitone_nat_of_succ_le fun t => fall (T+t) (by omega)
  obtain ⟨U, hU⟩ := stationary_of_finite_antitone (fun t => v (T+t)) (fun z => ∑ i, z i) hf hM
  let S := s (T+U)
  have sums (k : ℕ) : s (T+U+k) = S := by
    simpa only [Nat.add_assoc] using hU (U+k) (by omega)
  let start := T+U+1
  have heads (t : ℕ) (ht : start ≤ t) : S-1 ≤ v t 0 ∧ v t 0 ≤ S := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show T+U+1 ≤ t from ht)
    have hm := marker (T+U+k)
    have hd := digit (T+U+k)
    rw [sums, show T+U+k+1 = t by omega] at hm
    omega
  have shift (t : ℕ) (i : Fin p) : v (t+1) i.succ = v t i.castSucc := by simp [hstep]
  have allcoords (t : ℕ) (ht : start+p ≤ t) (i : Fin (p+1)) :
      S-1 ≤ v t i ∧ v t i ≤ S := by
    have hi := i.isLt
    have hs := head_shift shift i (t-i.val)
    rw [Nat.sub_add_cancel (by omega)] at hs
    rw [hs]
    exact heads _ (by omega)
  by_cases hS : S ≤ 0
  · exact ⟨start+p, zero_of_nonpositive hr0 (hstrip _) (fun i => (allcoords _ le_rfl i).2.trans hS)⟩
  · have zh (t : ℕ) (ht : start+p ≤ t) : v t 0 = 0 :=
      zero_head_of_nonnegative hr0 hroot (hstrip _) fun i => by have := (allcoords _ ht i).1; omega
    refine ⟨start+p+p, ?_⟩
    funext i
    let t := start+p+p
    have hi := i.isLt
    have hh := head_shift shift i (t-i.val)
    rw [Nat.sub_add_cancel (by dsimp [t]; omega), zh _ (by dsimp [t]; omega)] at hh
    exact hh

/-- Every corner of the standard integer strip has a finite path to the origin. -/
theorem parent_terminates {p : ℕ} (hp : 0 < p) {r : ℝ} (hr : 1/2 < r)
    (hroot : partialWeight r (p+1) = 1) (z : Fin (p+1) → ℤ) (hz : InStrip r z) :
    ∃ t : ℕ, (parent r)^[t] z = 0 := by
  let v (t : ℕ) := (parent r)^[t] z
  have step t : v (t+1) = parent r (v t) := Function.iterate_succ_apply' _ _ _
  have hs t : InStrip r (v t) := by
    cases t with
    | zero => exact hz
    | succ t => rw [step]; exact parent_mem_strip (by linarith : r ≠ 0) hroot _
  let B : ℤ := 1 + ∑ i, |z i|
  have hB : 0 < B := by dsimp [B]; positivity
  have hb t : ∀ i, |v t i| ≤ B := by
    induction t with
    | zero =>
      intro i
      have h := Finset.single_le_sum (f := fun j => |z j|) (fun j _ => abs_nonneg _) (mem_univ i)
      change |z i| ≤ 1 + ∑ j, |z j|
      omega
    | succ t ih => rw [step]; exact parent_preserves_box hp hr hroot (hs t) hB ih
  apply parent_orbit_reaches_zero hr hroot v step hs
  apply (Set.finite_Icc (fun _ : Fin (p+1) => -B) (fun _ => B)).subset
  rintro _ ⟨t,rfl⟩
  exact ⟨fun i => (abs_le.mp (hb t i)).1, fun i => (abs_le.mp (hb t i)).2⟩

#print axioms parent_orbit_reaches_zero
#print axioms parent_terminates

end RauzyNonball.Geometry
