import LiuLiuMath.CRC.VRecSeparation

/-! # Offsets of substituted words in a pair of neighbouring supertiles -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Filter Set
variable {A Y : Type} {S : RealSubstitution A}

/-- Choose one scale at which each expanded tile is longer than any original tile. -/
lemma vrec_scale [Finite A] (hρ : 1 < S.ρ) :
    ∃ j : ℕ, ∀ a c, S.ℓ a < S.ρ ^ j * S.ℓ c := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ a c, S.ℓ a < S.ρ ^ j * S.ℓ c := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun c => ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hρ).eventually
      (eventually_gt_atTop (S.ℓ a / S.ℓ c))] with j hj
    exact (div_lt_iff₀ (S.pos c)).mp hj
  exact h.exists

namespace Charts
variable [MetricSpace Y] (T : S.Charts Y)

/-- Offsets are measured before the final `n` inflations. A witness includes
an actual occurrence of the neighbouring pair, so illegal pairs give the empty set. -/
def vrecOffsets (j n : ℕ) (a b c : A) : Set ℝ :=
  {r | 0 ≤ r ∧ r ≤ S.ρ ^ j * S.ℓ b ∧ ∃ x u, T.occ x u b ∧ T.occ x (u + S.ℓ b) c ∧
    S.Reads T.occ (T.inflate (n + j) x) (S.ρ ^ n * (S.ρ ^ j * u + r)) (blockWord S.σ n a)}

/-- The interval bounds put the entire reading inside the expanded pair,
so an existential witness works at every occurrence of the same pair. -/
lemma vrec_read_of_mem {j n : ℕ} (large : ∀ a c, S.ℓ a < S.ρ ^ j * S.ℓ c)
    {a b c : A} {r u : ℝ} {x : Y} (hr : r ∈ T.vrecOffsets j n a b c)
    (hb : T.occ x u b) (hc : T.occ x (u + S.ℓ b) c) :
    S.Reads T.occ (T.inflate (n + j) x) (S.ρ ^ n * (S.ρ ^ j * u + r))
      (blockWord S.σ n a) := by
  obtain ⟨hl, hu, z, v, hb', hc', hz⟩ := hr
  apply T.vrec_copy_read (T.pair_read hb' hc' (n + j)) (T.pair_read hb hc (n + j)) hz
  · rw [pow_add]
    linarith only [mul_nonneg (pow_pos S.positive n).le hl]
  · rw [total_join, physical_block, physical_block, physical_block, pow_add]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hu (large a c).le)
      (pow_pos S.positive n).le]
  · rw [pow_add]
    ring

lemma vrec_mono (seq : ∀ n x, T.inflate (n + 1) x = T.inflate 1 (T.inflate n x))
    (j : ℕ) (a b c : A) : Monotone (fun n => T.vrecOffsets j n a b c) := by
  apply monotone_nat_of_le_succ
  intro n r hr
  obtain ⟨hl, hu, x, u, hb, hc, h⟩ := hr
  refine ⟨hl, hu, x, u, hb, hc, ?_⟩
  rw [Nat.add_right_comm n 1 j, seq, block_add S.σ n 1 a]
  have g := T.vrec_expand h 1
  rw [pow_one, ← mul_assoc, ← pow_succ'] at g
  exact g

/-- One gap works simultaneously at all levels and for all triples.
Monotonicity moves any two witnesses to a common level of order at least three. -/
theorem vrec_offset_separation (hρ : 1 < S.ρ) (proper : ProperEnds S.σ)
    (positive : ∀ a b, b ∈ S.σ a) (onto : ∀ n, Function.Surjective (T.inflate n))
    (seq : ∀ n x, T.inflate (n + 1) x = T.inflate 1 (T.inflate n x))
    (covers : ∀ x t, ∃ u a, T.occ x u a ∧ u ≤ t ∧ t < u + S.ℓ a)
    (aper : ∀ p : ℝ, 0 < p → ¬ (∀ x u a, T.occ x u a → T.occ x (u+p) a))
    {j : ℕ} (large : ∀ a c, S.ℓ a < S.ρ ^ j * S.ℓ c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a b c : A) (r s : ℝ),
      r ∈ ⋃ n, T.vrecOffsets j n a b c → s ∈ ⋃ n, T.vrecOffsets j n a b c →
      r < s → δ ≤ s - r := by
  obtain ⟨δ, hδ, sep⟩ := T.vrec_separation hρ proper positive onto covers aper
  refine ⟨δ, hδ, ?_⟩
  intro a b c r s hr hs hrs
  obtain ⟨m, hm⟩ := mem_iUnion.mp hr
  obtain ⟨k, hk⟩ := mem_iUnion.mp hs
  let n := max 3 (max m k)
  have mono := T.vrec_mono seq j a b c
  have hr' : r ∈ T.vrecOffsets j n a b c := mono (show m ≤ n by unfold n; omega) hm
  have hs' : s ∈ T.vrecOffsets j n a b c := mono (show k ≤ n by unfold n; omega) hk
  obtain ⟨_, _, x, u, hb, hc, hx⟩ := hr'
  have hy := T.vrec_read_of_mem large hs' hb hc
  apply sep n (le_max_left ..) _ _ _ a (sub_pos.mpr hrs) hx
  rw [show S.ρ ^ n * (S.ρ ^ j * u + r) + S.ρ ^ n * (s - r) =
    S.ρ ^ n * (S.ρ ^ j * u + s) by ring]
  exact hy

end Charts
end LiuLiuMath.CRC.RealSubstitution
