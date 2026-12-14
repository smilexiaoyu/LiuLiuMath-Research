import LiuLiuMath.CRC.VRecReads

/-! # A repeated supertile forces a lower bound on the displacement

Every twice substituted letter contains any prescribed letter with a successor.
The common first letter of the successor supplies right-hand room in which to
compare occurrences, even across a supertile boundary.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
variable {A Y : Type} {S : RealSubstitution A} {e : A}

/-- Positivity and genuine expansion ensure that the initial letter has a successor. -/
lemma vrec_two_letters (hρ : 1 < S.ρ) (positive : ∀ a b, b ∈ S.σ a)
    (he : ∀ i, ∃ w, S.σ i = e :: w) (a : A) : ∃ f w, S.σ a = e :: f :: w := by
  obtain ⟨w, hw⟩ := he a
  cases w with
  | nil =>
    have ha : a = e := by simpa only [hw, List.mem_singleton] using positive a a
    have eq := S.lengths a
    rw [hw, total, total, add_zero, ← ha] at eq
    exact ((lt_mul_of_one_lt_left (S.pos a) hρ).ne eq).elim
  | cons f w => exact ⟨f, w, hw⟩

lemma vrec_double (hρ : 1 < S.ρ) (positive : ∀ a b, b ∈ S.σ a)
    (he : ∀ i, ∃ w, S.σ i = e :: w) (a d : A) :
    ∃ l f r, (S.σ a).flatMap S.σ = l ++ d :: f :: r := by
  obtain ⟨b, w, hw⟩ := vrec_two_letters hρ positive he a
  obtain ⟨l, t, ht⟩ := List.append_of_mem (positive e d)
  obtain ⟨z, hz⟩ := he b
  obtain ⟨f, r, hr⟩ := List.exists_cons_of_ne_nil
    (show t ++ e :: (z ++ w.flatMap S.σ) ≠ [] by simp)
  refine ⟨l, f, r, ?_⟩
  rw [hw, List.flatMap_cons, List.flatMap_cons, ht, hz, List.append_assoc,
    List.cons_append, List.cons_append, hr]

/-- The word of order `k + 3` contains each word of order `k + 1` together
with the common prefix of its next neighbour. -/
lemma vrec_subword (hρ : 1 < S.ρ) (positive : ∀ a b, b ∈ S.σ a)
    (he : ∀ i, ∃ w, S.σ i = e :: w) (a d : A) (k : ℕ) :
    ∃ l r, blockWord S.σ (k + 3) a =
      l ++ (blockWord S.σ (k + 1) d ++ blockWord S.σ k e) ++ r := by
  obtain ⟨l, f, r, hr⟩ := vrec_double hρ positive he a d
  obtain ⟨z, hz⟩ := he f
  have h : blockWord S.σ (k + 3) a = ((S.σ a).flatMap S.σ).flatMap
      (blockWord S.σ (k + 1)) := by rw [List.flatMap_assoc]; rfl
  have hf : blockWord S.σ (k + 1) f =
      blockWord S.σ k e ++ z.flatMap (blockWord S.σ k) := by
    simp only [blockWord, hz, List.flatMap_cons]
  refine ⟨l.flatMap (blockWord S.σ (k + 1)),
    z.flatMap (blockWord S.σ k) ++ r.flatMap (blockWord S.σ (k + 1)), ?_⟩
  rw [h, hr, List.flatMap_append, List.flatMap_cons, List.flatMap_cons, hf]
  simp only [List.append_assoc]

namespace Charts
variable [MetricSpace Y] (T : S.Charts Y)

/-- At every expanded tile one also reads the common beginning of the next tile. -/
lemma vrec_extended_read (he : ∀ i, ∃ w, S.σ i = e :: w)
    {z : Y} {u : ℝ} {d : A} (hd : T.occ z u d) (k : ℕ) :
    S.Reads T.occ (T.inflate (k + 1) z) (S.ρ ^ (k + 1) * u)
      (blockWord S.σ (k + 1) d ++ blockWord S.σ k e) := by
  obtain ⟨b, hb⟩ := T.next hd
  obtain ⟨w, hw⟩ := he b
  have h := T.pair_read hd hb (k + 1)
  have h₁ : blockWord S.σ (k + 1) b =
      blockWord S.σ k e ++ w.flatMap (blockWord S.σ k) := by
    simp only [blockWord, hw, List.flatMap_cons]
  rw [h₁, ← List.append_assoc] at h
  exact h.vrec_prefix

/-- A smaller positive displacement would be a period of every tiling. -/
theorem vrec_block_separation (hρ : 1 < S.ρ) (positive : ∀ a b, b ∈ S.σ a)
    (he : ∀ i, ∃ w, S.σ i = e :: w)
    (onto : ∀ n, Function.Surjective (T.inflate n))
    (covers : ∀ x t, ∃ u a, T.occ x u a ∧ u ≤ t ∧ t < u + S.ℓ a)
    (aper : ∀ p : ℝ, 0 < p → ¬ (∀ x u a, T.occ x u a → T.occ x (u+p) a))
    {k : ℕ} {x : Y} {q p : ℝ} {a : A}
    (h₁ : S.Reads T.occ x q (blockWord S.σ (k + 3) a))
    (h₂ : S.Reads T.occ x (q+p) (blockWord S.σ (k + 3) a))
    (hp : 0 < p) : S.ρ ^ k * S.ℓ e ≤ p := by
  by_contra! small
  apply aper p hp
  intro y t i hi
  obtain ⟨z, rfl⟩ := onto (k + 1) y
  obtain ⟨u, d, hd, hl, hr⟩ := T.vrec_cover covers z (k + 1) t
  obtain ⟨l, r, hw⟩ := vrec_subword hρ positive he a d k
  rw [hw] at h₁ h₂
  have h₂' := h₂.vrec_slice
  rw [add_right_comm q p] at h₂'
  apply T.vrec_patch_period h₁.vrec_slice h₂' (T.vrec_extended_read he hd k) hi hp hl
  rw [total_join, physical_block, physical_block]
  linarith

/-- Uniform separation after dividing positions by the expansion of the word. -/
theorem vrec_separation (hρ : 1 < S.ρ) (proper : ProperEnds S.σ)
    (positive : ∀ a b, b ∈ S.σ a) (onto : ∀ n, Function.Surjective (T.inflate n))
    (covers : ∀ x t, ∃ u a, T.occ x u a ∧ u ≤ t ∧ t < u + S.ℓ a)
    (aper : ∀ p : ℝ, 0 < p → ¬ (∀ x u a, T.occ x u a → T.occ x (u+p) a)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (x : Y) (q p : ℝ) (a : A), 0 < p →
      S.Reads T.occ x q (blockWord S.σ n a) →
      S.Reads T.occ x (q + S.ρ ^ n * p) (blockWord S.σ n a) → δ ≤ p := by
  obtain ⟨e, _, he⟩ := proper
  refine ⟨S.ℓ e / S.ρ ^ 3, div_pos (S.pos e) (pow_pos S.positive _), ?_⟩
  intro n hn x q p a hp h₁ h₂
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hk
  subst n
  have h := T.vrec_block_separation hρ positive (fun i => (he i).1) onto covers aper
    h₁ h₂ (mul_pos (pow_pos S.positive _) hp)
  rw [pow_add, mul_assoc] at h
  exact (div_le_iff₀' (pow_pos S.positive 3)).mpr
    (le_of_mul_le_mul_left h (pow_pos S.positive k))

end Charts
end LiuLiuMath.CRC.RealSubstitution
