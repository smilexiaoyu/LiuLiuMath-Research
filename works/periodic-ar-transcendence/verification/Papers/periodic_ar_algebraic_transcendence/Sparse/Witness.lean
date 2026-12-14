/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Sparse.Blocks
public import Papers.periodic_ar_algebraic_transcendence.Sparse.Estimates
public import Papers.periodic_ar_algebraic_transcendence.Target

/-!
# Sparse mismatch witnesses for the actual periodic AR word

After fixing the base and the density, we choose the lift depth. The
enumeration, the two indices and their common frequent set may depend
on these choices. The word and its shift are the only streams used.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

open Filter Sparse

variable {A : Type*} [Fintype A] [DecidableEq A]
  {a : A} {tail : List A} {u : ℕ → A} {d : A → ℤ} {β : ℂ} {η : ℝ}

/-- All fields of the fixed-base witness follow from coverage and the given limit.
No algebraicity of the base is needed for this combinatorial construction. -/
theorem ar_sparseMismatchWitness (hcard : 2 ≤ Fintype.card A)
    (hcov : ∀ b, b ∈ a :: tail) (hu : IsLimitWord (a :: tail) a u)
    (hd : Nonconstant d) (hβ : 1 < ‖β‖) (hη : 0 < η) :
    Nonempty (SparseMismatchWitness (d ∘ u) β η) := by
  obtain ⟨Γ, hΓ, hs⟩ := closed_seeds hcard hcov hu
  obtain ⟨C, hC⟩ := exists_ratio hcov
  obtain ⟨N, w, hw, K, hdens⟩ := choose_depth hΓ hs hC u hη
  have h := hw.aligned hcard hcov hu (hw.irreducible hΓ hs)
  obtain ⟨ht, ht0⟩ := inverse_base hβ
  obtain ⟨f, hf, hm, hcover, j₀, j₁, hj, hfreq⟩ := hw.enumerate hcov hΓ hs hd ht ht0
  refine ⟨{
    shift := displacement a tail N
    lo := lo a tail N u w f
    hi := hi (a :: tail) w f
    shift_tendsto := displacement_tendsto hcard hcov N
    interval_nonempty := fun n j ↦ (h.first_bounds n (hm j)).2.1
    interval_order := ?_
    cover := ?_
    prefix_density := ?_
    lower_gaps := ?_
    fixed_endpoint_bound := ?_
    two_survivors := ?_ }⟩
  · intro n j
    have hp := width_pos (a :: tail) n (List.cons_ne_nil a [])
    exact (Nat.lt_add_of_pos_right hp).trans_le ((h.gaps hf hm n).2 j)
  · intro n i hne
    have hs' : u (displacement a tail N n + i) ≠ u i := fun he ↦ hne (congrArg d he)
    obtain ⟨k, hk, hlow, hhigh⟩ := h.cover_block hs'
    obtain ⟨j, rfl⟩ := hcover k hk
    exact ⟨j, hlow, hhigh⟩
  · exact ⟨K + 1, Eventually.of_forall fun n m hM ↦ h.prefix_density hf hm hη hdens n m hM⟩
  · obtain ⟨c, hc, he⟩ := h.lower_gaps hC hf hm
    exact ⟨c, hc, Eventually.of_forall he⟩
  · intro j
    obtain ⟨D, hD, he⟩ := endpoint_bound hcard hcov hC w f N j
    exact ⟨D, hD, Eventually.of_forall he⟩
  · exact ⟨j₀, j₁, hj, hfreq.mono fun _ he ↦
      ⟨h.block_ne ht0 (hm j₀) he.1, h.block_ne ht0 (hm j₁) he.2⟩⟩

end

end Papers.periodic_ar_algebraic_transcendence
