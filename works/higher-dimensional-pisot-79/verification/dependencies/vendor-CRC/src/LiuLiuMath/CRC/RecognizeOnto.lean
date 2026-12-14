import LiuLiuMath.CRC.NativeAPI

/-! # A continuous digit map satisfying the shift law is onto on a nonempty shift. -/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine.Recognize

open Filter Topology Set

variable {A : Type*} {σ : A → List A} {q : ℕ}

/-- Shorter address prefixes are obtained by reduction of the longer residue. -/
lemma pos_mod (a : Addr q) {k n : ℕ} (h : k ≤ n) :
    (pos a n : ℤ) % (q^k : ℕ) = pos a k := by
  induction n, h using Nat.le_induction with
  | base =>
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast pos_lt a k)
  | succ n h ih =>
    obtain ⟨m, hm⟩ := pow_dvd_pow q h
    rw [pos, hm, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, mul_assoc,
      Int.add_mul_emod_self_left, ih]

/-- Translate a single point to match successively longer prefixes.
The limit belongs to the compact range. -/
theorem onto_of_step [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (x : X σ) (addr : X σ → Addr q) (hc : Continuous addr)
    (hs : ∀ t u n, (pos (addr (shift t u)) n : ℤ) = (pos (addr u) n + t) % (q^n : ℕ)) :
    Function.Surjective addr := by
  let _ := compact_shift σ
  intro a
  let y (n : ℕ) := shift ((pos a n : ℤ) - pos (addr x) n) x
  have hn (n : ℕ) : pos (addr (y n)) n = pos a n := by
    apply Int.ofNat_inj.mp
    unfold y
    rw [hs, show (pos (addr x) n : ℤ) + (pos a n - (pos (addr x) n : ℤ)) = pos a n by omega]
    exact pos_mod a le_rfl
  have hi (n i : ℕ) (h : i ≤ n) : pos (addr (y n)) i = pos a i := by
    apply Int.ofNat_inj.mp
    rw [← pos_mod (addr (y n)) h, hn, pos_mod a h]
  have ht : Tendsto (fun n => addr (y n)) atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with n h
    exact (digit_eq (hi n i (by omega)) (hi n (i+1) h)).symm
  exact (isCompact_range hc).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun n => mem_range_self (y n))

end LiuLiuMath.CRC.Nine.Recognize

