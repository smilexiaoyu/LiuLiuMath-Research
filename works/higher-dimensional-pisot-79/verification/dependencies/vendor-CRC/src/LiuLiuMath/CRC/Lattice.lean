import LiuLiuMath.CRC.Tail

/-!
# Return lattice and norm powers

The covering property is the integral identity for the constant term in
a monic relation for the expansion. It is not a divisibility input about c.
-/

set_option autoImplicit false

namespace LiuLiuMath.CRC

variable {R N P L : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup L]

/-- Translation by v is multiplication by X v. The block B acts on the
return lattice. For a block of length s the covering integer is norm^s. -/
structure Lattice {D : ChainData R N} (W : Ray D) (L : Type*) [AddCommGroup L]
    (norm s : ℕ) where
  X : L → R
  unit : X 0 = 1
  mul : ∀ v w, X (v + w) = X v * X w
  aug : ∀ v, W.eps (X v) = 1
  mem : ∀ v, 1 - X v ∈ D.I
  u : L
  direction : W.q = 1 - X u
  B : L →+ L
  intertwine : ∀ n v, D.A n (X v) = X ((B : L → L)^[n] v)
  cover : ∀ v : L, ∃ w, B w = (norm ^ s) • v

theorem cover_iterate (B : L →+ L) (b : ℕ) (hc : ∀ v : L, ∃ w, B w = b • v)
    (k : ℕ) (v : L) : ∃ w : L, (B : L → L)^[k] w = (b ^ k) • v := by
  induction k generalizing v with
  | zero => exact ⟨v, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih v
    obtain ⟨w, hw⟩ := hc z
    refine ⟨w, ?_⟩
    rw [Function.iterate_succ_apply, hw, pow_succ', mul_smul, ← hz]
    exact (show Function.Commute (B : L → L) (fun x => b • x) from
      fun x => map_nsmul B b x).iterate_left k z

namespace Lattice

variable {D : ChainData R N} {W : Ray D} {norm s : ℕ}
  (G : Lattice W L norm s)

theorem quotient (n : ℕ) :
    ∃ b : R, 1 - G.X (n • G.u) = W.q * b ∧ W.eps b = (n : ℤ) := by
  induction n with
  | zero => exact ⟨0, by simp [G.unit]⟩
  | succ n ih =>
    obtain ⟨b, hb, he⟩ := ih
    refine ⟨b + G.X (n • G.u), ?_, ?_⟩
    · rw [succ_nsmul, G.mul, mul_add, ← hb, G.direction, sub_mul, one_mul,
        mul_comm (G.X G.u), ← add_sub_assoc, sub_add_cancel]
    · rw [map_add, he, G.aug, Nat.cast_succ]

variable [IsNoetherianRing R] [Module.Finite R P]

include G in
/-- Divisibility for any chain presentation with the stated return lattice.
The power obtained need not be one. -/
theorem rank_dvd_norm_pow (J : Ray.Ambient D P) :
    ∃ k : ℕ, D.c ∣ norm ^ k := by
  obtain ⟨m, hm⟩ := W.finite_depth J
  obtain ⟨v, hv⟩ := cover_iterate G.B (norm ^ s) G.cover (2*m) G.u
  obtain ⟨b, hb, he⟩ := G.quotient ((norm ^ s) ^ (2*m))
  have hd := hm _ (G.mem v) b (by rw [map_sub, map_one, G.intertwine, hv, hb])
  rw [he, Int.natCast_dvd_natCast] at hd
  exact ⟨s * (2*m), by rwa [pow_mul]⟩

include G in
theorem rank_one_of_unit (J : Ray.Ambient D P) (hu : norm = 1) : D.c = 1 := by
  obtain ⟨k, hk⟩ := G.rank_dvd_norm_pow J
  rw [hu, one_pow] at hk
  exact Nat.eq_one_of_dvd_one hk

end Lattice
end LiuLiuMath.CRC
