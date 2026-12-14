import LiuLiuMath.CRC.Descent

/-!
# From descent to divisibility

An observation along a translated orbit detects the coefficient at the right
end of a chain. A first difference divisible by c forces this coefficient to
be divisible by c. No field of positive characteristic is used.
-/

set_option autoImplicit false

namespace LiuLiuMath.CRC

variable {R N P : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

structure Ray (D : ChainData R N) where
  q : R
  eps : R →+* ℤ
  vanish : ∀ a ∈ D.I, eps a = 0
  tail : N →+ ℤ
  scale : ∀ a x, tail (a • x) = eps a * tail x
  one : tail D.h = 1
  stable : ∀ n, tail (D.F n D.h) = 1
  read : ℤ → N →+ ℤ
  diff : ∀ k x, read (k + 1) (q • x) = read (k + 1) x - read k x
  left : ∀ x, ∃ l, read l x = 0
  right : ∀ x, ∃ r, ∀ k ≥ r, read k x = tail x

namespace Ray

variable {D : ChainData R N} (W : Ray D)

theorem period (x y : N) (h : W.q • x = (D.c : R) • y) :
    (D.c : ℤ) ∣ W.tail x := by
  obtain ⟨l, hl⟩ := W.left x
  obtain ⟨r, hr⟩ := W.right x
  have hd (n : ℕ) : (D.c : ℤ) ∣ W.read (l + n) x := by
    induction n with
    | zero => simp [hl]
    | succ n ih =>
      have e := W.diff (l + n) x
      rw [h, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul] at e
      rw [Nat.cast_succ, ← add_assoc, ← sub_add_cancel (W.read (l + n + 1) x) (W.read (l + n) x),
        ← e]
      exact dvd_add (dvd_mul_right _ _) ih
  have ht := hd (r - l).toNat
  rwa [hr _ (by omega)] at ht

/-- An integral embedding into a finite module in which the augmentation
quotients have no integer torsion. For Laurent chains one can use a finite
free module and the truncated Taylor expansion at the identity. -/
structure Ambient (D : ChainData R N) (P : Type*) [AddCommGroup P] [Module R P] where
  j : N →ₗ[R] P
  inj : Function.Injective j
  cancel : ∀ (m k : ℕ) (v : P), 0 < k →
    (k : R) • v ∈ D.I ^ m • (⊤ : Submodule R P) → v ∈ D.I ^ m • (⊤ : Submodule R P)

variable (J : Ambient D P)

theorem jet (n : ℕ) (z : N) (hz : D.d z = 0) :
    J.j (D.F (2*n) z) ∈ D.I ^ n • (⊤ : Submodule R P) := by
  have hm : Submodule.map J.j (D.I ^ n • LinearMap.ker D.d) ≤
      D.I ^ n • (⊤ : Submodule R P) := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  apply J.cancel n ((D.c ^ 2) ^ n) _ (pow_pos (pow_pos D.pos _) _)
  rw [Nat.cast_pow, Nat.cast_pow, ← map_smul]
  exact hm (Submodule.mem_map.mpr ⟨_, D.descend n z hz, rfl⟩)

def pair : (N × N) →ₗ[R] P :=
  J.j.comp (W.q • LinearMap.fst R N N - (D.c : R) • LinearMap.snd R N N)

theorem pair_apply (x y : N) :
    W.pair J (x,y) = J.j (W.q • x - (D.c : R) • y) := rfl

variable [IsNoetherianRing R] [Module.Finite R P]

include J in
theorem detection :
    ∃ m : ℕ, ∀ x y : N, W.pair J (x,y) ∈ D.I ^ m • (⊤ : Submodule R P) →
      (D.c : ℤ) ∣ W.tail x := by
  let g : (N × N) →+ ℤ := W.tail.comp (LinearMap.fst R N N).toAddMonoidHom
  have hk : ∀ u, W.pair J u = 0 → (D.c : ℤ) ∣ g u := by
    rintro ⟨x, y⟩ hu
    rw [W.pair_apply, ← map_zero J.j] at hu
    exact W.period x y (sub_eq_zero.mp (J.inj hu))
  have hi : ∀ a ∈ D.I, ∀ u, g (a • u) = 0 := by
    intro a ha u
    change W.tail (a • u.1) = 0
    rw [W.scale, W.vanish _ ha, zero_mul]
  obtain ⟨m, hm⟩ := artin_rees_observation D.I (W.pair J) g D.c hk hi
  exact ⟨m, fun x y => hm (x,y)⟩

include J in
/-- At one finite depth, every return along the chosen lattice direction has
augmentation divisible by the number of sheets. -/
theorem finite_depth :
    ∃ m : ℕ, ∀ a ∈ D.I, ∀ b : R, D.A (2*m) a = W.q * b → (D.c : ℤ) ∣ W.eps b := by
  obtain ⟨m, hm⟩ := W.detection J
  refine ⟨m, ?_⟩
  intro a ha b hb
  obtain ⟨e, _, he⟩ := D.lift a ha
  let z := a • D.h - (D.c : R) • e
  have hz : D.d z = 0 := by
    dsimp [z]
    rw [map_sub, map_smul, map_smul, D.mass, he, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have ht := jet J m z hz
  dsimp [z] at ht
  rw [map_sub, D.scalar, hb, mul_smul, D.scalar, map_natCast] at ht
  have hd := hm (b • D.F (2*m) D.h) (D.F (2*m) e) ht
  rwa [W.scale, W.stable, mul_one] at hd

end Ray
end LiuLiuMath.CRC
