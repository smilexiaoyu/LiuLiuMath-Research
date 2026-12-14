import Mathlib.RingTheory.Filtration

/-!
# Integral descent for finite chains and a complete half-ray

The proof uses Artin–Rees before reducing coefficients. In particular it never
divides by the sheet number in positive characteristic.
-/

set_option autoImplicit false

namespace LiuLiuMath.CRC

variable {R N P : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- A finite-chain submodule E, enlarged by a single half-ray h. The index of
F counts blocks of inflation. The boundary convention is start minus end. -/
structure ChainData (R N : Type*) [CommRing R] [AddCommGroup N] [Module R N] where
  I : Ideal R
  E : Submodule R N
  d : N →ₗ[R] R
  h : N
  c : ℕ
  pos : 0 < c
  mass : d h = (c : R)
  generate : ∀ z, ∃ e ∈ E, ∃ a : R, z = e + a • h
  edges : ∀ e ∈ E, d e ∈ I
  lift : ∀ a ∈ I, ∃ e ∈ E, d e = a
  A : ℕ → R →+* R
  F : ℕ → N →+ N
  start : ∀ x, F 0 x = x
  add : ∀ m n x, F (m + n) x = F m (F n x)
  scalar : ∀ n a x, F n (a • x) = A n a • F n x
  aug : ∀ n a, a ∈ I → A n a ∈ I
  chain : ∀ n x, d (F n x) = A n (d x)
  finite : ∀ e ∈ E, F 1 e ∈ E
  cut : ∀ a ∈ I, F 1 (a • h) ∈ E
  rank : ∀ e ∈ E, d e = 0 → F 1 e ∈ I • E

namespace ChainData

variable (D : ChainData R N)

theorem finite_cycle (z : N) (hz : D.d z = 0) :
    (D.c : R) • D.F 1 z ∈ D.E := by
  obtain ⟨e, he, a, rfl⟩ := D.generate z
  rw [map_add, map_smul, D.mass, smul_eq_mul] at hz
  have h₁ : (D.c : R) • (e + a • D.h) = (D.c : R) • e - D.d e • D.h := by
    rw [smul_add, smul_smul, mul_comm, eq_neg_of_add_eq_zero_right hz, neg_smul, sub_eq_add_neg]
  have h₂ := D.E.sub_mem (D.E.smul_mem (D.c : R) (D.finite e he))
    (D.cut _ (D.edges e he))
  have h₃ := congrArg (D.F 1) h₁
  rw [D.scalar, map_natCast, map_sub, D.scalar, map_natCast] at h₃
  exact h₃.symm ▸ h₂

/-- Multiplication by c followed by subtraction of the boundary times h. -/
def project : N →ₗ[R] N :=
  (D.c : R) • LinearMap.id - D.d.smulRight D.h

theorem project_apply (x : N) : D.project x = (D.c : R) • x - D.d x • D.h := rfl

theorem project_cycle (x : N) : D.project x ∈ LinearMap.ker D.d := by
  rw [LinearMap.mem_ker, project_apply, map_sub, map_smul, map_smul, D.mass,
    smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

/-- The first block makes a cycle finite up to c. The second kills its
augmentation. Projection then puts the coefficients back in the cycle module. -/
theorem two_blocks (z : N) (hz : z ∈ LinearMap.ker D.d) :
    ((D.c : R) ^ 2) • D.F 2 z ∈ D.I • LinearMap.ker D.d := by
  change D.d z = 0 at hz
  have h₁ := D.rank _ (D.finite_cycle z hz) (by rw [map_smul, D.chain, hz, map_zero, smul_zero])
  rw [D.scalar, map_natCast, ← D.add] at h₁
  have h₂ : D.project ((D.c : R) • D.F 2 z) ∈ D.I • LinearMap.ker D.d := by
    have hm : Submodule.map D.project (D.I • D.E) ≤ D.I • LinearMap.ker D.d := by
      rw [Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl (by
        rintro _ ⟨x, _, rfl⟩
        exact D.project_cycle x)
    exact hm (Submodule.mem_map.mpr ⟨_, h₁, rfl⟩)
  rw [D.project_apply, map_smul, D.chain, hz, map_zero, smul_zero, zero_smul,
    sub_zero, smul_smul, ← pow_two] at h₂
  exact h₂

/-- Uniform descent, before any division or change of characteristic. -/
theorem descend (n : ℕ) (z : N) (hz : z ∈ LinearMap.ker D.d) :
    (((D.c : R) ^ 2) ^ n) • D.F (2 * n) z ∈ (D.I ^ n) • LinearMap.ker D.d := by
  induction n generalizing z with
  | zero => simpa [D.start] using hz
  | succ n ih =>
    have h₁ : ∀ x ∈ D.I • LinearMap.ker D.d,
        (((D.c : R) ^ 2) ^ n) • D.F (2 * n) x ∈
          D.I • ((D.I ^ n) • LinearMap.ker D.d) := by
      intro x hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro a ha y hy
        rw [D.scalar, smul_comm (((D.c : R)^2)^n) (D.A (2*n) a)]
        exact Submodule.smul_mem_smul (D.aug _ _ ha) (ih y hy)
      · intro x y hx hy
        rw [map_add, smul_add]
        exact Submodule.add_mem _ hx hy
    specialize h₁ _ (D.two_blocks z hz)
    rw [D.scalar, map_pow, map_natCast, ← D.add, smul_smul (((D.c : R)^2)^n) ((D.c : R)^2), ← pow_succ] at h₁
    rw [Nat.mul_succ, pow_succ' D.I, Submodule.mul_smul]
    exact h₁

end ChainData

/-- At a fixed finite depth, a linear observation vanishes on the preimage
of that depth if it kills the kernel and the first ideal multiple. -/
theorem artin_rees_observation [IsNoetherianRing R] [Module.Finite R P]
    (I : Ideal R) (f : N →ₗ[R] P) (g : N →+ ℤ) (c : ℕ)
    (hk : ∀ x, f x = 0 → (c : ℤ) ∣ g x)
    (hi : ∀ a ∈ I, ∀ x, g (a • x) = 0) :
    ∃ m : ℕ, ∀ x, f x ∈ (I ^ m) • (⊤ : Submodule R P) → (c : ℤ) ∣ g x := by
  obtain ⟨k, hk'⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range f)
  refine ⟨k + 1, ?_⟩
  intro x hx
  have hr : f x ∈ (I ^ (k + 1)) • (⊤ : Submodule R P) ⊓ LinearMap.range f :=
    ⟨hx, ⟨x, rfl⟩⟩
  rw [hk' _ (Nat.le_succ _), show k.succ - k = 1 by omega, pow_one] at hr
  have hr' : f x ∈ I • LinearMap.range f :=
    (Submodule.smul_mono le_rfl inf_le_right) hr
  rw [← Submodule.map_top, ← Submodule.map_smul''] at hr'
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hr'
  have gy : g y = 0 := by
    refine Submodule.smul_induction_on hy (fun a ha z _ => hi a ha z) ?_
    intro u v hu hv
    rw [map_add, hu, hv, add_zero]
  have h := hk (x - y) (by rw [map_sub, he, sub_self])
  rwa [map_sub, gy, sub_zero] at h

end LiuLiuMath.CRC
