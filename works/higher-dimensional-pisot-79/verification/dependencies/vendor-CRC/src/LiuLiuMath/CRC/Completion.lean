import LiuLiuMath.CRC.Presentation

/-!
# A sufficient geometric presentation for the power-of-norm assertion

The hypotheses describe coordinates of the edge model. This file does not
assert their existence for every substitution tiling.
-/

set_option autoImplicit false
namespace LiuLiuMath.CRC
variable {R N L : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup L]

/-- A Laurent polynomial has a least-height term. After normalizing its
exponent, powers of the remaining terms eventually leave every fixed window. -/
structure Windows (R N : Type*) [CommRing R] [AddCommGroup N] [Module R N] where
  samples : Set (N →+ ℤ)
  detect : ∀ x : N, x ≠ 0 → ∃ f ∈ samples, f x ≠ 0
  strip : ∀ a : R, a ≠ 0 → ∃ (b e : R) (k : ℤ), k ≠ 0 ∧ b * a = (k : R) - e ∧
    ∀ x : N, ∀ f ∈ samples, ∃ m : ℕ, f ((e ^ m) • x) = 0

theorem Windows.free_action (V : Windows R N) (a : R) (ha : a ≠ 0) :
    Function.Injective (fun x : N => a • x) := by
  intro x y h
  by_contra hn
  let z := x - y
  have hz : a • z = 0 := by rw [show z = x - y from rfl, smul_sub]; exact sub_eq_zero.mpr h
  obtain ⟨f, hf, hv⟩ := V.detect z (sub_ne_zero.mpr hn)
  obtain ⟨b, e, k, hk, he, hw⟩ := V.strip a ha
  have h₀ : (b * a) • z = 0 := by rw [mul_smul, hz, smul_zero]
  rw [he, sub_smul, sub_eq_zero] at h₀
  have hi (m : ℕ) : (e ^ m) • z = (k ^ m) • z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_smul, ← h₀, Int.cast_smul_eq_zsmul, smul_comm, ih,
        ← mul_smul, pow_succ']
  obtain ⟨m, hm⟩ := hw z f hf
  rw [hi, map_zsmul, zsmul_eq_mul] at hm
  exact mul_ne_zero (pow_ne_zero _ hk) hv hm

/-- The low-order integral Taylor coefficients detect ideal powers. -/
structure Jets (I : Ideal R) where
  coeff : ℕ → Set (R →+ ℤ)
  test : ∀ m a, a ∈ I ^ m ↔ ∀ f ∈ coeff m, f a = 0

theorem Jets.cancel {I : Ideal R} (J : Jets I) (m k : ℕ) (x : R)
    (hk : 0 < k) (h : (k : R) * x ∈ I ^ m) : x ∈ I ^ m := by
  apply (J.test m x).mpr
  intro f hf
  have he := (J.test m _).mp h f hf
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr hk.ne')

namespace Presentation

variable (S : Presentation R N L)

/-- The right-hand value of a complete ray is measured one colour at a
time. The tail is one, whereas the augmentation of its boundary is c. -/
structure Orbit (S : Presentation R N L) where
  X : L → R
  unit : X 0 = 1
  mul : ∀ v w, X (v+w) = X v * X w
  aug : ∀ v, S.eps (X v) = 1
  u : L
  read : ℤ → N →+ ℤ
  tail : N →+ ℤ
  scale : ∀ a x, tail (a • x) = S.eps a * tail x
  onRaw : tail S.raw = 1
  onFinite : ∀ e ∈ S.E, tail e = 0
  invariant : ∀ n, tail (S.F n S.raw) = 1
  shift : ∀ k x, read (k + 1) (X u • x) = read k x
  left : ∀ x, ∃ l, read l x = 0
  right : ∀ x, ∃ r, ∀ k ≥ r, read k x = tail x

theorem iterate_preserves (n : ℕ) (x : N) (hx : x ∈ S.E) : S.F n x ∈ S.E := by
  induction n with
  | zero => rwa [S.start]
  | succ n ih => rw [Nat.add_comm n 1, S.add]; exact S.preserves _ ih

variable {S} (O : Orbit S)

noncomputable def Orbit.ray (f : N) (hf : f ∈ S.E) (hc : S.d (S.raw + f) = (S.c : R)) :
    Ray (S.data f hf hc) where
  q := 1 - O.X O.u
  eps := S.eps
  vanish _ ha := ha
  tail := O.tail
  scale := O.scale
  one := by
    change O.tail (S.raw + f) = 1
    rw [map_add, O.onRaw, O.onFinite _ hf, add_zero]
  stable n := by
    change O.tail (S.F n (S.raw + f)) = 1
    rw [map_add, map_add, O.invariant, O.onFinite _ (S.iterate_preserves _ _ hf), add_zero]
  read := O.read
  diff k x := by rw [sub_smul, one_smul, map_sub, O.shift]
  left := O.left
  right := O.right

variable [IsNoetherianRing R] [Module.Finite R N]

/-- Arithmetic conclusion for a translated complete-ray presentation. -/
theorem divisibility_of_presentation (V : Windows R N) (J : Jets S.I)
    (B : L →+ L) (norm s : ℕ)
    (act : ∀ n v, S.A n (O.X v) = O.X ((B : L → L)^[n] v))
    (cover : ∀ v : L, ∃ w, B w = (norm ^ s) • v) :
    ∃ k : ℕ, S.c ∣ norm ^ k := by
  obtain ⟨f, hf, hc⟩ := S.correct
  let G : Lattice (O.ray f hf hc) L norm s :=
    { X := O.X
      unit := O.unit
      mul := O.mul
      aug := O.aug
      mem := fun v => by
        change S.eps (1 - O.X v) = 0
        rw [map_sub, map_one, O.aug, sub_self]
      u := O.u
      direction := rfl
      B := B
      intertwine := act
      cover := cover }
  exact G.divisibility J.cancel V.free_action

end Presentation
end LiuLiuMath.CRC
