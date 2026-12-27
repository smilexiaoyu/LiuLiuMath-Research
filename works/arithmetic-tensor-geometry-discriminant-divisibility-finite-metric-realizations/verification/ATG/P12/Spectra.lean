/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import ATG.GeoQuadratic
public import ATG.GeoUniversal
public import ATG.P12.Model
public import Mathlib.Data.Nat.Squarefree

/-!
# Entire principal denominator spectra in a fixed format

This theorem concerns every positive denominator,
and is strictly stronger than a statement concerning only its least value.
The shape in `fixed_format_principal_spectra` is chosen before the table.
-/

public section
noncomputable section
open scoped Classical
namespace ATG.P12
open Geo

variable {V : Type} [Fintype V]

/-- Coordinatewise divisibility gives a direct witness, without an auxiliary tensor. -/
theorem block_direct {I B : Type} [Fintype I] [Fintype B]
    [DecidableEq I] [DecidableEq B] (π : B → I)
    {w v : I → ℕ} {D : ℕ} (h : ∀ i, w i ∣ D ^ 3 * v i) :
    ∃ A : Matrix I I ℤ,
      act A 1 1 (Fiber.tensor π (fun i => (w i : ℤ))) =
        scaleT ((D : ℤ) ^ 3) (Fiber.tensor π (fun i => (v i : ℤ))) := by
  classical
  let q (i : I) := Classical.choose (h i)
  have eq (i : I) : (q i : ℤ) * (w i : ℤ) = (D : ℤ) ^ 3 * (v i : ℤ) := by
    rw [mul_comm]
    exact_mod_cast (Classical.choose_spec (h i)).symm
  let A : Matrix I I ℤ := Matrix.of fun a b => if a = b then (q a : ℤ) else 0
  refine ⟨A, ?_⟩
  funext a b c
  have e : (q a : ℤ) * Fiber.tensor π (fun i => (w i : ℤ)) a b c =
      (D : ℤ) ^ 3 * Fiber.tensor π (fun i => (v i : ℤ)) a b c := by
    simp only [Fiber.tensor, mul_ite, eq, mul_zero]
  simpa [act, A, Matrix.one_apply, scaleT, ite_mul] using e

/-- Distinct squarefree dimensions isolate arbitrary positive block weights. -/
theorem squarefree_block_spectrum {I : Type} [Fintype I]
    {P w v : I → ℕ} (hp : ∀ i, 0 < P i) (hs : ∀ i, Squarefree (P i))
    (hi : Function.Injective P) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    {D : ℕ} (hD : 0 < D) :
    Feas D (Fiber.tensor (fun b : Copies P => b.1) (fun i => (w i : ℤ)))
      (Fiber.tensor (fun b : Copies P => b.1) (fun i => (v i : ℤ))) ↔
        ∀ i, w i ∣ D ^ 3 * v i := by
  classical
  let π : Copies P → I := fun b => b.1
  have hπ : Function.Surjective π := fun i => ⟨⟨i, 0, hp i⟩, rfl⟩
  constructor
  · intro hf i
    obtain ⟨J, fj, nj, u, c, hu, hc, he⟩ := Fiber.graph hπ hD hw hv hf
    let _ := fj
    let _ := nj
    simp only [π, fiber_card] at he
    exact Fiber.square_isolate (N := Finset.univ.sup P) (v := fun t => D ^ 3 * v t) i hp
      (fun t => Finset.le_sup (Finset.mem_univ t))
      (fun t p => (hs t).natFactorization_le_one p) hi (hw i)
      (fun t => Nat.mul_pos (pow_pos hD 3) (hv t)) hu hc (fun j => he j i)
  · exact Fiber.upper

/-- Local dimensions are n, R, R with R at most 4 n squared. -/
theorem fixed_format_principal_spectra (I : Type) [Fintype I] :
    ∃ P : I → ℕ, Fintype.card (Copies P) ≤ 4 * (Fintype.card I) ^ 2 ∧
      ∀ δ : I → I → ℕ, (∀ x y, 0 < δ x y) → (∀ x, δ x x = 1) →
        (∀ x y z, δ x z ∣ δ x y * δ y z) →
        (∀ x, matrixTensor P (δ x) ≠ 0) ∧
        (∀ H, (∀ x y, δ x y ≤ H) →
          ∀ x a b c, (matrixTensor P (δ x) a b c).natAbs ≤ H ^ 3) ∧
        ∀ x y D, 0 < D →
          (Feas D (matrixTensor P (δ x)) (matrixTensor P (δ y)) ↔ δ x y ∣ D) := by
  obtain ⟨P, hP, h⟩ := ATG.quadratic_principal_spectra I
  refine ⟨P, hP, ?_⟩
  intro δ hpos hself htri
  obtain ⟨hn, hb, hs⟩ := h δ hpos hself htri
  exact ⟨hn, hb, fun x y D _ => hs x y D⟩

theorem principal_spectra_characterization (δ : V → V → ℕ)
    (hpos : ∀ x y, 0 < δ x y) :
    (∃ (i j k : Type) (fi : Fintype i) (fj : Fintype j) (fk : Fintype k)
      (X : V → i → j → k → ℤ),
      let _ := fi; let _ := fj; let _ := fk
      (∀ x, X x ≠ 0) ∧
      ∀ x y D, 0 < D → (Feas D (X x) (X y) ↔ δ x y ∣ D)) ↔
      (∀ x, δ x x = 1) ∧ (∀ x y z, δ x z ∣ δ x y * δ y z) := by
  constructor
  · rintro ⟨i, j, k, fi, fj, fk, X, _, h⟩
    let _ := fi
    let _ := fj
    let _ := fk
    constructor
    · intro x
      exact Nat.eq_one_of_dvd_one ((h x x 1 Nat.one_pos).mp (Feas.refl _))
    · intro x y z
      have hxy := (h x y (δ x y) (hpos x y)).mpr dvd_rfl
      have hyz := (h y z (δ y z) (hpos y z)).mpr dvd_rfl
      exact (h x z _ (Nat.mul_pos (hpos x y) (hpos y z))).mp
        (integer_feas_trans (hpos x y) (hpos y z) hxy hyz)
  · rintro ⟨hself, htri⟩
    obtain ⟨P, _, h⟩ := fixed_format_principal_spectra V
    obtain ⟨hn, _, hf⟩ := h δ hpos hself htri
    exact ⟨V, Copies P, Copies P, inferInstance, inferInstance, inferInstance,
      fun x => matrixTensor P (δ x), hn, hf⟩

/-- The same prescribed tensor family admits a scalar witness at *each* multiple. -/
theorem principal_direct (P : V → ℕ) (δ : V → V → ℕ)
    (ht : ∀ x y z, δ x z ∣ δ x y * δ y z) (x y : V) {D : ℕ} (hd : δ x y ∣ D) :
    ∃ A : Matrix V V ℤ,
      act A 1 1 (matrixTensor P (δ x)) =
        scaleT ((D : ℤ) ^ 3) (matrixTensor P (δ y)) := by
  apply block_direct (w := fun i => δ x i ^ 3) (v := fun i => δ y i ^ 3)
  intro i
  rw [← mul_pow]
  exact pow_dvd_pow_of_dvd ((ht x y i).trans (mul_dvd_mul_right hd _)) 3

end ATG.P12
