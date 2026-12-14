import LiuLiuMath.CRC.EndpointGap
import Mathlib.RingTheory.Norm.Transitivity

/-! # Arithmetic of passing to a positive power
Simplicity for the powered substitution recovers the *original* expansion
as a ratio of lengths in the powered field. This uses no Pisot hypothesis.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open IntermediateField Polynomial
namespace Tiles
variable {L T A : Type*} [AddCommGroup L] [AddAction L T] (S : Tiles L T A)

theorem primitive_power (h : Primitive S.σ) {n : ℕ} (hn : 0 < n) :
    Primitive (S.block n).σ := by
  have e (m : ℕ) (a : A) :
      blockWord (blockWord S.σ n) m a = blockWord S.σ (n*m) a := by
    induction m generalizing a with
    | zero => simp [blockWord]
    | succ m ih =>
      rw [Nat.mul_succ,Nat.add_comm (n*m) n,block_add S.σ n (n*m)]
      change (blockWord S.σ n a).flatMap (blockWord (blockWord S.σ n) m) = _
      rw [funext ih]
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun i j => ?_⟩
  have le : k ≤ n*k := Nat.le_mul_of_pos_left k hn
  change j ∈ blockWord (blockWord S.σ n) k i
  rw [e,← Nat.sub_add_cancel le,block_add]
  obtain ⟨a,w,he⟩ := List.exists_cons_of_ne_nil (S.nonempty_block (n*k-k) i)
  exact List.mem_flatMap.mpr ⟨a,by rw [he];simp,hk a j⟩

variable [Finite A]
theorem power_field (h : Primitive S.σ) {n : ℕ} (hn : 0 < n) :
    ℚ⟮S.ρ⟯ = ℚ⟮S.ρ^n⟯ := by
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    have mem := (S.block n).normalized_length_mem (S.primitive_power h hn) (S.B S.D.unit)
    change S.D.len (S.B S.D.unit) / S.D.len S.D.unit ∈ ℚ⟮S.ρ^n⟯ at mem
    rwa [S.scale,mul_div_cancel_right₀ _ S.D.pos.ne'] at mem
  · exact adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ S.ρ) n)
end Tiles

namespace Expansion
variable {r : ℝ}

lemma degree (hr : IsIntegral ℤ r) :
    (minpoly ℤ r).natDegree = Module.finrank ℚ ℚ⟮r⟯ := by
  have hi : IsIntegral ℚ r := hr.tower_top
  rw [adjoin.finrank hi,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hr,
    natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)]

lemma gen_minpoly (r : ℝ) :
    minpoly ℚ (AdjoinSimple.gen ℚ r) = minpoly ℚ r :=
  (minpoly.algHom_eq (ℚ⟮r⟯).val (ℚ⟮r⟯).val.injective (AdjoinSimple.gen ℚ r)).symm

lemma absolute (hr : IsIntegral ℤ r) :
    (absNorm r : ℚ) = |Algebra.norm ℚ (AdjoinSimple.gen ℚ r)| := by
  have hi : IsIntegral ℚ r := hr.tower_top
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hi)
  rw [adjoin.powerBasis_gen,gen_minpoly,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hr,
    coeff_map] at h
  rw [h,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,absNorm,Nat.cast_natAbs,Int.cast_abs]
  rfl

lemma norm_power (hr : IsIntegral ℤ r) {n : ℕ} (h : ℚ⟮r⟯ = ℚ⟮r^n⟯) :
    absNorm (r^n) = absNorm r ^ n := by
  apply Nat.cast_injective (R := ℚ)
  have he : equivOfEq h ((AdjoinSimple.gen ℚ r)^n) = AdjoinSimple.gen ℚ (r^n) := rfl
  rw [Nat.cast_pow,absolute (hr.pow n),absolute hr,← he,Algebra.norm_eq_of_algEquiv,map_pow,abs_pow]

lemma conjugates_power (hr : IsIntegral ℤ r) {n : ℕ} (hn : 0 < n)
    (h : ℚ⟮r⟯ = ℚ⟮r^n⟯)
    (small : ∀ z : ℂ, aeval z (minpoly ℤ r) = 0 → z ≠ (r : ℂ) → ‖z‖ < 1) :
    ∀ z : ℂ, aeval z (minpoly ℤ (r^n)) = 0 → z ≠ ((r^n : ℝ) : ℂ) → ‖z‖ < 1 := by
  intro z hz hne
  have hi : IsIntegral ℚ (r^n) := (hr.pow n).tower_top
  let P := adjoin.powerBasis hi
  have root : aeval z (minpoly ℚ P.gen) = 0 := by
    unfold P
    rw [adjoin.powerBasis_gen,gen_minpoly,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hr.pow n),
      aeval_map_algebraMap]
    exact hz
  let φ := (P.lift z root).comp (equivOfEq h).toAlgHom
  have he : φ (AdjoinSimple.gen ℚ r)^n = z := by
    rw [← map_pow]
    exact P.lift_gen z root
  have ne : φ (AdjoinSimple.gen ℚ r) ≠ (r : ℂ) := by
    intro eq
    apply hne
    rw [← he,eq,Complex.ofReal_pow]
  have hs := small _ (Tiles.embedding_is_root r φ.toRingHom) ne
  rw [← he,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hs hn.ne'
end Expansion
end LiuLiuMath.CRC
