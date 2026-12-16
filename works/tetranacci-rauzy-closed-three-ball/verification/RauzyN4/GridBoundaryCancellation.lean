import RauzyN4.OriginalKernelGrid
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Finite noncommutative grid cancellation. Products follow the fundamental
group convention: a later path factor is multiplied on the left. -/
noncomputable section
open Classical
namespace RauzyN4.GridBoundaryCancellation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
universe u v

def reverseProduct {G : Type u} [Group G] : {n : ℕ} → (Fin n → G) → G
  | 0, _ => 1
  | n + 1, f => f (Fin.last n) * reverseProduct (fun i => f i.castSucc)

theorem row_telescope {G : Type u} [Group G] (n : ℕ)
    (h k : Fin n → G) (v : Fin (n+1) → G)
    (hc : ∀ i, v i.succ * h i = k i * v i.castSucc) :
    v (Fin.last n) * reverseProduct h = reverseProduct k * v 0 := by
  induction n with
  | zero => simp [reverseProduct]
  | succ n ih =>
    have hsmall := ih (fun i => h i.castSucc) (fun i => k i.castSucc)
      (fun i => v i.castSucc) (fun i => hc i.castSucc)
    change v (Fin.last (n+1)) * (h (Fin.last n) * reverseProduct (fun i => h i.castSucc)) =
      (k (Fin.last n) * reverseProduct (fun i => k i.castSucc)) * v 0
    rw [← mul_assoc]
    have hlast := hc (Fin.last n)
    rw [Fin.succ_last] at hlast
    rw [hlast, mul_assoc, hsmall, ← mul_assoc]
    simp only [Fin.castSucc_zero]

/-- ALL internal edges cancel with their original orientation. No assumption
of commutativity or a sum of scalar face labels is used. -/
theorem rectangle_telescope {G : Type u} [Group G] (n m : ℕ)
    (h : Fin n → Fin (m+1) → G) (v : Fin (n+1) → Fin m → G)
    (hc : ∀ i j, v i.succ j * h i j.castSucc = h i j.succ * v i.castSucc j) :
    reverseProduct (v (Fin.last n)) * reverseProduct (fun i => h i 0) =
      reverseProduct (fun i => h i (Fin.last m)) * reverseProduct (v 0) := by
  induction m with
  | zero => simp [reverseProduct]
  | succ m ih =>
    have hsmall := ih (fun i j => h i j.castSucc) (fun i j => v i j.castSucc)
      (fun i j => hc i j.castSucc)
    simp only [Fin.castSucc_zero] at hsmall
    have hrow := row_telescope n (fun i => h i (Fin.last m).castSucc)
      (fun i => h i (Fin.last m).succ) (fun i => v i (Fin.last m))
      (fun i => hc i (Fin.last m))
    change (v (Fin.last n) (Fin.last m) * reverseProduct (fun j => v (Fin.last n) j.castSucc)) *
      reverseProduct (fun i => h i 0) =
      reverseProduct (fun i => h i (Fin.last (m+1))) *
        (v 0 (Fin.last m) * reverseProduct (fun j => v 0 j.castSucc))
    rw [mul_assoc, hsmall, ← mul_assoc, hrow, mul_assoc]
    rfl

theorem map_reverseProduct {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) {n : ℕ} (g : Fin n → G) :
    f (reverseProduct g) = reverseProduct (fun i => f (g i)) := by
  induction n with
  | zero => exact map_one f
  | succ n ih => simp only [reverseProduct, map_mul, ih]

/-- Exact normal-subgroup version; the quotient is used only to prove the
finite identity, and the conclusion is back in the original group. -/
theorem rectangle_mem_normal {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (n m : ℕ) (h : Fin n → Fin (m+1) → G) (v : Fin (n+1) → Fin m → G)
    (hc : ∀ i j, (v i.succ j * h i j.castSucc) /
      (h i j.succ * v i.castSucc j) ∈ N) :
    (reverseProduct (v (Fin.last n)) * reverseProduct (fun i => h i 0)) /
      (reverseProduct (fun i => h i (Fin.last m)) * reverseProduct (v 0)) ∈ N := by
  apply QuotientGroup.eq_iff_div_mem.mp
  have he := rectangle_telescope n m
    (fun i j => QuotientGroup.mk' N (h i j))
    (fun i j => QuotientGroup.mk' N (v i j))
    (fun i j => QuotientGroup.eq_iff_div_mem.mpr (hc i j))
  change (QuotientGroup.mk' N)
    (reverseProduct (v (Fin.last n)) * reverseProduct (fun i => h i 0)) =
    (QuotientGroup.mk' N)
      (reverseProduct (fun i => h i (Fin.last m)) * reverseProduct (v 0))
  simpa only [map_mul, map_reverseProduct] using he

/-- In particular the subgroup may be the commutator of the SAME kernel.
Normality follows from characteristicity inside that actual normal kernel. -/
theorem rectangle_mem_kernel_commutator {G : Type u} [Group G]
    (K : Subgroup G) [K.Normal] (n m : ℕ)
    (h : Fin n → Fin (m+1) → G) (v : Fin (n+1) → Fin m → G)
    (hc : ∀ i j, (v i.succ j * h i j.castSucc) /
      (h i j.succ * v i.castSucc j) ∈ (commutator K).map K.subtype) :
    (reverseProduct (v (Fin.last n)) * reverseProduct (fun i => h i 0)) /
      (reverseProduct (fun i => h i (Fin.last m)) * reverseProduct (v 0)) ∈
        (commutator K).map K.subtype :=
  rectangle_mem_normal ((commutator K).map K.subtype) n m h v hc

end RauzyN4.GridBoundaryCancellation
