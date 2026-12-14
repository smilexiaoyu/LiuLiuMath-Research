/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The anchored physical symbolic inflation is precisely the independently
defined bilateral concatenation in PaperLib.  The proof reads every block
at every positive or negative parent coordinate, not only the origin block.
-/
import NativeShiftBridge
import AnchoredReads

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace LiuLiuMath.Pisot79.NativeBridge

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open SymbolicDynamics.FullShift
open Pisot79.CechBridge.PhysicalTower

theorem biSubst_rule_congr {A : Type*} {φ ψ : A → List A}
    (heq : φ = ψ) (hφ : ∀ a, φ a ≠ []) (hψ : ∀ a, ψ a ≠ []) (x : ℤ → A) :
    biSubst φ hφ x = biSubst ψ hψ x := by
  subst ψ
  rfl

section Concatenation

variable {A : Type} {σ : A → List A} (φ : A → List A)
  (g : CRC.Subshift σ → CRC.Subshift σ)
  (hread : ∀ x, (symbolic σ).Reads (g x) (φ (x.val 0)))
  (hshift : ∀ x, g ((symbolic σ).shift x) =
    (symbolic σ).shift^[(φ (x.val 0)).length] (g x))

theorem nativeCut_eq_substBlockStart (x : ℤ → A) (k : ℤ) :
    VMorph.cut φ x k = substBlockStart φ x k := by
  induction k using Int.induction_on with
  | zero => rw [VMorph.cut_zero, substBlockStart_zero]
  | succ k ih => rw [VMorph.cut_step, substBlockStart_add_one, ih]
  | pred k ih =>
    have hn := VMorph.cut_step φ x (-(k : ℤ) - 1)
    have hp := substBlockStart_add_one φ x (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega, ih] at hn
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hp
    omega

include hread hshift in
theorem anchored_equals_biSubst (hne : ∀ a, φ a ≠ []) (x : CRC.Subshift σ) :
    (g x).val = biSubst φ hne x.val := by
  funext m
  obtain ⟨k,j,hj,rfl⟩ := VMorph.locate
    (fun a => List.length_pos_of_ne_nil (hne a)) x.val m
  have hreadj := anchored_spells φ g hshift hread x k j hj
  rw [hreadj, nativeCut_eq_substBlockStart]
  exact (biSubst_substBlockStart_add φ hne x.val k hj).symm

end Concatenation

section Physical

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}
  (hv : S.Physical v) (P : S.Dilation v)

theorem symbolicInflation_eq_biSubst (hσ : ∀ a, S.σ a ≠ [])
    (n : ℕ) (x : CRC.Subshift S.σ) :
    (symbolicInflation hv P n x).val =
      biSubst (substIter S.σ n) (substIter_ne_nil hσ n) x.val := by
  have h := anchored_equals_biSubst (blockWord S.σ n)
    (symbolicInflation hv P n) (symbolicInflation_reads hv P n)
    (symbolicInflation_shift hv P n) (block_nonempty n) x
  have hf : blockWord S.σ n = substIter S.σ n :=
    funext (blockWord_eq_substIter S.σ n)
  exact h.trans (biSubst_rule_congr hf (block_nonempty n) (substIter_ne_nil hσ n) x.val)

end Physical

end LiuLiuMath.Pisot79.NativeBridge

#print axioms LiuLiuMath.Pisot79.NativeBridge.anchored_equals_biSubst
#print axioms LiuLiuMath.Pisot79.NativeBridge.symbolicInflation_eq_biSubst
