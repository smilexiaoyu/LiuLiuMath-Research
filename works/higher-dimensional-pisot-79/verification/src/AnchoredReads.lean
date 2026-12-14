/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

An anchored word map with the exact variable shift cocycle reads all source
blocks on the full bilateral sequence, including negative coordinates.
-/
import PhysicalTower

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace LiuLiuMath.Pisot79.NativeBridge

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution

variable {A : Type} {σ : A → List A} (φ : A → List A)
  (g : CRC.Subshift σ → CRC.Subshift σ)
  (hshift : ∀ x, g ((symbolic σ).shift x) =
    (symbolic σ).shift^[(φ (x.val 0)).length] (g x))

include hshift

theorem anchored_coordinate (x : CRC.Subshift σ) (k j : ℤ) :
    (g (translate x k)).val j = (g x).val (j + VMorph.cut φ x.val k) := by
  induction k using Int.induction_on generalizing j with
  | zero => rw [VFlow.translate_zero, VMorph.cut_zero, add_zero]
  | succ k ih =>
    rw [VFlow.translate_succ, hshift, iterate_val, ih, VMorph.cut_step]
    change (g x).val (j + (φ (x.val (0 + (k : ℤ)))).length +
      VMorph.cut φ x.val (k : ℤ)) = _
    simp only [zero_add]
    apply congrArg (g x).val
    omega
  | pred k ih =>
    let m : ℤ := -(k : ℤ) - 1
    let L : ℤ := (φ (x.val m)).length
    have hs := congrArg (fun z : CRC.Subshift σ => z.val (j - L))
      (hshift (translate x m))
    rw [iterate_val, ← VFlow.translate_succ,
      show m + 1 = -(k : ℤ) by dsimp [m]; omega] at hs
    change (g (translate x (-(k : ℤ)))).val (j - L) =
      (g (translate x m)).val (j - L + (φ (x.val (0 + m))).length) at hs
    simp only [zero_add] at hs
    have hL : j - L + (φ (x.val m)).length = j := by dsimp [L]; omega
    rw [hL, ih] at hs
    have hstep := VMorph.cut_step φ x.val m
    rw [show m + 1 = -(k : ℤ) by dsimp [m]; omega] at hstep
    change (g (translate x m)).val j = _
    rw [← hs]
    apply congrArg (g x).val
    dsimp [m, L] at *
    omega

theorem anchored_spells
    (hread : ∀ x, (symbolic σ).Reads (g x) (φ (x.val 0)))
    (x : CRC.Subshift σ) (k : ℤ) :
    Spells (g x).val (VMorph.cut φ x.val k) (φ (x.val k)) := by
  intro j hj
  have hr := spells_of_reads (g (translate x k)) _ (hread (translate x k))
  have hrj := hr j (by simpa only [VFlow.translate_at_zero] using hj)
  rw [zero_add, anchored_coordinate φ g hshift] at hrj
  simpa only [VFlow.translate_at_zero, add_comm] using hrj

end LiuLiuMath.Pisot79.NativeBridge

#print axioms LiuLiuMath.Pisot79.NativeBridge.anchored_spells
