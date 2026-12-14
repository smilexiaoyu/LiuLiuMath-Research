/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The closed-strip physical suspension and the full-line positive-roof quotient
are homeomorphic, and the homeomorphism preserves the original real time.
No time change and no discrete-time replacement is made.
-/
import LiuLiuMath.CRC.VFlow
import PaperLib.Dynamics.Flow.RoofSuspension.Basic

noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.Pisot79.NativeRoof

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open Set Dynamics

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  (S : RealSubstitution A)

def shiftHomeomorph : CRC.Subshift S.σ ≃ₜ CRC.Subshift S.σ where
  toFun := (symbolic S.σ).shift
  invFun x := translate x (-1)
  left_inv x := by
    apply Subtype.ext
    funext j
    change x.val (j + -1 + 1) = x.val j
    apply congrArg x.val
    omega
  right_inv x := by
    apply Subtype.ext
    funext j
    change x.val (j + 1 + -1) = x.val j
    apply congrArg x.val
    omega
  continuous_toFun := continuous_shift S.σ
  continuous_invFun := VFlow.continuous_translate (-1)

def roof : CRC.Subshift S.σ → ℝ := fun x => S.ℓ (x.val 0)

theorem continuous_roof : Continuous (roof S) :=
  (continuous_of_discreteTopology (f := S.ℓ)).comp (coord 0)

theorem roof_pos (x : CRC.Subshift S.σ) : 0 < roof S x := S.pos _

theorem shiftHomeomorph_zpow (n : ℤ) (x : CRC.Subshift S.σ) :
    (shiftHomeomorph S ^ n) x = translate x n := by
  induction n using Int.induction_on generalizing x with
  | zero => simp only [zpow_zero, Homeomorph.one_apply, VFlow.translate_zero]
  | succ n ih =>
    rw [zpow_add, zpow_one, Homeomorph.mul_apply, ih]
    apply Subtype.ext
    funext j
    change x.val (j + (n : ℤ) + 1) = x.val (j + ((n : ℤ) + 1))
    rw [add_assoc]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Homeomorph.mul_apply, ih]
    apply Subtype.ext
    funext j
    change x.val (j + -(n : ℤ) + -1) = x.val (j + (-(n : ℤ) + -1))
    rw [add_assoc]

theorem cut_eq_roofCocycle (x : CRC.Subshift S.σ) (n : ℤ) :
    VFlow.cut S x n = roofCocycle (shiftHomeomorph S) (roof S) n x := by
  induction n using Int.induction_on with
  | zero => rw [VFlow.cut_zero, roofCocycle_zero]
  | succ n ih =>
    rw [VFlow.cut_succ, roofCocycle_add_one, ih, shiftHomeomorph_zpow]
    simp only [roof, VFlow.translate_at_zero]
  | pred n ih =>
    have h1 := VFlow.cut_succ S x (-(n : ℤ) - 1)
    have h2 := roofCocycle_add_one (shiftHomeomorph S) (roof S) (-(n : ℤ) - 1) x
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega, ih] at h1
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega,
      shiftHomeomorph_zpow] at h2
    change _ = _ + S.ℓ (x.val (0 + (-(n : ℤ) - 1))) at h2
    simp only [zero_add] at h2
    linarith

abbrev RoofSpace := RoofSuspensionSpace (shiftHomeomorph S) (roof S)

def toRoof : S.hull → RoofSpace S :=
  Quot.lift (fun p : Strip S.physicalRoof =>
    roofSuspensionMk (shiftHomeomorph S) (roof S) p.val.1 p.val.2) (by
      rintro _ _ ⟨x⟩
      change roofSuspensionMk _ _ x (1 * S.ℓ (x.val 0)) =
        roofSuspensionMk _ _ ((symbolic S.σ).shift x)
          (0 * S.ℓ (((symbolic S.σ).shift x).val 0))
      apply roofSuspensionMk_eq_iff.mpr
      refine ⟨1, ?_, ?_⟩
      · rw [zpow_one]
        rfl
      · rw [roofCocycle_one]
        simp only [one_mul, zero_mul, roof, sub_self])

theorem continuous_toRoof : Continuous (toRoof S) := by
  apply continuous_quot_lift
  exact (continuous_roofSuspensionMk _ _).comp continuous_subtype_val

def fromRoof : RoofSpace S → S.hull :=
  Quotient.lift (fun p : CRC.Subshift S.σ × ℝ => VFlow.line S p.1 p.2) (by
    rintro p q ⟨k, hk1, hk2⟩
    rw [hk1, hk2, shiftHomeomorph_zpow, ← cut_eq_roofCocycle]
    rw [← VFlow.line_cut_add, add_sub_cancel])

theorem continuous_fromRoof : Continuous (fromRoof S) := by
  apply continuous_quot_lift
  exact VFlow.continuous_line S

theorem toRoof_line (x : CRC.Subshift S.σ) (u : ℝ) :
    toRoof S (VFlow.line S x u) =
      roofSuspensionMk (shiftHomeomorph S) (roof S) x u := by
  obtain ⟨n, hn1, hn2⟩ := VFlow.exists_cell S x u
  rw [VFlow.line_cell S x u n ⟨hn1, hn2.le⟩]
  change roofSuspensionMk _ _ (translate x n) (u - VFlow.cut S x n) = _
  rw [cut_eq_roofCocycle, ← shiftHomeomorph_zpow]
  exact roofSuspensionMk_sub_roofCocycle _ _ _ _ _

def physicalHomeomorph : S.hull ≃ₜ RoofSpace S where
  toFun := toRoof S
  invFun := fromRoof S
  left_inv x := by
    induction x using Quot.inductionOn with
    | _ p => exact VFlow.line_strip S p
  right_inv x := by
    induction x using Quotient.inductionOn with
    | _ p => exact toRoof_line S p.1 p.2
  continuous_toFun := continuous_toRoof S
  continuous_invFun := continuous_fromRoof S

/-- The homeomorphism intertwines actual unit-speed translation at every real
time, including all endpoints of strips. -/
theorem physicalHomeomorph_flow (t : ℝ) (x : S.hull) :
    physicalHomeomorph S (VFlow.flow S t x) =
      roofSuspensionFlow (shiftHomeomorph S) (roof S) (continuous_roof S) t
        (physicalHomeomorph S x) := by
  induction x using Quot.inductionOn with
  | _ p =>
    change toRoof S (VFlow.line S p.val.1 (p.val.2 + t)) =
      roofSuspensionMk _ _ p.val.1 (p.val.2 + t)
    exact toRoof_line S p.val.1 (p.val.2 + t)

#print axioms physicalHomeomorph
#print axioms physicalHomeomorph_flow

end LiuLiuMath.Pisot79.NativeRoof
