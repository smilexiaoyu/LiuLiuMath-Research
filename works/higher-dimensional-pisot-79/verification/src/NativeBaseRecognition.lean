/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Recognizability of the uncoloured Fibonacci-power base, on its original
physical legal hull. All expansion, properness and aperiodicity inputs are
proved for the explicit substitution.
-/
import NativeModels
import NativeRecognizability

noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.Pisot79.BaseRecognition

open _root_.Pisot79.Rule _root_.Pisot79.Rule.Letter _root_.Pisot79.Native
open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution

local instance : Nonempty Letter := ⟨A⟩

theorem expansion_gt_seventeen : 17 < expansion := by
  have hs : (2 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg (5 : ℝ), sqrt_five_square]
  dsimp [expansion]
  linarith

theorem expansion_lt_eighteen : expansion < 18 := by
  have h := conjugateExpansion_positive
  dsimp [expansion, conjugateExpansion] at *
  linarith

theorem expansion_not_integer (z : ℤ) : expansion ≠ (z : ℝ) := by
  intro hz
  have hl := expansion_gt_seventeen
  have hu := expansion_lt_eighteen
  rw [hz] at hl hu
  have hl' : (17 : ℤ) < z := by exact_mod_cast hl
  have hu' : z < (18 : ℤ) := by exact_mod_cast hu
  omega

theorem base_proper : ProperEnds base.σ := by
  refine ⟨B, A, ?_⟩
  intro i
  constructor
  · refine ⟨(_root_.Pisot79.Rule.word i).drop 1, ?_⟩
    cases i <;> rfl
  · refine ⟨(_root_.Pisot79.Rule.word i).dropLast, ?_⟩
    cases i <;> rfl

theorem base_positive (i j : Letter) : j ∈ base.σ i := by
  cases i <;> cases j <;> decide

theorem atlas : base.Atlas flowY :=
  Recognizability.physicalAtlas flowY_physical expansion_gt_one base_primitive

def dilation : base.Dilation flowY :=
  (Recognizability.exists_physical_dilation flowY_physical).some

theorem dilation_bijective : Function.Bijective dilation.f :=
  Recognizability.dilation_bijective dilation atlas expansion_gt_one
    base_proper base_positive expansion_not_integer

/-- Every substitution level is a homeomorphism of the actual physical base. -/
def inflation (n : ℕ) : Y ≃ₜ Y := by
  let e := Equiv.ofBijective (dilation.f^[n]) (dilation_bijective.iterate n)
  have h : Continuous e := dilation.cont.iterate n
  exact Continuous.homeoOfEquivCompactToT2 h

@[simp] theorem inflation_apply (n : ℕ) (x : Y) :
    inflation n x = dilation.f^[n] x := rfl

theorem inflation_scale (n : ℕ) (t : ℝ) (x : Y) :
    inflation n (flowY t x) = flowY (expansion ^ n * t) (inflation n x) :=
  dilation.iter_scale n t x

theorem inflation_read (n : ℕ) {x : Y} {t : ℝ} {a : Letter}
    (h : base.At flowY x t a) :
    base.Reads (base.At flowY) (inflation n x)
      (expansion ^ n * t) (blockWord base.σ n a) :=
  dilation.iter_read n h

theorem no_global_period : ∀ p : ℝ, 0 < p → ¬ (∀ x, flowY p x = x) :=
  Recognizability.no_global_period dilation atlas expansion_not_integer

#print axioms dilation_bijective
#print axioms inflation
#print axioms inflation_scale
#print axioms inflation_read
#print axioms no_global_period

end LiuLiuMath.Pisot79.BaseRecognition
