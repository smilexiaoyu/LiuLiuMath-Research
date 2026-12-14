/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The independently defined bilateral substitution is recognizable on its full
legal subshift.  Existence and uniqueness of every centered desubstitution
are derived from the actual physical inflation and finite clopen towers.
-/
import NativeInflationBridge
import FinitePhysicalTower
import NativeCoverRecognition

noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.Pisot79.NativeBridge

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open SymbolicDynamics.FullShift
open _root_.Pisot79.CechBridge.PhysicalTower

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}

/-- Recognition here is PaperLib's complete all-power existence-and-uniqueness
statement, not an injectivity condition restricted to substitution images. -/
theorem physical_recognizable (hv : S.Physical v) (P : S.Dilation v)
    (hP : Function.Bijective P.f) (hne : ∀ a, S.σ a ≠ []) :
    IsRecognizableSubstitution S.σ continuous_of_discreteTopology hne := by
  intro n _ z hz
  let z' : CRC.Subshift S.σ := ⟨z, (sequence_legal_iff S.σ z).mpr hz⟩
  obtain ⟨x, i, hi, he, hu⟩ := centered_desubstitution hv P hP n z'
  let x' : substSubshift S.σ continuous_of_discreteTopology :=
    ⟨x.val, (sequence_legal_iff S.σ x.val).mp x.property⟩
  refine ⟨(x', i), ⟨?_, ?_⟩, ?_⟩
  · change i < (substIter S.σ n (x.val 0)).length
    simpa only [blockWord_eq_substIter] using hi
  · funext k
    have h := congrArg (fun y : CRC.Subshift S.σ => y.val k) he
    rw [iterate_val, symbolicInflation_eq_biSubst hv P hne] at h
    change biSubst (substIter S.σ n) (substIter_ne_nil hne n) x.val
      ((i : ℤ) + k) = z k
    simpa only [add_comm] using h
  · rintro ⟨y, j⟩ ⟨hj, hy⟩
    let y' : CRC.Subshift S.σ :=
      ⟨y.val, (sequence_legal_iff S.σ y.val).mpr y.property⟩
    have hj' : j < (blockWord S.σ n (y'.val 0)).length := by
      change j < (blockWord S.σ n (y.val 0)).length
      simpa only [blockWord_eq_substIter] using hj
    have hy' : (symbolic S.σ).shift^[j] (symbolicInflation hv P n y') = z' := by
      apply Subtype.ext
      funext k
      rw [iterate_val, symbolicInflation_eq_biSubst hv P hne]
      have h := congrFun hy k
      change biSubst (substIter S.σ n) (substIter_ne_nil hne n) y.val
        ((j : ℤ) + k) = z k at h
      simpa only [add_comm] using h
    obtain ⟨hyx, hji⟩ := hu y' j hj' hy'
    apply Prod.ext
    · apply Subtype.ext
      change y.val = x.val
      exact congrArg (fun z : CRC.Subshift S.σ => z.val) hyx
    · exact hji

open _root_.Pisot79.Rule _root_.Pisot79.Native

theorem native_cover_nonempty (a : CoverLetter) : cover.σ a ≠ [] := by
  intro h
  have he := cover.lengths a
  rw [h] at he
  have hp := mul_pos cover.positive (cover.pos a)
  have hz : (0 : ℝ) = cover.ρ * cover.ℓ a := by simpa only [total] using he
  linarith

/-- The concrete twelve-letter substitution meets the exact recognizability
definition used by the invariant-measure theorem, with no extra hypothesis. -/
theorem native_cover_recognizable :
    IsRecognizableSubstitution cover.σ continuous_of_discreteTopology
      native_cover_nonempty :=
  physical_recognizable flowX_physical CoverRecognition.dilation
    CoverRecognition.dilation_bijective native_cover_nonempty

#print axioms physical_recognizable
#print axioms native_cover_recognizable

end LiuLiuMath.Pisot79.NativeBridge
