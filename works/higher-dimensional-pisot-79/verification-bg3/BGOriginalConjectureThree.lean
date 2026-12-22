import BGOriginalGeometryHypotheses
import BGOrdinaryEssentialCoordinates
noncomputable section
open LiuLiuMath.CRC.Suspension Pisot79.CechBridge Pisot79.BGNativeCore
open Pisot79BG.PhysicalIntegral Pisot79BG.PhysicalOrdinary Pisot79BG.PhysicalConjugacy
open Pisot79BG.OriginalOrdinaryTarget MeasureTheory
namespace Pisot79BG.BargeGambaudo3
local instance : MeasurableSpace Omega := borel Omega
/-- The target is whole-fibre cardinality, not injectivity on an arbitrarily
chosen full-measure subset. The pointwise result applies to every continuous
realization obeying the original transpose relation, in particular to G' of
Barge--Gambaudo Theorem 2. This makes no separate assertion of that theorem. -/
structure OriginalCounterexample : Prop where
  geometry : GeometricHypotheses.Admissible
  ordinary_rank : Nonempty (O ≃ₗ[ℤ] (Fin 4→ℤ))
  full_hyperbolic : ∀R:Submodule ℤ O,IsGreatest {S:Submodule ℤ O | Qualifies R S} ⊤
  existence : ∀b:B,∃g:Omega→Fin 4→Circle,Continuous g ∧
    (∀x,g (inflate x)=transpose b (g x)) ∧
    ∀j,∃f:C(Omega,Circle),(∀x,f x=g x j) ∧ J (classMap Omega f)=b j
  fibres : ∀b:B,∀g:Omega→Fin 4→Circle,Continuous g→(∀x,g (inflate x)=transpose b (g x))→
    ∀x:Omega,∃y z:Omega,y≠x ∧ z≠x ∧ z≠y ∧ g y=g x ∧ g z=g x
  fails : ∀b:B,∀μ:Measure Omega,[IsProbabilityMeasure μ]→
    ¬∃g:Omega→Fin 4→Circle,Continuous g ∧ (∀x,g (inflate x)=transpose b (g x)) ∧
    (∀ᵐ x ∂μ,∀y:Omega,g y=g x→y=x)
theorem original_BG3_counterexample : OriginalCounterexample := by
  exact ⟨GeometricHypotheses.admissible,⟨rankFour⟩,original_largest_is_full,original_essential,
    all_BG2_maps_have_three,fun b μ _=>(counterexample ⊤ b μ).2⟩
end Pisot79BG.BargeGambaudo3
#print axioms Pisot79BG.BargeGambaudo3.original_BG3_counterexample
