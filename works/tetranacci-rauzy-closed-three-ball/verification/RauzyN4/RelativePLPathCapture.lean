import RauzyN4.RetainedPLPaths

/-! A path already captured by a prescribed finite PL carrier can be
PL-approximated there, keeping its original endpoints and its homotopy
class in the original ambient subtype. The ambient need not be open. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativePLPathCapture
open MixedCoreGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U W : Set E}

theorem approximate (A : MultiCoreIn W) (hA : A.carrier = W) (hWU : W ⊆ U)
    {x y : U} (p : Path x y) (hpW : FinitePathCarrier.trace p ⊆ W) :
    ∃ q : Path x y, IsPLPath q ∧ p.Homotopic q ∧ FinitePathCarrier.trace q ⊆ W := by
  have hx : x.val ∈ W := hpW ⟨0, congrArg Subtype.val p.source⟩
  have hy : y.val ∈ W := hpW ⟨1, congrArg Subtype.val p.target⟩
  let pw : Path (⟨x.val, hx⟩ : W) ⟨y.val, hy⟩ := {
    toFun := fun t => ⟨(p t).val, hpW ⟨t, rfl⟩⟩
    continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun z : U => z.val) p.source)
    target' := Subtype.ext (congrArg (fun z : U => z.val) p.target)
  }
  obtain ⟨qw, hqPL, hhom⟩ := RetainedPLPaths.pl_approximation_in_same_carrier A hA pw
  let j : C(W, U) := ContinuousMap.inclusion hWU
  let q : Path x y := qw.map j.continuous
  have hpmap : pw.map j.continuous = p := by
    ext t
    rfl
  refine ⟨q, ?_, ?_, ?_⟩
  · change IsPiecewiseAffineOn (fun t : ℝ => ((q.extend t : U) : E)) (Icc 0 1)
    change IsPiecewiseAffineOn (fun t : ℝ => ((qw.extend t : W) : E)) (Icc 0 1) at hqPL
    apply hqPL.congr
    intro t ht
    change (q.extend t).val = (qw.extend t).val
    rw [Path.extend_apply _ ht, Path.extend_apply _ ht]
    rfl
  · have hh := hhom.map j
    rw [hpmap] at hh
    exact hh
  · rintro z ⟨t, rfl⟩
    exact (qw t).property

end RauzyN4.RelativePLPathCapture
