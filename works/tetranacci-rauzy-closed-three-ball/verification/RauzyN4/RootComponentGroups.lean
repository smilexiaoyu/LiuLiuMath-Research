import RauzyN4.RootComponentGeometry

/-! A based loop in the whole complex remains in the SAME actual
connected component as its basepoint.  The original loop is lifted
pointwise, so the induced map is the literal component inclusion. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RootComponentGroups

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def inclusion (K : Geometry.SimplicialComplex ℝ E)
    (a : ConnectedComponents K.space) :
    C((connectedComponentComplex K a).space, K.space) :=
  ContinuousMap.inclusion (ActualCoreComponents.component_subset K a)

/-- No connectedness of the whole complex is assumed. -/
theorem inclusion_surjective (K : Geometry.SimplicialComplex ℝ E)
    (a : ConnectedComponents K.space)
    (b : (connectedComponentComplex K a).space) :
    Function.Surjective (FundamentalGroup.map (inclusion K a) b) := by
  intro g
  induction g using Path.Homotopic.Quotient.ind with
  | mk q =>
    let qE : Path b.val b.val := q.map continuous_subtype_val
    have hq : Set.range qE ⊆ (connectedComponentComplex K a).space :=
      MixedCoreDiskGeometry.connected_subset_component_of_meets K a
        (isConnected_range qE.continuous)
        (by rintro y ⟨t, rfl⟩; exact (q t).property)
        ⟨b.val, ⟨0, qE.source⟩, b.property⟩
    let q' : Path b b := {
      toFun := fun t => ⟨(q t).val, hq ⟨t, rfl⟩⟩
      continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
      source' := Subtype.ext qE.source
      target' := Subtype.ext qE.target
    }
    refine ⟨Path.Homotopic.Quotient.mk q', ?_⟩
    change Path.Homotopic.Quotient.mk
      (q'.map (continuous_inclusion (ActualCoreComponents.component_subset K a))) =
        Path.Homotopic.Quotient.mk q
    congr 1

end RauzyN4.RootComponentGroups
