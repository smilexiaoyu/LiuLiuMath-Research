import RauzyN4.FrozenRelativeTwoSidedGoal

/-! Separation traps the actual connected disk away from the early surface.
The stronger protected map comes from the SAME closed side, so it survives
both shrinking and enlargement. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeClosedSideBarrier
open MixedCoreGoal RelativeInnerCoreGoal RelativeBoundaryProtection RelativeClosedSideGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V U S:Set E}

theorem connected_trapped (h:ClosedSide V U S){D:Set E}
    (hc:IsConnected D)(hDV:D⊆V)(hd:Disjoint D S)(hm:(D∩U).Nonempty) : D⊆U∩Sᶜ := by
  have hcov:D⊆(U∩Sᶜ)∪(V∩Uᶜ):=by
    intro x hx
    by_cases hu:x∈U
    · exact Or.inl ⟨hu,disjoint_left.mp hd hx⟩
    · exact Or.inr ⟨hDV hx,hu⟩
  have hdis:Disjoint (U∩Sᶜ) (V∩Uᶜ):=disjoint_left.mpr (fun _ a b=>b.2 a.1)
  rcases hc.isPreconnected.subset_or_subset h.inner_open h.outer_open hdis hcov with h1|h2
  · exact h1
  · obtain ⟨x,hx,hu⟩:=hm
    exact ((h2 hx).2 hu).elim

theorem protected_of_boundary (h:ClosedSide V U S)(C:MultiCoreIn U)
    (j:ConnectedComponents (boundaryComplex 3 C.complex).space)
    (hj:(connectedComponentComplex (boundaryComplex 3 C.complex) j).space=S) : Protected S C := by
  refine ⟨j,hj,?_⟩
  let hjC:(connectedComponentComplex (boundaryComplex 3 C.complex) j).space⊆C.carrier:=
    (ActualCoreComponents.component_subset _ j).trans (boundaryComplex_space_subset 3 C.complex)
  apply inclusion_injective_restrict hjC C.inside
  exact inclusion_injective_same_source hj.symm h.root_inside (hjC.trans C.inside) h.root_injective

theorem protected_of_germ (h:ClosedSide V U S)(C T:MultiCoreIn U)
    (hdim:Module.finrank ℝ E=3)(hP:Protected S C)
    (W:Set E)(hW:IsOpen W)(hSW:S⊆W)(hg:T.carrier∩W=C.carrier∩W) : Protected S T := by
  obtain ⟨j,hj,_⟩:=hP
  obtain ⟨k,hk⟩:=boundary_component_retained C T hdim j W hW (hj.subset.trans hSW) hg
  exact protected_of_boundary h T k (hk.trans hj)

theorem root_outer_injective (h:ClosedSide V U S)(C:MultiCoreIn U)
    (hdim:Module.finrank ℝ E=3)(j:ConnectedComponents (boundaryComplex 3 C.complex).space)
    (hj:(connectedComponentComplex (boundaryComplex 3 C.complex) j).space=S)
    (b:(connectedComponentComplex (boundaryComplex 3 C.complex) j).space) :
    Function.Injective (FundamentalGroup.map
      (ExteriorBoundaryInjectivity.boundaryComponentExteriorInclusion C.complex C.manifold hdim U C.inside j) b) := by
  let hb:=ExteriorBoundaryInjectivity.boundaryComponent_subset_exterior C.complex C.manifold hdim U C.inside j
  apply inclusion_injective_restrict hb (sdiff_subset : U∩(interior C.carrier)ᶜ⊆U)
  exact inclusion_injective_same_source hj.symm h.root_inside (hb.trans sdiff_subset) h.root_injective

end RauzyN4.RelativeClosedSideBarrier
