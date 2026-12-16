import RauzyN4.OriginalCompactLayer

/-! Literal boundary inclusions and exact gluing of original compact layers.
Only the earlier boundary's exterior incompressibility is consumed; inner
incompressibility of the later boundary is deliberately NOT asserted. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalLayerMaps
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion OriginalIncompressibleEndSurfaces
open OriginalRegionLayerGeometry OriginalCompactLayer
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

def earlierInclusion (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) : C(surface C i,carrier C D i) :=
  ContinuousMap.inclusion (earlier_surface_subset C D hCD i)
def laterInclusion (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) : C(surface D i,carrier C D i) :=
  ContinuousMap.inclusion (later_surface_subset C D hCD i)
def layerToBranch (C D:EndSurfaceCore O hO p) (i:Index O) :
    C(carrier C D i,closedEndBranch C i) := ContinuousMap.inclusion (carrier_in_earlier_branch C D i)

theorem earlier_original_map_triangle (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) (x:surface C i) :
    (FundamentalGroup.map (layerToBranch C D i) (earlierInclusion C D hCD i x)).comp
      (FundamentalGroup.map (earlierInclusion C D hCD i) x)=
      FundamentalGroup.map (surfaceToBranch C i) x := by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk q=>rfl

/-- Original basepoint and original inclusion; no replaced abstract group. -/
theorem earlier_inclusion_pi1_injective (C D:EndSurfaceCore O hO p) (hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) (x:surface C i) :
    Function.Injective (FundamentalGroup.map (earlierInclusion C D hCD i) x) := by
  intro a b hab
  apply selected_original_branch_pi1_injective C hp i x
  rw [←earlier_original_map_triangle C D hCD i x]
  exact congrArg (FundamentalGroup.map (layerToBranch C D i) (earlierInclusion C D hCD i x)) hab

/-- An arbitrary intermediate original core subdivides the same literal
layer, and the intersection is the entire SAME intermediate surface. -/
theorem three_core_layer_union (C D E:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (hDE:D.carrier⊆interior E.carrier) (i:Index O) :
    carrier C E i=carrier C D i∪carrier D E i :=
  NestedRegionLayer.layer_union _ _ _ (later_ambient_closure_inside D E hDE i)
    (later_ambient_closure_inside C D hCD i)

theorem three_core_layer_intersection (C D E:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (hDE:D.carrier⊆interior E.carrier) (i:Index O) :
    carrier C D i∩carrier D E i=surface D i := by
  change NestedRegionLayer.layer _ _∩NestedRegionLayer.layer _ _=_
  rw [NestedRegionLayer.layer_inter _ _ _ (regionOf_open D i)
    (later_ambient_closure_inside D E hDE i) (later_ambient_closure_inside C D hCD i),
    surface_ambient_region_frontier]

/-- Exact local side germs: near the earlier rim the layer is its closed
OUTER side, near the later rim it is that surface's closed INNER side. -/
theorem boundary_side_germs (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    ∃U V:Set SphereThree,IsOpen U ∧ IsOpen V ∧ surface C i⊆U ∧ surface D i⊆V ∧
      (carrier C D i∩U=closure (regionOf C i)∩U) ∧
      (carrier C D i∩V=(regionOf D i)ᶜ∩V) := by
  refine ⟨(closure (regionOf D i))ᶜ,regionOf C i,isClosed_closure.isOpen_compl,regionOf_open C i,?_,?_,?_,?_⟩
  · intro x hx hc
    have hfr:(x∈frontier (regionOf C i)):=(surface_ambient_region_frontier C i).symm.subset hx
    exact hfr.2 ((regionOf_open C i).interior_eq.symm ▸ later_ambient_closure_inside C D hCD i hc)
  · exact (OriginalSelectedEndNesting.later_surface_in_same_original_tail C D hCD i).trans inter_subset_left
  · ext x
    constructor
    · rintro ⟨h,hc⟩;exact ⟨h.1,hc⟩
    · rintro ⟨h,hc⟩;exact ⟨⟨h,fun hb=>hc (subset_closure hb)⟩,hc⟩
  · ext x
    constructor
    · rintro ⟨h,ha⟩;exact ⟨h.2,ha⟩
    · rintro ⟨h,ha⟩;exact ⟨⟨subset_closure ha,h⟩,ha⟩

end RauzyN4.OriginalLayerMaps
