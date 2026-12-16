import RauzyN4.OriginalEndSurfaceGeometry

/-! The newly produced actual closed surfaces move outward in the SAME
original end branch. All statements concern literal subsets, not labels
transported through abstract group or surface identifications. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalSelectedEndNesting
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFiniteTails OriginalSurfaceCoreExhaustion
open OriginalIncompressibleEndSurfaces
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

theorem later_surface_in_same_original_tail (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    surface D i⊆tail O C.carrier i := by
  letI:=actualComplementFinite O hO
  have hr:OriginalFiniteTails.region O D.carrier i⊆OriginalFiniteTails.region O C.carrier i:=
    OriginalEndResolution.region_antitone O (hCD.trans interior_subset) i
  intro x hx
  have hcl:x∈closure (OriginalFiniteTails.region O C.carrier i):=
    closure_mono hr (frontier_subset_closure ((surface_ambient_region_frontier D i).symm.subset hx))
  have hxc:x∈C.carrierᶜ:=fun hc=>(surface_subset_frontier D i hx).2 (hCD hc)
  have hregion:x∈OriginalFiniteTails.region O C.carrier i:=
    OriginalUnfilledTails.component_closed_inside_domain C.carrierᶜ
      (representative_outside_core O C.carrier C.inside i) hxc hcl
  exact ⟨hregion,D.inside (surface_subset_core D i hx)⟩

theorem later_closed_branch_in_same_original_tail (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    closedEndBranch D i⊆tail O C.carrier i := by
  intro x hx
  rcases hx with hs|ht
  · exact later_surface_in_same_original_tail C D hCD i hs
  · exact OriginalEndResolution.tail_antitone O (hCD.trans interior_subset) i ht

theorem original_closed_branch_antitone (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆D.carrier) (i:Index O) : closedEndBranch D i⊆closedEndBranch C i := by
  rw [closedEndBranch_eq_original_relative_closure,closedEndBranch_eq_original_relative_closure]
  exact inter_subset_inter_left O (closure_mono (OriginalEndResolution.region_antitone O hCD i))

theorem surface_eventually_disjoint_from_every_original_compact
    (O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) (hp:p∉O)
    (K:Set SphereThree) (hK:IsCompact K) (hKO:K⊆O) :
    ∃m:ℕ,∀n:ℕ,m≤n → ∀i:Index O,Disjoint K (surface (sequence O hO p hp n) i) := by
  obtain ⟨m,hm⟩:=sequence_compact_cofinal O hO p hp K hK hKO
  refine ⟨m,?_⟩
  intro n hmn i
  apply disjoint_left.mpr
  intro x hxK hxs
  exact (surface_subset_frontier (sequence O hO p hp n) i hxs).2
    (interior_mono (sequence_mono O hO p hp hmn) (hm hxK))

theorem original_later_stage_branch_strictly_outward
    (O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) (hp:p∉O)
    (m n:ℕ) (hmn:m<n) (i:Index O) :
    closedEndBranch (sequence O hO p hp n) i⊆
      tail O (sequence O hO p hp m).carrier i := by
  apply later_closed_branch_in_same_original_tail
  exact (sequence_nested O hO p hp m).trans
    (interior_mono (sequence_mono O hO p hp (Nat.succ_le_of_lt hmn)))

end RauzyN4.OriginalSelectedEndNesting
