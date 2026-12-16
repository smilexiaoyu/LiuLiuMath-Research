import RauzyN4.R148BoundaryFiniteCycleSupport
import RauzyN4.R148BoundaryLocalWindingNaturality
import DifferentialGeometry.Topology.Connected.RegularClosedComponents

/-! Small original domains enclosed by the literal finite carrier of an
integer singular one-cycle. Local degree proves geometric separation before
any planar chart is available. Finite singular edge images are not asserted
to be embedded arcs, a finite embedded graph, or a Jordan curve. -/
noncomputable section
open Set Topology Filter CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryFiniteCycleDomains
open R148RelativeTwoChainCarriers R148BoundaryRelativeDegree
open R148BoundaryFiniteCycleSupport R148BoundaryLocalWindingNaturality
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000

namespace LocalCycleData
variable {p : BoundarySpace} {U : Set BoundarySpace} (D : LocalCycleData p U)

/-- A component in the original space, not a component of a relation graph. -/
def domain : Set BoundarySpace := connectedComponentIn D.edgeCarrierᶜ p

theorem center_mem_domain : p ∈ domain D := mem_connectedComponentIn D.edgeCarrier_avoids

theorem domain_isOpen : IsOpen (domain D) := by
  letI := boundarySpace_locallyPathConnectedSpace
  exact D.edgeCarrier_isCompact.isClosed.isOpen_compl.connectedComponentIn

theorem domain_isPathConnected : IsPathConnected (domain D) := by
  letI := boundarySpace_locallyPathConnectedSpace
  exact (domain_isOpen D).isConnected_iff_isPathConnected.mp
    ⟨⟨p,center_mem_domain D⟩,isPreconnected_connectedComponentIn⟩

/-- Degree is one throughout this component; it is zero outside the actual
finite two-chain carrier, so the component cannot escape that carrier. -/
theorem domain_subset_filling : domain D ⊆ D.faceCarrier := by
  intro q hq
  by_contra hqc
  change q ∈ connectedComponentIn D.edgeCarrierᶜ p at hq
  rw [connectedComponentIn_eq_image D.edgeCarrier_avoids] at hq
  obtain ⟨qk, hqk, rfl⟩ := hq
  have he := (degree_isLocallyConstant D.edgeCarrierᶜ D.supportedClass).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hqk (mem_connectedComponent (x := (⟨p,D.edgeCarrier_avoids⟩ : (D.edgeCarrierᶜ : Set BoundarySpace))))
  rw [D.degree_zero_off_filling qk hqc, D.degree_at_center] at he
  exact zero_ne_one he

theorem domain_closure_subset : closure (domain D) ⊆ U :=
  (closure_minimal (domain_subset_filling D) D.faceCarrier_isCompact.isClosed).trans
    D.faceCarrier_subset

theorem domain_closure_isCompact : IsCompact (closure (domain D)) := by
  letI := boundarySpace_compactSpace
  exact isClosed_closure.isCompact

/-- Every boundary point of the selected open component lies on an actual
singular edge with nonzero coefficient in the cycle. -/
theorem domain_frontier_subset : frontier (domain D) ⊆ D.edgeCarrier := by
  letI := boundarySpace_locallyPathConnectedSpace
  have h := frontier_connectedComponentIn_subset D.edgeCarrierᶜ p
  rw [frontier_compl] at h
  exact h.trans D.edgeCarrier_isCompact.isClosed.frontier_subset

/-- No actual path from p to outside U can avoid the finite cycle carrier. -/
theorem path_to_outside_meets_cycle (q : BoundarySpace) (hq : q ∉ U) (γ : Path p q) :
    ∃ t : unitInterval, γ t ∈ D.edgeCarrier := by
  by_contra hn
  have ha : ∀ t : unitInterval, γ t ∈ D.edgeCarrierᶜ := by
    intro t ht
    exact hn ⟨t,ht⟩
  have hγ : _root_.IsPreconnected (range γ) :=
    isPreconnected_range γ.continuous
  have hqD : q ∈ domain D :=
    (hγ.subset_connectedComponentIn ⟨0,γ.source⟩
      (by rintro _ ⟨t,rfl⟩; exact ha t)) ⟨1,γ.target⟩
  exact hq ((domain_closure_subset D) (subset_closure hqD))

theorem edgeCarrier_nonempty (hU : U ≠ univ) : D.edgeCarrier.Nonempty := by
  letI : PathConnectedSpace BoundarySpace :=
    pathConnectedSpace_iff_univ.mpr boundarySpace_univ_isPathConnected
  obtain ⟨q,hq⟩ := (ne_univ_iff_exists_notMem U).mp hU
  obtain ⟨t,ht⟩ := path_to_outside_meets_cycle D q hq (PathConnectedSpace.somePath p q)
  exact ⟨_,ht⟩

end LocalCycleData

/-- Every actual neighborhood contains a relatively compact path-connected
open domain whose frontier is enclosed by a nonempty finite singular cycle
carrier avoiding the center. Its complement component is specified literally.
No unknown geometric template, separator, circle, or disk is an input. -/
theorem exists_small_cycle_enclosed_domain (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (c : (integralSingularChains BoundarySpace).X 2) (V : Set BoundarySpace),
      c ∈ integralSingularChainsIn 2 O ∧
      (integralSingularChains BoundarySpace).d 1 0 (boundary c) = 0 ∧
      IsCompact (carrier 1 (boundary c)) ∧ (carrier 1 (boundary c)).Nonempty ∧
      carrier 1 (boundary c) ⊆ O \ {p} ∧
      V = connectedComponentIn (carrier 1 (boundary c))ᶜ p ∧
      IsOpen V ∧ p ∈ V ∧ IsPathConnected V ∧ IsCompact (closure V) ∧
      closure V ⊆ O ∧ frontier V ⊆ carrier 1 (boundary c) ∧
      ∀ (q : BoundarySpace), q ∉ O → ∀ γ : Path p q,
        ∃ t : unitInterval, γ t ∈ carrier 1 (boundary c) := by
  obtain ⟨U,hU,hp,hUc,hUO,hUp,_,_⟩ := exists_small_nonseparating_winding_domain p O hO
  obtain ⟨D⟩ := localCycleData_nonempty p U hU hp
  refine ⟨D.filling, LocalCycleData.domain D,
    integralSingularChainsIn_mono 2 hUO D.filling_in, D.boundary_isCycle,
    D.edgeCarrier_isCompact, LocalCycleData.edgeCarrier_nonempty D hUp, ?_, rfl,
    LocalCycleData.domain_isOpen D, LocalCycleData.center_mem_domain D,
    LocalCycleData.domain_isPathConnected D, LocalCycleData.domain_closure_isCompact D,
    (LocalCycleData.domain_closure_subset D).trans hUO,
    LocalCycleData.domain_frontier_subset D, ?_⟩
  · intro x hx
    refine ⟨hUO (D.edgeCarrier_subset hx), ?_⟩
    intro he
    change x = p at he
    exact D.edgeCarrier_avoids (he ▸ hx)
  · intro q hq γ
    exact LocalCycleData.path_to_outside_meets_cycle D q (fun h => hq (hUO h)) γ

end RauzyN4.R148BoundaryFiniteCycleDomains
