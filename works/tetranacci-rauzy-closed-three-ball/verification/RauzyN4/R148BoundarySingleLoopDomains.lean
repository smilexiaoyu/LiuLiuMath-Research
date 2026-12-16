import RauzyN4.R148BoundaryLocalLoop
import RauzyN4.R148BoundaryFiniteCycleDomains

/-! A single genuine closed loop surrounds an arbitrarily small original
neighborhood. Its complement component and all path barriers are actual
subspaces, not a graph or a nerve. Self-intersections of the loop are NOT
removed here, and no planar chart or Jordan disk is asserted. -/
noncomputable section
open Set Topology Filter CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundarySingleLoopDomains
open R148BoundaryLocalLoop R148BoundaryFiniteCycleSupport
open R148BoundaryLocalWindingNaturality R148BoundaryOpenPunctureH0
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

namespace LocalLoopData
variable {p : BoundarySpace} {U : Set BoundarySpace} (D : LocalLoopData p U)

def domain : Set BoundarySpace := connectedComponentIn (range D.loop)ᶜ p

theorem center_mem_domain : p ∈ domain D := mem_connectedComponentIn D.center_not_in_loop

theorem domain_isOpen : IsOpen (domain D) := by
  letI := boundarySpace_locallyPathConnectedSpace
  exact D.loop_range_isCompact.isClosed.isOpen_compl.connectedComponentIn

theorem domain_isPathConnected : IsPathConnected (domain D) := by
  letI := boundarySpace_locallyPathConnectedSpace
  exact (domain_isOpen D).isConnected_iff_isPathConnected.mp
    ⟨⟨p,center_mem_domain D⟩,isPreconnected_connectedComponentIn⟩

/-- Enlarging the actual barrier can only shrink the component. -/
theorem domain_subset_cycle_domain : domain D ⊆
    R148BoundaryFiniteCycleDomains.LocalCycleData.domain D.toLocalCycleData :=
  connectedComponentIn_mono p (compl_subset_compl.mpr D.edgeCarrier_subset_loop)

theorem domain_closure_subset : closure (domain D) ⊆ U :=
  (closure_mono (domain_subset_cycle_domain D)).trans
    (R148BoundaryFiniteCycleDomains.LocalCycleData.domain_closure_subset D.toLocalCycleData)

theorem domain_closure_isCompact : IsCompact (closure (domain D)) := by
  letI := boundarySpace_compactSpace
  exact isClosed_closure.isCompact

theorem domain_frontier_subset : frontier (domain D) ⊆ range D.loop := by
  letI := boundarySpace_locallyPathConnectedSpace
  have h := frontier_connectedComponentIn_subset (range D.loop)ᶜ p
  rw [frontier_compl] at h
  exact h.trans D.loop_range_isCompact.isClosed.frontier_subset

theorem outgoing_path_meets_loop (q : BoundarySpace) (hq : q ∉ U) (γ : Path p q) :
    ∃ t : unitInterval, γ t ∈ range D.loop := by
  obtain ⟨t,ht⟩ := R148BoundaryFiniteCycleDomains.LocalCycleData.path_to_outside_meets_cycle
    D.toLocalCycleData q hq γ
  exact ⟨t,D.edgeCarrier_subset_loop ht⟩

/-- A genuine loop barrier cannot be a finite set of points. This does not
upgrade its possibly noninjective parametrization to an embedded circle. -/
theorem loop_range_infinite (hU : U ≠ univ) : (range D.loop).Infinite := by
  intro hfin
  obtain ⟨q,hq⟩ := (ne_univ_iff_exists_notMem U).mp hU
  letI := boundarySpace_locallyPathConnectedSpace
  have hconn : _root_.IsConnected (univ : Set BoundarySpace) :=
    boundarySpace_univ_isPathConnected.isConnected
  obtain ⟨γ,hγ⟩ := openDomain_avoiding_finite_paths univ isOpen_univ hconn
    hfin.toFinset p q ⟨mem_univ _,by simpa using D.center_not_in_loop⟩
    ⟨mem_univ _,by
      simpa only [Set.Finite.coe_toFinset, Set.mem_sdiff, mem_univ, true_and]
        using (show q ∉ range D.loop from fun h => hq (D.loop_range_subset h))⟩
  obtain ⟨t,ht⟩ := outgoing_path_meets_loop D q hq γ
  exact (hγ t).2 (by simpa only [Set.Finite.coe_toFinset] using ht)

end LocalLoopData

/-- The closed path, its same-class relative filling, and the enclosed
domain are all constructed from proved original inputs. -/
theorem exists_local_loop_data (p : BoundarySpace) (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (U : Set BoundarySpace) (D : LocalLoopData p U),
      IsOpen U ∧ p ∈ U ∧ IsPathConnected U ∧ U ⊆ O ∧ U ≠ univ := by
  obtain ⟨U,hU,hp,hUc,hUO,hUp,_,_⟩ := exists_small_nonseparating_winding_domain p O hO
  obtain ⟨D⟩ := localLoopData_nonempty p U hU hUc.isConnected hp
  exact ⟨U,D,hU,hp,hUc,hUO,hUp⟩

/-- A true complement-component neighborhood basis enclosed by single
closed paths. There is NO unknown separator or chart among the hypotheses. -/
theorem exists_small_single_loop_enclosed_domain (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (a : BoundarySpace) (γ : Path a a) (V : Set BoundarySpace),
      range γ ⊆ O \ {p} ∧ IsCompact (range γ) ∧ (range γ).Infinite ∧
      V = connectedComponentIn (range γ)ᶜ p ∧
      IsOpen V ∧ p ∈ V ∧ IsPathConnected V ∧ IsCompact (closure V) ∧
      closure V ⊆ O ∧ frontier V ⊆ range γ ∧
      ∀ q : BoundarySpace, q ∉ O → ∀ β : Path p q,
        ∃ t : unitInterval, β t ∈ range γ := by
  obtain ⟨U,D,hU,hp,hUc,hUO,hUp⟩ := exists_local_loop_data p O hO
  refine ⟨D.basepoint,D.loop,LocalLoopData.domain D,?_,D.loop_range_isCompact,
    LocalLoopData.loop_range_infinite D hUp,rfl,
    LocalLoopData.domain_isOpen D,LocalLoopData.center_mem_domain D,
    LocalLoopData.domain_isPathConnected D,LocalLoopData.domain_closure_isCompact D,
    (LocalLoopData.domain_closure_subset D).trans hUO,
    LocalLoopData.domain_frontier_subset D,?_⟩
  · intro x hx
    refine ⟨hUO (D.loop_range_subset hx),?_⟩
    intro he
    change x = p at he
    exact D.center_not_in_loop (he ▸ hx)
  · intro q hq β
    exact LocalLoopData.outgoing_path_meets_loop D q (fun h => hq (hUO h)) β

end RauzyN4.R148BoundarySingleLoopDomains
