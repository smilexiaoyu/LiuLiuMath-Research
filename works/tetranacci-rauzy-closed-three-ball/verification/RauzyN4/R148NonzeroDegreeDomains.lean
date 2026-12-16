import RauzyN4.R148BoundaryRelativeDegree
import RauzyN4.R148RelativeTwoChainCarriers
import DifferentialGeometry.Topology.Connected.RegularClosedComponents

/-! A nonzero (not necessarily primitive) actual local two-class forces a
controlled component of the complement of its prescribed boundary carrier.
No unit winding, Jordan theorem or disk recognition is assumed. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148NonzeroDegreeDomains
open R148BoundaryRelativeDegree R148RelativeTwoChainCarriers
open R148ActualBoundaryLocalH2Closed
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

structure NonzeroCarrierData (p : BoundarySpace) (U F : Set BoundarySpace) where
  filling : (integralSingularChains BoundarySpace).X 2
  filling_in : filling ∈ integralSingularChainsIn 2 U
  boundary_in : boundary filling ∈ integralSingularChainsIn 1 F
  center_avoids : p ∉ F
  boundary_avoids : boundary filling ∈ integralSingularChainsIn 1 ({p}ᶜ : Set BoundarySpace)
  local_nonzero : twoClass ({p}ᶜ : Set BoundarySpace) filling boundary_avoids ≠ 0

namespace NonzeroCarrierData
variable {p : BoundarySpace} {U F : Set BoundarySpace} (D : NonzeroCarrierData p U F)

def faceCarrier : Set BoundarySpace := carrier 2 D.filling

theorem faceCarrier_isCompact : IsCompact D.faceCarrier := carrier_isCompact 2 D.filling

theorem faceCarrier_subset : D.faceCarrier ⊆ U := carrier_subset 2 U D.filling D.filling_in

def supportedClass : SupportedH2 Fᶜ :=
  twoClass (Fᶜ)ᶜ D.filling (by simpa only [compl_compl] using D.boundary_in)

theorem atPoint_supportedClass (q : (Fᶜ : Set BoundarySpace))
    (hq : boundary D.filling ∈ integralSingularChainsIn 1 ({q.val}ᶜ : Set BoundarySpace)) :
    atPoint Fᶜ q D.supportedClass = twoClass ({q.val}ᶜ : Set BoundarySpace) D.filling hq :=
  twoClass_subset (compl_subset_compl.mpr (singleton_subset_iff.mpr q.property))
    D.filling _ hq

theorem degree_center_nonzero : degree Fᶜ D.supportedClass ⟨p,D.center_avoids⟩ ≠ 0 := by
  intro hz
  apply D.local_nonzero
  apply (actualBoundaryLocalH2Equiv p).injective
  have he := D.atPoint_supportedClass ⟨p,D.center_avoids⟩ D.boundary_avoids
  change actualBoundaryLocalH2Equiv p _ = actualBoundaryLocalH2Equiv p 0
  rw [← he]
  exact hz.trans (map_zero (actualBoundaryLocalH2Equiv p)).symm

theorem degree_zero_off_filling (q : (Fᶜ : Set BoundarySpace)) (hq : q.val ∉ D.faceCarrier) :
    degree Fᶜ D.supportedClass q = 0 := by
  have hFC : D.faceCarrier ⊆ ({q.val}ᶜ : Set BoundarySpace) := by
    intro x hx he
    change x = q.val at he
    exact hq (he ▸ hx)
  have hc : D.filling ∈ integralSingularChainsIn 2 ({q.val}ᶜ : Set BoundarySpace) :=
    integralSingularChainsIn_mono 2 hFC (mem_chainsIn_carrier 2 D.filling)
  have hd := integralSingularChainsIn_boundary 1 ({q.val}ᶜ : Set BoundarySpace) hc
  rw [degree,D.atPoint_supportedClass q hd,twoClass_zero_of_carried _ _ hd hc,map_zero]

def domain (_D : NonzeroCarrierData p U F) : Set BoundarySpace := connectedComponentIn Fᶜ p

theorem center_mem_domain : p ∈ D.domain := mem_connectedComponentIn D.center_avoids

theorem domain_isOpen (hF : IsClosed F) : IsOpen D.domain := by
  letI := boundarySpace_locallyPathConnectedSpace
  exact hF.isOpen_compl.connectedComponentIn

theorem domain_isPathConnected (hF : IsClosed F) : IsPathConnected D.domain := by
  letI := boundarySpace_locallyPathConnectedSpace
  exact (D.domain_isOpen hF).isConnected_iff_isPathConnected.mp
    ⟨⟨p,D.center_mem_domain⟩,isPreconnected_connectedComponentIn⟩

/-- Separation only needs a nonzero local degree; no unjustified primitive
integer generator is introduced for a newly selected circle. -/
theorem domain_subset_filling : D.domain ⊆ D.faceCarrier := by
  intro q hq
  by_contra hqc
  change q ∈ connectedComponentIn Fᶜ p at hq
  rw [connectedComponentIn_eq_image D.center_avoids] at hq
  obtain ⟨qk,hqk,rfl⟩ := hq
  have he := (degree_isLocallyConstant Fᶜ D.supportedClass).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hqk
      (mem_connectedComponent (x := (⟨p,D.center_avoids⟩ : (Fᶜ : Set BoundarySpace))))
  rw [D.degree_zero_off_filling qk hqc] at he
  exact D.degree_center_nonzero he.symm

theorem domain_closure_subset : closure D.domain ⊆ U :=
  (closure_minimal D.domain_subset_filling D.faceCarrier_isCompact.isClosed).trans
    D.faceCarrier_subset

theorem domain_closure_isCompact : IsCompact (closure D.domain) :=
  D.faceCarrier_isCompact.of_isClosed_subset isClosed_closure
    (closure_minimal D.domain_subset_filling D.faceCarrier_isCompact.isClosed)

theorem domain_frontier_subset (hF : IsClosed F) : frontier D.domain ⊆ F := by
  letI := boundarySpace_locallyPathConnectedSpace
  have h := frontier_connectedComponentIn_subset Fᶜ p
  rw [frontier_compl] at h
  exact h.trans hF.frontier_subset

include D in
theorem outgoing_path_meets_carrier (q : BoundarySpace) (hq : q ∉ U) (γ : Path p q) :
    ∃ t : unitInterval, γ t ∈ F := by
  by_contra hn
  have hγ : _root_.IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hqD : q ∈ D.domain :=
    (hγ.subset_connectedComponentIn ⟨0,γ.source⟩
      (by rintro _ ⟨t,rfl⟩ ht; exact hn ⟨t,ht⟩)) ⟨1,γ.target⟩
  exact hq (D.domain_closure_subset (subset_closure hqD))

end NonzeroCarrierData
end RauzyN4.R148NonzeroDegreeDomains
