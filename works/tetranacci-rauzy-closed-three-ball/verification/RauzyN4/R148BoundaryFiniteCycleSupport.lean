import RauzyN4.R148BoundaryRelativeDegree
import RauzyN4.R148RelativeTwoChainCarriers
import RauzyN4.R148ActualOpenLocalHomology

/-! Actual local generators represented by finite two-chains inside a given
original open neighborhood. Their actual boundaries avoid the point and have
finite singular-edge carriers. No embedded-circle assertion is made. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryFiniteCycleSupport
open R148RelativeTwoChainCarriers R148BoundaryRelativeDegree
open R148ActualBoundaryLocalH2 R148ActualBoundaryLocalH2Closed
open R148ActualOpenLocalHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

structure LocalCycleData (p : BoundarySpace) (U : Set BoundarySpace) where
  filling : (integralSingularChains BoundarySpace).X 2
  filling_in : filling ∈ integralSingularChainsIn 2 U
  boundary_avoids : boundary filling ∈ integralSingularChainsIn 1 ({p}ᶜ : Set BoundarySpace)
  local_class : twoClass ({p}ᶜ : Set BoundarySpace) filling boundary_avoids =
    boundaryLocalH2Class p

/-- The whole supplied neighborhood, not an unknown chart, is the only open input. -/
theorem localCycleData_nonempty (p : BoundarySpace) (U : Set BoundarySpace)
    (hU : IsOpen U) (hp : p ∈ U) : Nonempty (LocalCycleData p U) := by
  let pu : U := ⟨p,hp⟩
  obtain ⟨c, hc, hclass⟩ := exists_twoChain_representative ({pu}ᶜ : Set U)
    (actualOpenLocalGenerator U hU pu)
  let f : C(U,BoundarySpace) := singularSubspaceInclusion U
  let d := (integralSingularChainMap f).f 2 c
  have hdc : boundary d = (integralSingularChainMap f).f 1 (boundary c) :=
    ConcreteCategory.congr_hom ((integralSingularChainMap f).comm 2 1) c
  have hdcA : boundary d ∈ integralSingularChainsIn 1 ({p}ᶜ : Set BoundarySpace) := by
    rw [hdc]
    exact integralSingularChainsIn_map 1 f
      (neighborhoodPointComplement_mapsTo p U hp) hc
  have hcU : d ∈ integralSingularChainsIn 2 U := by
    apply integralSingularChainsIn_map 2 f
      (show MapsTo f (univ : Set U) U from fun x _ => x.property)
    rw [integralSingularChainsIn_univ]
    exact Submodule.mem_top
  refine ⟨⟨d, hcU, hdcA, ?_⟩⟩
  have hn := twoClass_natural f (neighborhoodPointComplement_mapsTo p U hp) c hc hdcA
  rw [hclass] at hn
  exact hn.symm.trans (actualOpenLocalGenerator_inclusion U hU pu)

namespace LocalCycleData
variable {p : BoundarySpace} {U : Set BoundarySpace} (D : LocalCycleData p U)

def edgeCarrier : Set BoundarySpace := carrier 1 (boundary D.filling)
def faceCarrier : Set BoundarySpace := carrier 2 D.filling

theorem edgeCarrier_isCompact : IsCompact D.edgeCarrier :=
  carrier_isCompact 1 (boundary D.filling)

theorem faceCarrier_isCompact : IsCompact D.faceCarrier := carrier_isCompact 2 D.filling

theorem faceCarrier_subset : D.faceCarrier ⊆ U := carrier_subset 2 U D.filling D.filling_in

theorem edgeCarrier_subset : D.edgeCarrier ⊆ U :=
  carrier_subset 1 U (boundary D.filling)
    (integralSingularChainsIn_boundary 1 U D.filling_in)

theorem edgeCarrier_avoids : p ∉ D.edgeCarrier := by
  intro hp
  exact carrier_subset 1 ({p}ᶜ : Set BoundarySpace)
    (boundary D.filling) D.boundary_avoids hp (mem_singleton p)

/-- The finite boundary chain really is an integer cycle. -/
theorem boundary_isCycle :
    (integralSingularChains BoundarySpace).d 1 0 (boundary D.filling) = 0 :=
  ConcreteCategory.congr_hom ((integralSingularChains BoundarySpace).d_comp_d 2 1 0) D.filling

theorem boundary_in_doubleComplement : boundary D.filling ∈
    integralSingularChainsIn 1 (D.edgeCarrierᶜ)ᶜ := by
  simpa only [compl_compl, edgeCarrier] using mem_chainsIn_carrier 1 (boundary D.filling)

/-- This original relative class is represented by the same actual filling. -/
def supportedClass : SupportedH2 D.edgeCarrierᶜ :=
  twoClass (D.edgeCarrierᶜ)ᶜ D.filling D.boundary_in_doubleComplement

theorem atPoint_supportedClass (q : (D.edgeCarrierᶜ : Set BoundarySpace))
    (hq : boundary D.filling ∈ integralSingularChainsIn 1 ({q.val}ᶜ : Set BoundarySpace)) :
    atPoint D.edgeCarrierᶜ q D.supportedClass = twoClass ({q.val}ᶜ : Set BoundarySpace) D.filling hq :=
  twoClass_subset (compl_subset_compl.mpr (singleton_subset_iff.mpr q.property))
    D.filling D.boundary_in_doubleComplement hq

theorem degree_at_center :
    degree D.edgeCarrierᶜ D.supportedClass ⟨p,D.edgeCarrier_avoids⟩ = 1 := by
  have hloc : atPoint D.edgeCarrierᶜ ⟨p,D.edgeCarrier_avoids⟩ D.supportedClass =
      boundaryLocalH2Class p :=
    (D.atPoint_supportedClass ⟨p,D.edgeCarrier_avoids⟩ D.boundary_avoids).trans D.local_class
  change actualBoundaryLocalH2Equiv p
    (atPoint D.edgeCarrierᶜ ⟨p,D.edgeCarrier_avoids⟩ D.supportedClass) = 1
  rw [hloc]
  exact actualBoundaryLocalH2Equiv_class p

theorem degree_zero_off_filling (q : (D.edgeCarrierᶜ : Set BoundarySpace)) (hq : q.val ∉ D.faceCarrier) :
    degree D.edgeCarrierᶜ D.supportedClass q = 0 := by
  have hFC : D.faceCarrier ⊆ ({q.val}ᶜ : Set BoundarySpace) := by
    intro x hx he
    change x = q.val at he
    exact hq (he ▸ hx)
  have hc : D.filling ∈ integralSingularChainsIn 2 ({q.val}ᶜ : Set BoundarySpace) :=
    integralSingularChainsIn_mono 2 hFC (mem_chainsIn_carrier 2 D.filling)
  have hd : boundary D.filling ∈ integralSingularChainsIn 1 ({q.val}ᶜ : Set BoundarySpace) :=
    integralSingularChainsIn_boundary 1 _ hc
  rw [degree, D.atPoint_supportedClass q hd, twoClass_zero_of_carried _ _ hd hc, map_zero]

end LocalCycleData
end RauzyN4.R148BoundaryFiniteCycleSupport
