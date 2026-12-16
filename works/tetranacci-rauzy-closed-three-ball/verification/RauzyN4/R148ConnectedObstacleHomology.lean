import RauzyN4.R148RelativeEssentialCarrier
import RauzyN4.R148BoundaryRelativeDegree
import RauzyN4.R148BoundaryTwoPuncture
import RauzyN4.R148ActualOpenLocalHomology

/-! A connected original obstacle joins two deleted points. Any loop avoiding
that obstacle has zero class in the ACTUAL two-point complement. The proof
uses a real filling missing the first point and local degree constancy along
the obstacle; no chart or complement homotopy type is assumed. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148ConnectedObstacleHomology
open R148RelativeEssentialCarrier R148RelativeTwoChainCarriers
open R148BoundaryRelativeDegree R148ActualOpenLocalHomology
open R148ActualBoundaryLocalH2Closed R148ActualPunctureH1
open R148BoundaryAbsoluteHomology R148BoundaryTwoPuncture
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- This statement concerns the genuine map, not just a rank bound. The
obstacle need not be an arc, compact, locally connected, or a submanifold. -/
theorem connected_obstacle_to_twoPuncture_H1_zero
    (K : Set BoundarySpace) (hK : _root_.IsPreconnected K)
    (a b : BoundarySpace) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    integralSingularHomologyMap 1
      (ContinuousMap.inclusion (show Kᶜ ⊆ twoPuncture a b from
        fun x hx he => he.elim (fun h => hx (h ▸ ha)) (fun h => hx (h ▸ hb)))) = 0 := by
  let U : Set BoundarySpace := {a}ᶜ
  let bu : U := ⟨b,Ne.symm hab⟩
  let A : Set U := {bu}ᶜ
  let j : C((Kᶜ : Set BoundarySpace),A) := {
    toFun x := ⟨⟨x.val,fun he => x.property (he ▸ ha)⟩,
      fun he => x.property ((congrArg Subtype.val he) ▸ hb)⟩
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hjzero : integralSingularHomologyMap 1 j = 0 := by
    by_contra hj
    have hUZ : Subsingleton (integralSingularHomology 1 U) :=
      ModuleCat.subsingleton_of_isZero
        ((actualPunctureH1_isZero a).of_iso (integerCoefficientIso 1 U))
    have hz : integralSingularHomologyMap 1 ((singularSubspaceInclusion A).comp j) = 0 :=
      LinearMap.ext (fun _ => hUZ.elim _ _)
    obtain ⟨c,hc,hcK,hcne⟩ := exists_nonzero_twoClass_on_carrier A j hj hz
    let e := singularSubspaceInclusion U
    let d := (integralSingularChainMap e).f 2 c
    have hd : boundary d = (integralSingularChainMap e).f 1 (boundary c) :=
      ConcreteCategory.congr_hom ((integralSingularChainMap e).comm 2 1) c
    have hdU : d ∈ integralSingularChainsIn 2 U := by
      apply integralSingularChainsIn_map 2 e
        (show MapsTo e univ U from fun x _ => x.property)
      rw [integralSingularChainsIn_univ]
      exact Submodule.mem_top
    have hdK : boundary d ∈ integralSingularChainsIn 1 Kᶜ := by
      rw [hd]
      apply integralSingularChainsIn_map 1 e _ hcK
      rintro x ⟨t,rfl⟩
      exact t.property
    have hdb : boundary d ∈ integralSingularChainsIn 1 ({b}ᶜ : Set BoundarySpace) :=
      integralSingularChainsIn_mono 1
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hb)) hdK
    have hda : boundary d ∈ integralSingularChainsIn 1 U :=
      integralSingularChainsIn_boundary 1 U hdU
    let s : SupportedH2 K := twoClass Kᶜ d hdK
    have ha0 : degree K s ⟨a,ha⟩ = 0 := by
      have h := twoClass_subset (compl_subset_compl.mpr (singleton_subset_iff.mpr ha))
        d hdK hda
      change atPoint K ⟨a,ha⟩ s = twoClass U d hda at h
      rw [degree,h,twoClass_zero_of_carried U d hda hdU,map_zero]
    have hb0 : degree K s ⟨b,hb⟩ = 0 := by
      letI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
      exact ((degree_isLocallyConstant K s).apply_eq_of_isPreconnected
        isPreconnected_univ (mem_univ (⟨b,hb⟩ : K)) (mem_univ (⟨a,ha⟩ : K))).trans ha0
    have hlocal : twoClass ({b}ᶜ : Set BoundarySpace) d hdb = 0 := by
      have h := twoClass_subset (compl_subset_compl.mpr (singleton_subset_iff.mpr hb))
        d hdK hdb
      change atPoint K ⟨b,hb⟩ s = twoClass ({b}ᶜ : Set BoundarySpace) d hdb at h
      apply (actualBoundaryLocalH2Equiv b).injective
      change actualBoundaryLocalH2Equiv b _ = actualBoundaryLocalH2Equiv b 0
      rw [map_zero,← h]
      exact hb0
    have hn := twoClass_natural e (neighborhoodPointComplement_mapsTo b U bu.property) c hc hdb
    change openLocalInclusion U bu 2 (twoClass A c hc) =
      twoClass ({b}ᶜ : Set BoundarySpace) d hdb at hn
    rw [hlocal] at hn
    have hi := (actualOpenLocalHomologyIso U isOpen_compl_singleton bu 2).toLinearEquiv.injective
    apply hcne
    apply hi
    change (actualOpenLocalHomologyIso U isOpen_compl_singleton bu 2).hom _ =
      (actualOpenLocalHomologyIso U isOpen_compl_singleton bu 2).hom 0
    rw [actualOpenLocalHomologyIso_hom,map_zero]
    exact hn
  let E : C(A,twoPuncture a b) := (deletionHomeomorph a b hab : C(_, _))
  have he : E.comp j = ContinuousMap.inclusion
      (show Kᶜ ⊆ twoPuncture a b from
        fun x hx he => he.elim (fun h => hx (h ▸ ha)) (fun h => hx (h ▸ hb))) := by
    ext x
    rfl
  rw [← he,integralSingularHomologyMap_comp,hjzero,LinearMap.comp_zero]

end RauzyN4.R148ConnectedObstacleHomology
