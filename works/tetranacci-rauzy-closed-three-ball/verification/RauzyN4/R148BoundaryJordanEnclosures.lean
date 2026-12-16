import RauzyN4.R148BoundaryEssentialCircles
import RauzyN4.R148RelativeEssentialCarrier
import RauzyN4.R148NonzeroDegreeDomains
import RauzyN4.R148ActualOpenLocalHomology

/-! The SAME protected original Jordan curve encloses a genuine component
around the deleted point, with compact closure in the prescribed region.
The construction uses a nonzero local class, not an assumed unit winding.
No claim that the component is a disk or that it exhausts the complement. -/
noncomputable section
open Set Topology Filter CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryJordanEnclosures
open R148BoundaryEssentialCircles R148BoundaryProtectedMinimizer
open R148RelativeEssentialCarrier R148RelativeTwoChainCarriers
open R148NonzeroDegreeDomains R148ActualOpenLocalHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1600000

/-- Recover a concrete nonzero local two-class with boundary carried by the
very same embedded-circle image. There is no unknown filling among the inputs. -/
theorem essential_circle_carrier_data (U : Set BoundarySpace) (hU : IsOpen U)
    (p : U) (j : C(loopCircle,(U \ {p.val} : Set BoundarySpace)))
    (hn : integralSingularHomologyMap 1 j ≠ 0)
    (hz : integralSingularHomologyMap 1
      ((ContinuousMap.inclusion (show U \ {p.val} ⊆ U from sdiff_subset)).comp j) = 0) :
    Nonempty (NonzeroCarrierData p.val U
      (range ((singularSubspaceInclusion (U \ {p.val})).comp j))) := by
  let A : Set U := {p}ᶜ
  let E := punctureHomeomorph U p
  let jA : C(loopCircle,A) := (E.symm : C(_, _)).comp j
  let eA : C(A,(U \ {p.val} : Set BoundarySpace)) :=
    ⟨fun x => E x,E.continuous⟩
  have he : eA.comp jA = j := by
    apply ContinuousMap.ext
    intro t
    exact E.apply_symm_apply (j t)
  have hnA : integralSingularHomologyMap 1 jA ≠ 0 := by
    intro h0
    have hc := integralSingularHomologyMap_comp 1 jA eA
    rw [he,h0,LinearMap.comp_zero] at hc
    exact hn hc
  have heA : (singularSubspaceInclusion A).comp jA =
      (ContinuousMap.inclusion (show U \ {p.val} ⊆ U from sdiff_subset)).comp j := by
    ext t
    rfl
  have hzA : integralSingularHomologyMap 1 ((singularSubspaceInclusion A).comp jA) = 0 := by
    rw [heA]
    exact hz
  obtain ⟨c,hc,hcF,hcne⟩ := exists_nonzero_twoClass_on_carrier A jA hnA hzA
  let e := singularSubspaceInclusion U
  let d := (integralSingularChainMap e).f 2 c
  have hd : boundary d = (integralSingularChainMap e).f 1 (boundary c) :=
    ConcreteCategory.congr_hom ((integralSingularChainMap e).comm 2 1) c
  have hdU : d ∈ integralSingularChainsIn 2 U := by
    apply integralSingularChainsIn_map 2 e
      (show MapsTo e (univ : Set U) U from fun x _ => x.property)
    rw [integralSingularChainsIn_univ]
    exact Submodule.mem_top
  have hdF : boundary d ∈ integralSingularChainsIn 1
      (range ((singularSubspaceInclusion (U \ {p.val})).comp j)) := by
    rw [hd]
    exact integralSingularChainsIn_map 1 e
      (by rintro _ ⟨t,rfl⟩; exact ⟨t,rfl⟩) hcF
  have hdp : boundary d ∈ integralSingularChainsIn 1 ({p.val}ᶜ : Set BoundarySpace) := by
    rw [hd]
    exact integralSingularChainsIn_map 1 e
      (neighborhoodPointComplement_mapsTo p.val U p.property) hc
  have hne : twoClass ({p.val}ᶜ : Set BoundarySpace) d hdp ≠ 0 := by
    intro h0
    have hn := twoClass_natural e
      (neighborhoodPointComplement_mapsTo p.val U p.property) c hc hdp
    change openLocalInclusion U p 2 (twoClass A c hc) =
      twoClass ({p.val}ᶜ : Set BoundarySpace) d hdp at hn
    rw [h0] at hn
    letI := openLocalInclusion_isIso U hU p 2
    have hi := (ModuleCat.mono_iff_injective (openLocalInclusion U p 2)).mp inferInstance
    apply hcne
    apply hi
    exact hn.trans (map_zero (openLocalInclusion U p 2).hom).symm
  refine ⟨⟨d,hdU,hdF,?_,hdp,hne⟩⟩
  rintro ⟨t,ht⟩
  exact (j t).property.2 ht

/-- Genuine circle-enclosed component neighborhoods at every original point.
The closed embedding, homology maps and component all use exactly the same j. -/
theorem exists_original_jordan_enclosed_domain (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (U : Set BoundarySpace) (j : C(loopCircle,(U \ {p} : Set BoundarySpace)))
      (V : Set BoundarySpace),
      IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ U ≠ univ ∧
      IsClosedEmbedding ((singularSubspaceInclusion (U \ {p})).comp j) ∧
      range ((singularSubspaceInclusion (U \ {p})).comp j) ⊆ O \ {p} ∧
      integralSingularHomologyMap 1 j ≠ 0 ∧
      ((ContinuousMap.inclusion (show U \ {p} ⊆ U from sdiff_subset)).comp j).Nullhomotopic ∧
      V = connectedComponentIn (range ((singularSubspaceInclusion (U \ {p})).comp j))ᶜ p ∧
      IsOpen V ∧ p ∈ V ∧ IsPathConnected V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      frontier V ⊆ range ((singularSubspaceInclusion (U \ {p})).comp j) ∧
      ∀ q ∉ O, ∀ β : Path p q, ∃ t : unitInterval,
        β t ∈ range ((singularSubspaceInclusion (U \ {p})).comp j) := by
  obtain ⟨U,j,hU,hp,hUO,hpr,hj,hn,hh⟩ := exists_original_essential_embedded_circle p O hO
  have hz := integralSingularHomologyMap_nullhomotopic 1 one_ne_zero hh
  obtain ⟨D⟩ := essential_circle_carrier_data U hU ⟨p,hp⟩ j hn hz
  let J := (singularSubspaceInclusion (U \ {p})).comp j
  have hJ := original_boundary_circle_embedding U p j hj
  have hF : IsClosed (range J) := (isCompact_range J.continuous).isClosed
  refine ⟨U,j,D.domain,hU,hp,hUO,hpr,hJ,?_,hn,hh,rfl,D.domain_isOpen hF,
    D.center_mem_domain,D.domain_isPathConnected hF,D.domain_closure_isCompact,
    D.domain_closure_subset,D.domain_frontier_subset hF,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨hUO (j t).property.1,(j t).property.2⟩
  · intro q hq β
    exact D.outgoing_path_meets_carrier q (fun h => hq (hUO h)) β

end RauzyN4.R148BoundaryJordanEnclosures
