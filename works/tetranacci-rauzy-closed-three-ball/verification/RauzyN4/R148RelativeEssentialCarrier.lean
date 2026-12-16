import RauzyN4.R148RelativeTwoChainCarriers
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyConnecting

/-! Nonzero one-dimensional homology on a prescribed carrier, killed by its
actual inclusion, yields a genuine two-chain with that same boundary carrier
and a nonzero original relative class. No disk, winding unit, or chart is assumed. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148RelativeEssentialCarrier
open R148RelativeTwoChainCarriers R148QZRelativeCapHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000
variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]

/-- The same actual two-chain has a nonzero class in the literal pair (X,A).
Its boundary lies on the full image of the supplied map, not on a replacement. -/
theorem exists_nonzero_twoClass_on_carrier (A : Set X) (j : C(T,A))
    (hj : integralSingularHomologyMap 1 j ≠ 0)
    (hz : integralSingularHomologyMap 1 ((singularSubspaceInclusion A).comp j) = 0) :
    ∃ (c : (integralSingularChains X).X 2)
      (hc : boundary c ∈ integralSingularChainsIn 1 A),
      boundary c ∈ integralSingularChainsIn 1
        (range ((singularSubspaceInclusion A).comp j)) ∧
      twoClass A c hc ≠ 0 := by
  classical
  have hex : ∃ y : integralSingularHomology 1 T, integralSingularHomologyMap 1 j y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hj (LinearMap.ext h)
  obtain ⟨y,hy⟩ := hex
  obtain ⟨z,hzclass⟩ := moduleHomologyClass_surjective ((integralSingularChains T).sc 1) y
  let S := integralRelativeChainSequence A
  let ji := integralSingularChainMap (singularSubspaceInclusion A)
  let jm := integralSingularChainMap j
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ) 1).map jm
  let zA := moduleCycleMap φ z
  have hAclass : moduleHomologyClass ((integralSingularChains A).sc 1) zA =
      integralSingularHomologyMap 1 j y := by
    have h := moduleHomologyClass_map φ z
    change integralSingularHomologyMap 1 j
      (moduleHomologyClass ((integralSingularChains T).sc 1) z) = _ at h
    rw [hzclass] at h
    exact h.symm
  let ψ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ) 1).map ji
  let zX := moduleCycleMap ψ zA
  have hXzero : moduleHomologyClass ((integralSingularChains X).sc 1) zX = 0 := by
    have h := moduleHomologyClass_map ψ zA
    change integralSingularHomologyMap 1 (singularSubspaceInclusion A)
      (moduleHomologyClass ((integralSingularChains A).sc 1) zA) = _ at h
    rw [hAclass] at h
    have he := LinearMap.congr_fun
      (integralSingularHomologyMap_comp 1 j (singularSubspaceInclusion A)) y
    rw [hz,LinearMap.zero_apply] at he
    exact h.symm.trans he.symm
  have hbound := (moduleHomologyClass_eq_zero_iff ((integralSingularChains X).sc 1) zX).mp hXzero
  change ∃ c : (integralSingularChains X).X ((ComplexShape.down ℕ).prev 1),
    (integralSingularChains X).d ((ComplexShape.down ℕ).prev 1) 1 c = zX.val at hbound
  rw [ChainComplex.prev] at hbound
  obtain ⟨c,hc⟩ := hbound
  change (integralSingularChains X).d 2 1 c = zX.val at hc
  have hcA : boundary c ∈ integralSingularChainsIn 1 A := by
    rw [integralSingularChainsIn_eq_range]
    exact ⟨zA.val,hc.symm⟩
  have hmap : zX.val =
      (integralSingularChainMap ((singularSubspaceInclusion A).comp j)).f 1 z.val := by
    exact (congrArg (fun k => k.f 1 z.val)
      (integralSingularChainMap_comp j (singularSubspaceInclusion A))).symm
  have hcF : boundary c ∈ integralSingularChainsIn 1
      (range ((singularSubspaceInclusion A).comp j)) := by
    change (integralSingularChains X).d 2 1 c ∈ _
    rw [hc,hmap]
    apply integralSingularChainsIn_map 1 ((singularSubspaceInclusion A).comp j)
      (show MapsTo ((singularSubspaceInclusion A).comp j) univ
        (range ((singularSubspaceInclusion A).comp j)) from fun t _ => mem_range_self t)
    rw [integralSingularChainsIn_univ]
    exact Submodule.mem_top
  refine ⟨c,hcA,hcF,?_⟩
  intro hzero
  have hv : moduleHomologyClass ((integralRelativeChains A).sc 2)
      (quotientCycle A c hcA) = 0 := by
    apply (vendorIntegerRelativeHomologyIso A 2).toLinearEquiv.injective
    change (vendorIntegerRelativeHomologyIso A 2).hom _ =
      (vendorIntegerRelativeHomologyIso A 2).hom 0
    simpa only [twoClass,map_zero] using hzero
  have hd := moduleHomologyClass_connecting
    (integralRelativeChainSequence_shortExact A) 2 1 rfl
    (quotientCycle A c hcA) c rfl zA hc.symm
  change integralRelativeConnecting 1 A
    (moduleHomologyClass ((integralRelativeChains A).sc 2) (quotientCycle A c hcA)) =
      moduleHomologyClass ((integralSingularChains A).sc 1) zA at hd
  rw [hv,map_zero,hAclass] at hd
  exact hy hd.symm

end RauzyN4.R148RelativeEssentialCarrier
