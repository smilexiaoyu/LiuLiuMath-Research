import RauzyN4.R148RelativeTwoChainCarriers
import DifferentialGeometry.Topology.Homology.HurewiczOne

/-! Actual loop surgery on an integer relative two-chain. Hurewicz
surjectivity is used only on the genuine path-connected subspace. The
correction is a two-chain in that same subspace, so the relative class is
unchanged. No injectivity of the resulting loop is asserted. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148RelativeLoopSurgery
open R148RelativeTwoChainCarriers
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

variable {X : Type} [TopologicalSpace X]

theorem cycle_has_single_loop [PathConnectedSpace X] (x : X)
    (z : integralSingularCycles 0 X) :
    ∃ (γ : Path x x) (b : (integralSingularChains X).X 2),
      boundary b = z.val - integralPathChain γ := by
  let e := integralSingularHomologyCycleEquiv 0 X
  let a := e.symm (Submodule.Quotient.mk z)
  obtain ⟨g,hg⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd a)
  let γ : Path x x := Quotient.out g
  have hγ : Path.Homotopic.Quotient.mk γ = g := Quotient.out_eq g
  have hclass : integralLoopHomologyClass γ = a := by
    rw [← hurewiczOne_apply, hγ]
    exact congrArg Multiplicative.toAdd hg
  have heq : (Submodule.Quotient.mk z : integralSingularCycles 0 X ⧸
      LinearMap.range (integralSingularBoundaryToCycles 0 X)) =
      Submodule.Quotient.mk (integralLoopCycle γ) := by
    simpa only [integralLoopHomologyClass, a, e, AddEquiv.apply_symm_apply]
      using (congrArg e hclass).symm
  obtain ⟨b,hb⟩ := (Submodule.Quotient.eq _).mp heq
  exact ⟨γ,b,congrArg Subtype.val hb⟩

/-- Equality is proved in the literal original quotient complex. -/
theorem twoClass_eq_of_sub_carried (A : Set X)
    (c d : (integralSingularChains X).X 2)
    (hc : boundary c ∈ integralSingularChainsIn 1 A)
    (hd : boundary d ∈ integralSingularChainsIn 1 A)
    (hcd : c - d ∈ integralSingularChainsIn 2 A) :
    twoClass A c hc = twoClass A d hd := by
  have hzero : (integralRelativeChainSequence A).g.f 2 (c-d) = 0 := by
    apply (chainCokernelπ_eq_zero_iff _ 2 _).mpr
    rw [integralSingularChainsIn_eq_range] at hcd
    exact hcd
  have he : quotientCycle A c hc = quotientCycle A d hd := by
    apply Subtype.ext
    change (integralRelativeChainSequence A).g.f 2 c =
      (integralRelativeChainSequence A).g.f 2 d
    change ((integralRelativeChainSequence A).g.f 2).hom (c-d) = 0 at hzero
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero
  rw [twoClass, twoClass, he]

/-- The complete boundary is replaced by ONE actual loop in A. The full
correction remains in A and the original relative class is retained. -/
theorem exists_loop_boundary_representative (A : Set X) [PathConnectedSpace A]
    (x : A) (c : (integralSingularChains X).X 2)
    (hc : boundary c ∈ integralSingularChainsIn 1 A) :
    ∃ (γ : Path x x) (d : (integralSingularChains X).X 2)
      (hd : boundary d ∈ integralSingularChainsIn 1 A),
      boundary d = (integralSingularChainMap (singularSubspaceInclusion A)).f 1
        (integralPathChain γ) ∧ c-d ∈ integralSingularChainsIn 2 A ∧
      twoClass A d hd = twoClass A c hc := by
  let j := integralSingularChainMap (singularSubspaceInclusion A)
  let z := integralSingularChainRestriction 1 A ⟨boundary c,hc⟩
  have hz : j.f 1 z = boundary c := integralSingularChainRestriction_inclusion 1 A _
  have hdz : (integralSingularChains A).d 1 0 z = 0 := by
    apply integralSingularChainInclusion_injective 0 A
    rw [integralSingularChainMap_boundary, hz, map_zero]
    exact ConcreteCategory.congr_hom ((integralSingularChains X).d_comp_d 2 1 0) c
  obtain ⟨γ,b,hb⟩ := cycle_has_single_loop x (⟨z,hdz⟩ : integralSingularCycles 0 A)
  let d := c - j.f 2 b
  have hdval : boundary d = j.f 1 (integralPathChain γ) := by
    have hcomm : boundary (j.f 2 b) = j.f 1 (boundary b) :=
      ConcreteCategory.congr_hom (j.comm 2 1) b
    have hb0 : boundary b = z - integralPathChain γ := hb
    have hjb : j.f 1 (boundary b) = boundary c - j.f 1 (integralPathChain γ) := by
      rw [hb0]
      change (j.f 1).hom (z-integralPathChain γ) = _
      rw [map_sub,hz]
    calc
      boundary d = boundary c - boundary (j.f 2 b) :=
        ((integralSingularChains X).d 2 1).hom.map_sub c (j.f 2 b)
      _ = boundary c - (boundary c - j.f 1 (integralPathChain γ)) :=
        congrArg (fun w => boundary c - w) (hcomm.trans hjb)
      _ = j.f 1 (integralPathChain γ) := by abel
  have hd : boundary d ∈ integralSingularChainsIn 1 A := by
    rw [hdval,integralSingularChainsIn_eq_range]
    exact ⟨integralPathChain γ,rfl⟩
  have hdiff : c-d ∈ integralSingularChainsIn 2 A := by
    have he : c-d = j.f 2 b := by dsimp only [d]; abel
    rw [he,integralSingularChainsIn_eq_range]
    exact ⟨b,rfl⟩
  exact ⟨γ,d,hd,hdval,hdiff,(twoClass_eq_of_sub_carried A c d hc hd hdiff).symm⟩

end RauzyN4.R148RelativeLoopSurgery
