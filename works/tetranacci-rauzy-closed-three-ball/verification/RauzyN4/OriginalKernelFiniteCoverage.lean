import RauzyN4.OriginalKernelCoreCoverage
import RauzyN4.OriginalKernelFiniteSupport

/-! A finite family of actual small PL source cores covers any prescribed
finite subset of the SAME original kernel. Every entire source map lands
in that kernel by its produced actual closed-side nullhomotopy. The family
depends on the finite subset and requested scale.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelFiniteCoverage
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open MixedCoreGoal MixedTraceCarriedLoops OriginalKernelCoverageGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The chosen support consists of real small-core elements. Selecting its
actual witnesses gives finitely many cores and literal maps to the original
κ, not an abstract finite presentation substituted for the geometric sources. -/
theorem original_finite_core_coverage : FiniteOriginalKernelCoreCoverage := by
  classical
  intro inside O hO a ε hε S
  let W := actualSmallCoreLoops inside O a ε
  let R : Finset (FundamentalGroup ↥(openSide inside ∩ O) a) :=
    S.image (fun z : localKernel inside O a => z.val)
  have hR : ∀ g ∈ R, g ∈ Subgroup.closure W := by
    intro g hg
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hg
    change z.val ∈ Subgroup.closure (actualSmallCoreLoops inside O a ε)
    rw [← OriginalKernelCoreCoverage.original_all_scale_core_coverage inside O hO a ε hε]
    exact z.property
  obtain ⟨T, hT, hRT⟩ := OriginalKernelFiniteSupport.finite_support_of_finite_subset W R hR
  have hw (i : ↥T) := hT i.property
  choose C hC centers hsmall hnull anchors connectors γ hγ using hw
  let m := Fintype.card ↥T
  let e : Fin m ≃ ↥T := (Fintype.equivFin ↥T).symm
  let φ : ∀ i : Fin m,
      FundamentalGroup (C (e i)).carrier (anchors (e i)) →* localKernel inside O a := fun i =>
    SameKernelIntegralBoundary.sourceToKernel (ContinuousMap.inclusion (C (e i)).inside)
      (localInclusion inside O) (hnull (e i)) (anchors (e i)) a (connectors (e i))
  let J : Subgroup (localKernel inside O a) :=
    Subgroup.closure
      {h | ∃ (i : Fin m)
        (z : FundamentalGroup (C (e i)).carrier (anchors (e i))), φ i z = h}
  have hTJ : (↑T : Set (FundamentalGroup ↥(openSide inside ∩ O) a)) ⊆
      J.map (localKernel inside O a).subtype := by
    intro t ht
    let t' : ↥T := ⟨t, ht⟩
    let i : Fin m := e.symm t'
    refine ⟨φ i (γ (e i)), Subgroup.subset_closure ⟨i, γ (e i), rfl⟩, ?_⟩
    change transportedMap (ContinuousMap.inclusion (C (e i)).inside)
      (anchors (e i)) (connectors (e i)) (γ (e i)) = t
    exact (hγ (e i)).trans
      (congrArg (fun z : ↥T => z.val) (e.apply_symm_apply t'))
  have hclosureTJ : Subgroup.closure (↑T : Set (FundamentalGroup ↥(openSide inside ∩ O) a)) ≤
      J.map (localKernel inside O a).subtype := (Subgroup.closure_le _).mpr hTJ
  refine ⟨m, (fun i => C (e i)), (fun i => centers (e i)),
    (fun i => anchors (e i)), (fun i => connectors (e i)), φ, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hC (e i), hsmall (e i), hnull (e i)⟩
  · intro i
    rfl
  · intro g hg
    have hgR : g.val ∈ R := Finset.mem_image.mpr ⟨g, hg, rfl⟩
    have hgJ := hclosureTJ (hRT g.val hgR)
    obtain ⟨z, hz, hzg⟩ := hgJ
    have he : z = g := Subtype.ext hzg
    exact he ▸ hz

theorem original_frozen_goal : FrozenOriginalKernelCoverageGoal :=
  ⟨OriginalKernelCoreCoverage.original_all_scale_core_coverage,
    original_finite_core_coverage⟩

end RauzyN4.OriginalKernelFiniteCoverage
