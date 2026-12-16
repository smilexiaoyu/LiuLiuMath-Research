import RauzyN4.OriginalRootNormalMinimalCore
import RauzyN4.RootNormalCutStep
import RauzyN4.OriginalRootExtension
import RauzyN4.ClosedSideCarrierFaithful
import RauzyN4.FrozenOriginalFaithfulCoreGoal

/-!
The actual least-cost original core is inward incompressible, and the
paid original outer saturation made that SAME core outward
incompressible.  The existing closed-side carrier theorem now proves
injectivity of its literal inclusion.  The root-normal subgroup already
proves surjectivity.  Chart squares transfer both properties to the
literal original-sphere inclusion at EVERY original basepoint.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalRootNormalMinimalCore

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalRelativeLayerSource OriginalClosedSideGeometry OriginalTwoSidedReduction
open OriginalLayerPolyhedron MixedCoreGoal RootNormalCoreState

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {n : ℕ} {i : Index O}
  {b : surface (sequence O hO p hp n) i}

theorem Result.biIncompressible (d : Result O hO p hp n i b) :
    BiIncompressible (by simp [R3Coordinates]) d.state.core :=
  ⟨d.minimal.inner, d.outer⟩

theorem Result.root_in_frontier (d : Result O hO p hp n i b) :
    rootCoordinates (sequence O hO p hp n) i ⊆ frontier d.state.core.carrier := by
  obtain ⟨j, hj, _⟩ := d.state.root_protected
  rw [frontier_space_eq_boundaryComplex_space_of_finrank
    (by simp [R3Coordinates]) d.state.core.complex d.state.core.manifold]
  exact hj.symm.subset.trans
    (ActualCoreComponents.component_subset (boundaryComplex 3 d.state.core.complex) j)

/-- Whole-core injectivity is now proved.  No equality with the old
unfilled-network kernel or local perfect kernel is used. -/
theorem Result.coordinate_bijective (d : Result O hO p hp n i b)
    (x : d.state.core.carrier) :
    Function.Bijective (FundamentalGroup.map
      (ContinuousMap.inclusion d.state.core.inside) x) := by
  obtain ⟨e⟩ := OriginalRootExtension.exists_original_extension
    (sequence O hO p hp n) hp i
  exact ⟨ClosedSideCarrierFaithful.carrier_injective e (by simp [R3Coordinates])
    d.state.core d.biIncompressible d.root_in_frontier x,
    d.state.all_basepoints_surjective x⟩

def Result.originalCarrier (d : Result O hO p hp n i b) : Set SphereThree :=
  coordinateChart p '' d.state.core.carrier

def Result.originalInside (d : Result O hO p hp n i b) :
    d.originalCarrier ⊆ closedEndBranch (sequence O hO p hp n) i :=
  OriginalOuterFilledCore.original_inside (sequence O hO p hp n) i d.state.core

def Result.originalInclusion (d : Result O hO p hp n i b) :
    C(d.originalCarrier, closedEndBranch (sequence O hO p hp n) i) :=
  ContinuousMap.inclusion d.originalInside

theorem Result.original_compact (d : Result O hO p hp n i b) :
    IsCompact d.originalCarrier :=
  (isPolyhedron_space d.state.core.complex).isCompact.image (coordinateChart_open p).continuous

theorem Result.original_pathConnected (d : Result O hO p hp n i b) :
    IsPathConnected d.originalCarrier :=
  (SimplicialComplex.isPathConnected_geometricSpace d.state.core.complex
    d.state.connected).image (coordinateChart_open p).continuous

theorem Result.original_root_subset (d : Result O hO p hp n i b) :
    surface (sequence O hO p hp n) i ⊆ d.originalCarrier :=
  image_mono d.state.root_inside

/-- Both directions concern the literal original inclusion, with no
replacement of either its source, target or basepoint. -/
theorem Result.original_bijective (d : Result O hO p hp n i b)
    (x : d.originalCarrier) :
    Function.Bijective (FundamentalGroup.map d.originalInclusion x) := by
  let e : d.state.core.carrier ≃ₜ d.originalCarrier :=
    (coordinateChart_open p).isEmbedding.homeomorphImage d.state.core.carrier
  obtain ⟨y, rfl⟩ := e.surjective x
  let j : C(d.state.core.carrier, d.originalCarrier) := ⟨e, e.continuous⟩
  let c := ContinuousMap.inclusion d.state.core.inside
  let a := FundamentalGroup.map j y
  let f := FundamentalGroup.map d.originalInclusion (j y)
  let g := FundamentalGroup.map c y
  let t := FundamentalGroup.map (toOriginalEnd (sequence O hO p hp n) i) (c y)
  have ha : Function.Bijective a :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      e.symm.toHomotopyEquiv j (fun z => e.symm_apply_apply z) y
  have hg : Function.Bijective g := d.coordinate_bijective y
  have ht : Function.Bijective t :=
    toOriginalEnd_pi1_bijective (sequence O hO p hp n) hp i _
  have triangle : f.comp a = t.comp g := by
    apply MonoidHom.ext
    intro u
    induction u using Path.Homotopic.Quotient.ind with
    | mk q => rfl
  constructor
  · intro u v huv
    obtain ⟨u', rfl⟩ := ha.2 u
    obtain ⟨v', rfl⟩ := ha.2 v
    apply congrArg a
    apply hg.1
    apply ht.1
    exact (DFunLike.congr_fun triangle u').symm.trans
      (huv.trans (DFunLike.congr_fun triangle v'))
  · intro z
    obtain ⟨v, hv⟩ := ht.2 z
    obtain ⟨u, hu⟩ := hg.2 v
    refine ⟨a u, ?_⟩
    exact (DFunLike.congr_fun triangle u).trans ((congrArg t hu).trans hv)

/-- The isomorphism's forward map IS the original inclusion map. -/
def Result.originalGroupEquiv (d : Result O hO p hp n i b)
    (x : d.originalCarrier) :
    FundamentalGroup d.originalCarrier x ≃*
      FundamentalGroup (closedEndBranch (sequence O hO p hp n) i)
        (d.originalInclusion x) :=
  MulEquiv.ofBijective (FundamentalGroup.map d.originalInclusion x) (d.original_bijective x)

theorem Result.frozen_coreFacts (d : Result O hO p hp n i b) :
    OriginalFaithfulCoreGoal.CoreFacts (sequence O hO p hp n)
      (sequence O hO p hp d.referenceStage) i d.state.core :=
  ⟨d.state.connected, d.state.root_protected, d.state.filling, d.biIncompressible,
    d.state.germ, d.original_bijective⟩

/-- These geometric consequences also concern the same faithful core;
they are not premises of the injectivity proof. -/
theorem Result.original_tail_pathConnected (d : Result O hO p hp n i b) :
    IsPathConnected (closedEndBranch (sequence O hO p hp n) i \ d.originalCarrier) := by
  have hns : n < d.supportStage := lt_of_lt_of_le d.reference_late d.support_ge
  exact OriginalSaturatedEndComplement.original_complement_pathConnected
    (sequence O hO p hp n) (sequence O hO p hp d.supportStage) hp
    (OriginalLayerExhaustion.strict_nested O hO p hp hns) i d.state.core.carrier
    (isPolyhedron_space d.state.core.complex).isClosed
    d.state.root_inside d.support d.saturated

theorem Result.two_actual_boundary_components (d : Result O hO p hp n i b) :
    ∃ r t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space,
      r ≠ t ∧
      (connectedComponentComplex (boundaryComplex 3 d.state.core.complex) r).space =
        rootCoordinates (sequence O hO p hp n) i ∧
      (∀ j, j = r ∨ j = t) ∧
      frontier d.state.core.carrier = rootCoordinates (sequence O hO p hp n) i ∪
        (connectedComponentComplex (boundaryComplex 3 d.state.core.complex) t).space ∧
      (Subtype.val : O → SphereThree) ''
        frontier ((Subtype.val : O → SphereThree) ⁻¹'
          (closedEndBranch (sequence O hO p hp n) i \ d.originalCarrier)) =
        coordinateChart p ''
          (connectedComponentComplex (boundaryComplex 3 d.state.core.complex) t).space :=
  OriginalCleanTwoBoundary.exactly_two_actual_boundary_components
    (sequence O hO p hp n) i d.state.core d.state.connected d.state.root_inside
    d.original_tail_pathConnected

end RauzyN4.OriginalRootNormalMinimalCore
