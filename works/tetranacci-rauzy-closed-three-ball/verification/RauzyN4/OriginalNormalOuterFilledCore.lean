import RauzyN4.OriginalRelativeNormalSubgroup
import RauzyN4.OriginalWholeLayerCore
import RauzyN4.RootNormalSubgroupTransport
import RauzyN4.OriginalOuterFilledSaturated
import RauzyN4.OriginalSaturatedEndComplement
import RauzyN4.OriginalCleanTwoBoundary

/-!
The same original normally root-generated subgroup is carried into one
actual outer-incompressible, sphere-filled finite PL core.  The entire
original supporting layer is retained.  The subgroup on the new core is
defined as the literal image of the old subgroup, not chosen separately.

No whole-core injectivity, free kernel, or finite presentation of the
image subgroup is asserted.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalNormalOuterFilledCore

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalCompactLayer OriginalLayerPolyhedron OriginalLayerMaps OriginalLayerExhaustion
open OriginalRelativeLayerSource OriginalClosedSideGeometry OriginalSphereConfinementGoal
open OriginalSurfaceEssentiality ObstructedEssentialEndGoal
open MixedCoreGoal RelativeInnerCoreGoal RelativeOuterMinimal OriginalOuterFilledCore
open OriginalRelativeNormalSubgroup RootNormalSubgroupTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

/-- The literal earlier surface is a subset of its actual original layer. -/
def layerRootSubset (C D : EndSurfaceCore O hO p)
    (hCD : C.carrier ⊆ interior D.carrier) (i : Index O) :
    surface C i ⊆ OriginalCompactLayer.carrier C D i :=
  fun x hx => (earlierInclusion C D hCD i ⟨x, hx⟩).property

/-- All geometry belongs to `core`.  `sourceData` is the original
subgroup on the retained literal layer; its image on `core` is computed
below, so the source-to-core map is never replaced by a new choice. -/
structure Result (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (n : ℕ) (i : Index O)
    (b : surface (sequence O hO p hp n) i) where
  sourceStage : ℕ
  source_late : n < sourceStage
  supportStage : ℕ
  support_ge : sourceStage ≤ supportStage
  seed : MultiCoreIn (endCoordinates (sequence O hO p hp n) i)
  core : MultiCoreIn (endCoordinates (sequence O hO p hp n) i)
  seed_exact : seed.carrier = coordinateCarrier
    (sequence O hO p hp n) (sequence O hO p hp sourceStage) i
  rooted : RootedExpansion (rootCoordinates (sequence O hO p hp n) i) seed core
  outer : OuterIncompressible (by simp [R3Coordinates]) core
  cost_le : cost core ≤ cost seed
  support : core.carrier ⊆ coordinateCarrier
    (sequence O hO p hp n) (sequence O hO p hp supportStage) i
  filling : RetainedChartFillings.ChartSphereFilling p core.carrier
  saturated : RelativeCavityHull.filled
    (coordinateCarrier (sequence O hO p hp n)
      (sequence O hO p hp supportStage) i) core.carrier = core.carrier
  sourceData : RootNormalSubgroupTransport.Data
    (layerRootSubset (sequence O hO p hp n) (sequence O hO p hp sourceStage)
      (strict_nested O hO p hp source_late) i)
    (carrier_in_earlier_branch (sequence O hO p hp n)
      (sequence O hO p hp sourceStage) i) b

variable {hp : p ∉ O} {n : ℕ} {i : Index O}
    {b : surface (sequence O hO p hp n) i}

theorem Result.layer_inside (d : Result O hO p hp n i b) :
    OriginalCompactLayer.carrier (sequence O hO p hp n)
      (sequence O hO p hp d.sourceStage) i ⊆ coordinateChart p '' d.core.carrier := by
  rw [← coordinate_image (sequence O hO p hp n)
    (sequence O hO p hp d.sourceStage) hp i, ← d.seed_exact]
  exact image_mono d.rooted.subset

def Result.rootInside (d : Result O hO p hp n i b) :
    surface (sequence O hO p hp n) i ⊆ coordinateChart p '' d.core.carrier :=
  (layerRootSubset (sequence O hO p hp n) (sequence O hO p hp d.sourceStage)
    (strict_nested O hO p hp d.source_late) i).trans d.layer_inside

/-- The actual image of the same original subgroup under the literal
inclusion of the retained original layer into this same filled core. -/
def Result.normalData (d : Result O hO p hp n i b) :
    RootNormalSubgroupTransport.Data d.rootInside
      (original_inside (sequence O hO p hp n) i d.core) b :=
  d.sourceData.enlarge d.layer_inside (original_inside (sequence O hO p hp n) i d.core)

theorem Result.subgroup_is_actual_image (d : Result O hO p hp n i b) :
    d.normalData.subgroup =
      ((FundamentalGroup.map (ContinuousMap.inclusion d.layer_inside)
        (earlierInclusion (sequence O hO p hp n)
          (sequence O hO p hp d.sourceStage)
          (strict_nested O hO p hp d.source_late) i b)).comp
            d.sourceData.subgroup.subtype).range := rfl

theorem Result.actual_root_triangle (d : Result O hO p hp n i b) :
    d.normalData.subgroup.subtype.comp d.normalData.root =
      FundamentalGroup.map (ContinuousMap.inclusion d.rootInside) b :=
  d.normalData.root_exact

theorem Result.actual_end_triangle (d : Result O hO p hp n i b) :
    ((FundamentalGroup.map
      (ContinuousMap.inclusion (original_inside (sequence O hO p hp n) i d.core))
      (Set.inclusion d.rootInside b)).domRestrict d.normalData.subgroup).comp
        d.normalData.root =
          FundamentalGroup.map (surfaceToBranch (sequence O hO p hp n) i) b :=
  d.normalData.end_triangle

theorem Result.original_root_germ (d : Result O hO p hp n i b) :
    ∃ V : Set R3Coordinates, IsOpen V ∧ rootCoordinates (sequence O hO p hp n) i ⊆ V ∧
      d.core.carrier ∩ V = coordinateCarrier (sequence O hO p hp n)
        (sequence O hO p hp d.sourceStage) i ∩ V := by
  obtain ⟨V, hV, hSV, hg⟩ := d.rooted.germ
  exact ⟨V, hV, hSV, d.seed_exact ▸ hg⟩

theorem Result.whole_root_subset (d : Result O hO p hp n i b) :
    rootCoordinates (sequence O hO p hp n) i ⊆ d.core.carrier := by
  obtain ⟨j, hj, _⟩ := d.rooted.root_protected
  exact hj.symm.subset.trans
    ((ActualCoreComponents.component_subset (boundaryComplex 3 d.core.complex) j).trans
      (boundaryComplex_space_subset 3 d.core.complex))

/-- Exactly one path-connected original tail remains beyond this same
core, at its actual produced saturation support stage. -/
theorem Result.original_tail_pathConnected (d : Result O hO p hp n i b) :
    IsPathConnected (closedEndBranch (sequence O hO p hp n) i \
      (coordinateChart p '' d.core.carrier)) := by
  have hns : n < d.supportStage := lt_of_lt_of_le d.source_late d.support_ge
  exact OriginalSaturatedEndComplement.original_complement_pathConnected
    (sequence O hO p hp n) (sequence O hO p hp d.supportStage) hp
    (strict_nested O hO p hp hns) i d.core.carrier
    (isPolyhedron_space d.core.complex).isClosed
    d.whole_root_subset d.support d.saturated

/-- The actual core has precisely the original root and one new surface
as its boundary components.  The latter is the literal frontier of its
same tail relative to the original domain. -/
theorem Result.two_actual_boundary_components (d : Result O hO p hp n i b) :
    ∃ r t : ConnectedComponents (boundaryComplex 3 d.core.complex).space,
      r ≠ t ∧
      (connectedComponentComplex (boundaryComplex 3 d.core.complex) r).space =
        rootCoordinates (sequence O hO p hp n) i ∧
      (∀ j, j = r ∨ j = t) ∧
      frontier d.core.carrier = rootCoordinates (sequence O hO p hp n) i ∪
        (connectedComponentComplex (boundaryComplex 3 d.core.complex) t).space ∧
      (Subtype.val : O → SphereThree) ''
        frontier ((Subtype.val : O → SphereThree) ⁻¹'
          (closedEndBranch (sequence O hO p hp n) i \
            (coordinateChart p '' d.core.carrier))) =
        coordinateChart p ''
          (connectedComponentComplex (boundaryComplex 3 d.core.complex) t).space :=
  OriginalCleanTwoBoundary.exactly_two_actual_boundary_components
    (sequence O hO p hp n) i d.core d.rooted.connected d.whole_root_subset
    d.original_tail_pathConnected

/-- The same produced core generates the same original end at every
original basepoint, not only at the selected boundary point. -/
theorem Result.all_original_basepoints_surjective (d : Result O hO p hp n i b) :
    ∀ x : coordinateChart p '' d.core.carrier,
      Function.Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion (original_inside (sequence O hO p hp n) i d.core)) x) := by
  have hpc : IsPathConnected (coordinateChart p '' d.core.carrier) :=
    (SimplicialComplex.isPathConnected_geometricSpace d.core.complex
      d.rooted.connected).image (coordinateChart_open p).continuous
  letI : PathConnectedSpace (coordinateChart p '' d.core.carrier) :=
    isPathConnected_iff_pathConnectedSpace.mp hpc
  let f := ContinuousMap.inclusion (original_inside (sequence O hO p hp n) i d.core)
  let x₀ := Set.inclusion d.rootInside b
  have hs : Function.Surjective (FundamentalGroup.map f x₀) := by
    intro g
    obtain ⟨a, ha⟩ := d.normalData.onto_end g
    exact ⟨a.val, ha⟩
  intro x
  exact FinitePathCarrierGroups.surjective_at_other_basepoint f
    (PathConnectedSpace.somePath x₀ x) hs

/-- This produces both the old subgroup and its enlarged actual image;
no subgroup, lift, layer capture or compression operation is supplied. -/
theorem exists_result
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (n : ℕ) (i : Index O) (b : surface (sequence O hO p hp n) i)
    (hfill : TailSphereFilling O hO p (sequence O hO p hp n))
    (hnormal : Subgroup.normalClosure
      (Set.range (FundamentalGroup.map (surfaceToBranch _ i) b)) = ⊤) :
    Nonempty (Result O hO p hp n i b) := by
  obtain ⟨k, hnk, Γ, r, hfg, _hr, hroot, hΓnormal, honto, _htriangle⟩ :=
    exists_original_normal_subgroup O hO p hp n i b hnormal
  let C := sequence O hO p hp n
  let D := sequence O hO p hp k
  let hCD := strict_nested O hO p hp hnk
  let dΓ : RootNormalSubgroupTransport.Data
      (layerRootSubset C D hCD i) (carrier_in_earlier_branch C D i) b := {
    subgroup := Γ
    fg := hfg
    root := r
    root_exact := hroot
    normally_generated := hΓnormal
    onto_end := honto
    root_in_end := selected_original_branch_pi1_injective C hp i b
  }
  obtain ⟨seed, hconn, heq, _him, hprotected⟩ :=
    OriginalWholeLayerCore.exists_end_seed C D hp hCD i
  obtain ⟨ℓ, A, hkℓ, _hnℓ, hA, houter, hcost, hsupport, hAfilling, hsat⟩ :=
    OriginalOuterFilledSaturated.exists_outer_filled_saturated
      O hO p hp n k hnk i hfill seed hconn hprotected
      univ isOpen_univ (subset_univ _) (by rw [heq])
  exact ⟨{
    sourceStage := k
    source_late := hnk
    supportStage := ℓ
    support_ge := hkℓ
    seed := seed
    core := A
    seed_exact := heq
    rooted := hA
    outer := houter
    cost_le := hcost
    support := hsupport
    filling := hAfilling
    saturated := hsat
    sourceData := dΓ
  }⟩

/-- The original normal-generation threshold is chosen before every late
stage, end label and basepoint.  The filling premise concerns the same
late original tail; the output retains that exact root and end. -/
theorem all_original_after
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m : ℕ) :
    ∃ N : ℕ, m < N ∧ ∀ n : ℕ, N ≤ n →
      TailSphereFilling O hO p (sequence O hO p hp n) →
      ∀ i : Index O, ∀ b : surface (sequence O hO p hp n) i,
        Nonempty (Result O hO p hp n i b) := by
  obtain ⟨N, hmN, hN⟩ :=
    OriginalLateBoundaryNormalGeneration.all_ends_uniform_after O hO p hp m
  exact ⟨N, hmN, fun n hNn hfill i b =>
    exists_result O hO p hp n i b hfill (hN n hNn i b)⟩

end RauzyN4.OriginalNormalOuterFilledCore
