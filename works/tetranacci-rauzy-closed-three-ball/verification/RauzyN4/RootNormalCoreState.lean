import RauzyN4.OriginalNormalCoreCoordinates
import RauzyN4.RootProtectedInnerCut

/-!
Actual states for relative compression.  The original ambient end, whole
root, basepoint, omitted chart point and root germ reference are fixed.
An initial state is produced from the same certified original filled
core.  A least-cost state exists by that paid construction; no conclusion
of inner or outer incompressibility is built into the state or minimizer.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RootNormalCoreState

open SphericalCoreDomains OriginalPLSurfaceCore
open MixedCoreGoal RelativeInnerCoreGoal RetainedChartFillings
open RootNormalSubgroupTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : DecidableEq R3Coordinates := Classical.decEq _

/-- Every datum concerns the one literal `core`.  The root and ambient
end remain fixed when the core changes. -/
structure State (p : SphereThree) (U S R : Set R3Coordinates) (b : S) where
  core : MultiCoreIn U
  connected : IsConnected core.carrier
  root_protected : Protected S core
  root_inside : S ⊆ core.carrier
  normalData : RootNormalSubgroupTransport.Data root_inside core.inside b
  filling : ChartSphereFilling p core.carrier
  germ : ∃ V : Set R3Coordinates, IsOpen V ∧ S ⊆ V ∧ core.carrier ∩ V = R ∩ V

variable {p : SphereThree} {U S R : Set R3Coordinates} {b : S}

theorem State.root_connected (s : State p U S R b) : IsConnected S := by
  obtain ⟨j, hj, _⟩ := s.root_protected
  exact hj ▸ isConnected_connectedComponentComplex_space (boundaryComplex 3 s.core.complex) j

/-- The subgroup's epimorphism gives the literal whole-core epimorphism
at every basepoint in this same core. -/
theorem State.all_basepoints_surjective (s : State p U S R b) :
    ∀ x : s.core.carrier, Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion s.core.inside) x) := by
  have hpc := SimplicialComplex.isPathConnected_geometricSpace s.core.complex s.connected
  letI : PathConnectedSpace s.core.carrier := isPathConnected_iff_pathConnectedSpace.mp hpc
  let f := ContinuousMap.inclusion s.core.inside
  let x₀ := Set.inclusion s.root_inside b
  have honto : Function.Surjective (FundamentalGroup.map f x₀) := by
    intro y
    obtain ⟨a, ha⟩ := s.normalData.onto_end y
    exact ⟨a.val, ha⟩
  intro x
  exact FinitePathCarrierGroups.surjective_at_other_basepoint f
    (PathConnectedSpace.somePath x₀ x) honto

/-- A proper essential disk and its actual root-avoiding thickening are
outputs of failure of inner incompressibility. -/
theorem State.exists_raw_inner_cut (s : State p U S R b)
    (hnot : ¬ InnerIncompressible s.core) :
    Nonempty (RootProtectedInnerCut.Cut S s.core) :=
  RootProtectedInnerCut.exists_cut (by simp [R3Coordinates])
    S s.core s.connected s.root_protected hnot

theorem compose_germs {A B C S : Set R3Coordinates}
    (hAB : ∃ V, IsOpen V ∧ S ⊆ V ∧ A ∩ V = B ∩ V)
    (hBC : ∃ W, IsOpen W ∧ S ⊆ W ∧ B ∩ W = C ∩ W) :
    ∃ V, IsOpen V ∧ S ⊆ V ∧ A ∩ V = C ∩ V := by
  obtain ⟨V, hV, hSV, hgV⟩ := hAB
  obtain ⟨W, hW, hSW, hgW⟩ := hBC
  refine ⟨V ∩ W, hV.inter hW, subset_inter hSV hSW, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxV, hxW⟩
    exact ⟨(hgW.subset ⟨(hgV.subset ⟨hx, hxV⟩).1, hxW⟩).1, hxV, hxW⟩
  · rintro ⟨hx, hxV, hxW⟩
    exact ⟨(hgV.symm.subset ⟨(hgW.symm.subset ⟨hx, hxW⟩).1, hxV⟩).1, hxV, hxW⟩

def Minimal (s : State p U S R b) : Prop :=
  ∀ t : State p U S R b, cost s.core ≤ cost t.core

/-- Only the actual initial state is needed for nonemptiness.  This
minimum is over cores in the same fixed root/end problem. -/
theorem exists_minimal (s₀ : State p U S R b) :
    ∃ s : State p U S R b, Minimal s := by
  let P : ℕ → Prop := fun k => ∃ s : State p U S R b, cost s.core = k
  have hP : ∃ k, P k := ⟨cost s₀.core, s₀, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hP
  refine ⟨s, ?_⟩
  intro t
  have hn : Nat.find hP ≤ cost t.core := Nat.find_min' hP ⟨t, rfl⟩
  rw [hs]
  exact hn

/-- A shrinking step records the actual inclusion and the exact inverse
image of the old subgroup.  Step producers must prove all these fields. -/
structure RestrictionStep (s : State p U S R b) where
  next : State p U S R b
  inside : next.core.carrier ⊆ s.core.carrier
  inclusion_injective : Function.Injective
    (FundamentalGroup.map (ContinuousMap.inclusion inside)
      (Set.inclusion next.root_inside b))
  subgroup_exact : next.normalData.subgroup = s.normalData.subgroup.comap
    (FundamentalGroup.map (ContinuousMap.inclusion inside)
      (Set.inclusion next.root_inside b))
  cost_lt : cost next.core < cost s.core

end RauzyN4.RootNormalCoreState

namespace RauzyN4.OriginalNormalOuterFilledCore

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents
open OriginalRelativeLayerSource OriginalClosedSideGeometry OriginalLayerPolyhedron
open RootNormalCoreState
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {n : ℕ} {i : Index O}
  {x : rootCoordinates (sequence O hO p hp n) i}

/-- The initial state reuses exactly `d.core` and the actual coordinate
transport of `d.normalData`. -/
def Result.toRootNormalState
    (d : Result O hO p hp n i (coordinateRootMap _ i x)) :
    State p (endCoordinates (sequence O hO p hp n) i)
      (rootCoordinates (sequence O hO p hp n) i)
      (coordinateCarrier (sequence O hO p hp n)
        (sequence O hO p hp d.sourceStage) i) x where
  core := d.core
  connected := d.rooted.connected
  root_protected := d.rooted.root_protected
  root_inside := d.whole_root_subset
  normalData := d.coordinateNormalData
  filling := d.filling
  germ := d.original_root_germ

theorem Result.toRootNormalState_core
    (d : Result O hO p hp n i (coordinateRootMap _ i x)) :
    d.toRootNormalState.core = d.core := rfl

theorem Result.exists_minimal_root_normal_state
    (d : Result O hO p hp n i (coordinateRootMap _ i x)) :
    ∃ s : State p (endCoordinates (sequence O hO p hp n) i)
      (rootCoordinates (sequence O hO p hp n) i)
      (coordinateCarrier (sequence O hO p hp n)
        (sequence O hO p hp d.sourceStage) i) x,
        Minimal s :=
  exists_minimal d.toRootNormalState

end RauzyN4.OriginalNormalOuterFilledCore
