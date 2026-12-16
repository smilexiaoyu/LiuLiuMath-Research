import RauzyN4.OriginalFaithfulEndSystem
import RauzyN4.OriginalFaithfulTailFinitePresentation

/-!
Actual boundary-to-tail isomorphisms along the recursively produced
original end system. The closed tails are literal closures inside O.
The chosen boundary surfaces and all maps are in the original sphere.
No product recognition or end-group transition isomorphism is claimed.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalRelativeLayerSource
open OriginalRootNormalMinimalCore OriginalFaithfulTailCollar
open GeometricEngulfingGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance : DecidableEq R3Coordinates := Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

def System.newIndex (d : System O hO p hp) (j : ℕ) (i : Index O) :
    ConnectedComponents (boundaryComplex 3 (d.core j i).state.core.complex).space :=
  (exists_original_tail_equivalence (d.core j i)).choose

theorem System.new_disjoint_root (d : System O hO p hp) (j : ℕ) (i : Index O) :
    Disjoint (boundary (d.core j i) (d.newIndex j i))
      (rootCoordinates (sequence O hO p hp (d.stage j)) i) :=
  (exists_original_tail_equivalence (d.core j i)).choose_spec.choose

theorem System.frontier_eq_root_union_new (d : System O hO p hp) (j : ℕ) (i : Index O) :
    frontier (d.core j i).state.core.carrier =
      rootCoordinates (sequence O hO p hp (d.stage j)) i ∪
        boundary (d.core j i) (d.newIndex j i) :=
  (exists_original_tail_equivalence (d.core j i)).choose_spec.choose_spec.1

def System.newSurface (d : System O hO p hp) (j : ℕ) (i : Index O) : Set SphereThree :=
  coordinateChart p '' boundary (d.core j i) (d.newIndex j i)

def System.closedTail (d : System O hO p hp) (j : ℕ) (i : Index O) : Set SphereThree :=
  (Subtype.val : O → SphereThree) ''
    closure ((Subtype.val : O → SphereThree) ⁻¹' d.tail j i)

theorem System.closedTail_eq (d : System O hO p hp) (j : ℕ) (i : Index O) :
    d.closedTail j i = d.tail j i ∪ d.newSurface j i :=
  original_tailClosure_eq (d.core j i) (d.newIndex j i) (d.new_disjoint_root j i)

def System.newBoundaryInclusion (d : System O hO p hp) (j : ℕ) (i : Index O) :
    C(d.newSurface j i, d.closedTail j i) :=
  originalBoundaryInclusion (d.core j i) (d.newIndex j i) (d.new_disjoint_root j i)

theorem System.new_boundary_bijective (d : System O hO p hp) (j : ℕ) (i : Index O)
    (x : d.newSurface j i) :
    Function.Bijective (FundamentalGroup.map (d.newBoundaryInclusion j i) x) :=
  original_boundary_bijective (d.core j i) (d.newIndex j i)
    (d.frontier_eq_root_union_new j i) (d.new_disjoint_root j i) x

theorem System.closed_tail_finitelyPresented (d : System O hO p hp) (j : ℕ) (i : Index O)
    (x : d.closedTail j i) : Group.IsFinitelyPresented (FundamentalGroup (d.closedTail j i) x) :=
  original_tail_finitelyPresented (d.core j i) x

theorem System.closedTail_subset_branch (d : System O hO p hp) (j : ℕ) (i : Index O) :
    d.closedTail j i ⊆ closedEndBranch (sequence O hO p hp (d.stage j)) i := by
  have hs : closure ((Subtype.val : O → SphereThree) ⁻¹' d.tail j i) ⊆
      (Subtype.val : O → SphereThree) ⁻¹'
        closedEndBranch (sequence O hO p hp (d.stage j)) i :=
    closure_minimal (Set.preimage_mono sdiff_subset)
      (closedEndBranch_isClosed_in_original_domain _ i)
  rintro x ⟨y, hy, rfl⟩
  exact hs hy

theorem System.closedTail_later_subset_tail (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) : d.closedTail k i ⊆ d.tail j i :=
  (d.closedTail_subset_branch k i).trans (d.later_branch_subset_tail hjk i)

theorem System.closedTail_antitone (d : System O hO p hp) (i : Index O) :
    Antitone (fun j => d.closedTail j i) := by
  intro j k hjk
  exact Set.image_mono (closure_mono (Set.preimage_mono (d.tail_antitone i hjk)))

/-- Closed tails, including their newly added boundary surface, escape
every compact set. One threshold works for the entire finite end family. -/
theorem System.closed_tails_eventually_avoid_compact (d : System O hO p hp)
    (K : Set SphereThree) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ j : ℕ, ∀ k : ℕ, j ≤ k → ∀ i : Index O, Disjoint K (d.closedTail k i) := by
  obtain ⟨j, hj⟩ := sequence_compact_cofinal O hO p hp K hK hKO
  refine ⟨j, ?_⟩
  intro k hjk i
  apply Set.disjoint_left.mpr
  intro x hx ht
  exact (branchSubsetExterior _ i (d.closedTail_subset_branch k i ht)).2
    (interior_mono (sequence_mono O hO p hp (hjk.trans (d.index_le_stage k))) (hj hx))

theorem System.new_surface_subset_original (d : System O hO p hp) (j : ℕ) (i : Index O) :
    d.newSurface j i ⊆ d.original j i := by
  apply Set.image_mono
  intro x hx
  exact (EssentialDiskGoal.boundaryComponentInclusion
    (d.core j i).state.core.complex (d.newIndex j i) ⟨x, hx⟩).property

theorem System.new_surfaces_pairwise_disjoint (d : System O hO p hp) (i : Index O) :
    Pairwise (fun j k => Disjoint (d.newSurface j i) (d.newSurface k i)) := by
  intro j k hne
  exact (d.original_pairwise_disjoint i hne).mono
    (d.new_surface_subset_original j i) (d.new_surface_subset_original k i)

/-- Full original-input consumer: the actual system and every boundary
map are produced, together with closed-tail cofinality. -/
theorem original_terminal_boundary_system
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ d : System O hO p hp,
      (∀ j i, ∀ x : d.newSurface j i,
        Function.Bijective (FundamentalGroup.map (d.newBoundaryInclusion j i) x)) ∧
      (∀ i, Antitone (fun j => d.closedTail j i)) ∧
      (∀ (K : Set SphereThree), IsCompact K → K ⊆ O →
        ∃ j : ℕ, ∀ k : ℕ, j ≤ k → ∀ i : Index O, Disjoint K (d.closedTail k i)) := by
  obtain ⟨d⟩ := exists_system O hO p hp hSF hno
  exact ⟨d, d.new_boundary_bijective, d.closedTail_antitone,
    d.closed_tails_eventually_avoid_compact⟩

open R148ActualSphereCompactification CapLeafTailConfinement FiniteCapDecomposition

def LeafData {O : Set SphereThree} (t : CapTree O) (hp : Oᶜ.Nonempty)
    (i : Fin t.leaves.length) : Prop :=
  CompletionBoundaryCharts.HasBoundaryCompletion (leafDomain t i) ∨
    Nonempty (System (leafDomain t i) (leafControl t i) (leafPole t hp i)
      (leafPole_outside t hp i))

theorem each_actual_leaf {O : Set SphereThree} (t : CapTree O) (hp : Oᶜ.Nonempty)
    (i : Fin t.leaves.length) : LeafData t hp i := by
  by_cases h : BallEngulfing (leafDomain t i) (leafPole t hp i)
  · exact Or.inl (OriginalBallUnionCertified.original_frozen_boundary_completion
      (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i)
      (OriginalEngulfingExhaustion.exhaustion _ (leafControl t i) _
        (leafPole_outside t hp i) h))
  · exact Or.inr (exists_system _ (leafControl t i) _ (leafPole_outside t hp i)
      (t.leaf_domains _ (List.get_mem t.leaves i)).2 h)

open GlobalPairEmbedding GlobalSafeRemainder

theorem actual_n4_faithful_end_systems (q : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) (x : stablePlane)
    (hx : x ∈ interior (carrier A)) :
    let U := planeToSphere '' pathComponentIn (interior (carrier A)) x
    ∃ (t : CapTree U) (hp : Uᶜ.Nonempty), ∀ i : Fin t.leaves.length, LeafData t hp i := by
  let U := planeToSphere '' pathComponentIn (interior (carrier A)) x
  obtain ⟨t⟩ := exists_finite_cap_tree U (actual_component_controlled q A hA x hx)
  have hp : Uᶜ.Nonempty := by
    refine ⟨infinity, ?_⟩
    rintro ⟨y, _, he⟩
    exact planeToSphere_ne_infinity y he
  exact ⟨t, hp, each_actual_leaf t hp⟩

end RauzyN4.OriginalFaithfulEndSystem
