import RauzyN4.OriginalOuterFilledCore
import RauzyN4.OriginalIrreducibleCoreCertified

/-! Actual quantified original-end consumers of cross-stage filling and
minimum-cost exterior saturation. The final core generates the original
closed end at every original point and has whole-core sphere filling.
Neither faithfulness nor global boundary completion is asserted. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalOuterFilledCertified
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents OriginalLayerPolyhedron
open OriginalRelativeLayerSource OriginalRetractiveLayer PolyhedralGeneratorGoal
open RelativeNeighborhoodGoal OriginalNeighborhoodGoal RelativeCavityPL
open OriginalClosedSideGeometry MixedCoreGoal RelativeOuterMinimal
open OriginalOuterFilledCore GeometricEngulfingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

def endSeed (C D : EndSurfaceCore O hO p) (i : Index O) (b : coordinateCarrier C D i)
    (d : Reduction C D i b) (R : Realization d.data)
    (N : Neighborhood R.carrier d.source.carrier univ)
    (H : Filled d.source.carrier N.complex) : MultiCoreIn (endCoordinates C i) := {
  complex := H.complex
  finite_faces := H.finite_faces
  manifold := H.manifold
  inside := fun x hx => OriginalCompactLayer.carrier_in_earlier_branch C D i
    ((OriginalCavityCore.core C D i b d R N H).inside hx)
}

def Upgrade (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree)
    (hp : p ∉ O) (m n : ℕ) (i : Index O)
    (b : coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp n) i)
    (d : Reduction (sequence O hO p hp m) (sequence O hO p hp n) i b)
    (R : Realization d.data) (N : Neighborhood R.carrier d.source.carrier univ)
    (H : Filled d.source.carrier N.complex) : Prop :=
  ∃ (k : ℕ) (A : MultiCoreIn (endCoordinates (sequence O hO p hp m) i)),
    n ≤ k ∧ m < k ∧
    RootedExpansion (rootCoordinates (sequence O hO p hp m) i)
      (endSeed _ _ i b d R N H) A ∧
    OuterIncompressible (by simp [R3Coordinates]) A ∧
    cost A ≤ cost (OriginalNeighborhoodGoal.core _ _ i b d R N) ∧
    A.carrier ⊆ coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp k) i ∧
    RetainedChartFillings.ChartSphereFilling p A.carrier ∧
    ∀ x : coordinateChart p '' A.carrier,
      Function.Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion (original_inside (sequence O hO p hp m) i A)) x)

theorem upgrade_repaired
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m n : ℕ) (hmn : m < n) (i : Index O)
    (hfill : OriginalSphereConfinementGoal.TailSphereFilling O hO p
      (sequence O hO p hp m))
    (b : coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp n) i)
    (d : Reduction (sequence O hO p hp m) (sequence O hO p hp n) i b)
    (R : Realization d.data) (N : Neighborhood R.carrier d.source.carrier univ)
    (H : Filled d.source.carrier N.complex)
    (hf : OriginalCavityCore.Facts _ _ i b d R N H) : Upgrade O hO p hp m n i b d R N H := by
  let C := sequence O hO p hp m
  let D := sequence O hO p hp n
  let seed := endSeed C D i b d R N H
  have hsc : IsConnected seed.carrier := hf.1
  have hsp : RelativeInnerCoreGoal.Protected (rootCoordinates C i) seed := hf.2.1
  have hsg : seed.carrier ∩ d.data.neighborhood =
      coordinateCarrier C D i ∩ d.data.neighborhood := by
    calc
      seed.carrier ∩ d.data.neighborhood = d.source.carrier ∩ d.data.neighborhood :=
        OriginalCavityCore.root_germ C D i b d R N H
      _ = _ := congrArg (fun K : Set R3Coordinates => K ∩ d.data.neighborhood) d.source_eq
  obtain ⟨k, A, hnk, hmk, hA, hout, hcost, hlayer, hAf⟩ :=
    exists_outer_filled O hO p hp m n hmn i hfill seed hsc hsp
      d.data.neighborhood d.data.neighborhood_open d.data.root_inside hsg
  refine ⟨k, A, hnk, hmk, hA, hout, hcost.trans hf.2.2.1, hlayer, hAf, ?_⟩
  have hsub : RelativeCavityOriginal.original C D i b d R N ⊆
      coordinateChart p '' A.carrier := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hA.subset (H.space_eq.symm.subset hy), rfl⟩
  have hpA : IsPathConnected (coordinateChart p '' A.carrier) :=
    (SimplicialComplex.isPathConnected_geometricSpace A.complex hA.connected).image
      (coordinateChart_open p).continuous
  letI : PathConnectedSpace (coordinateChart p '' A.carrier) :=
    isPathConnected_iff_pathConnectedSpace.mp hpA
  obtain ⟨a, ha⟩ := (OriginalCavityCore.original_pathConnected C D i b d R N H).nonempty
  let a₀ : RelativeCavityOriginal.original C D i b d R N := ⟨a, ha⟩
  let j := ContinuousMap.inclusion hsub
  let f := ContinuousMap.inclusion (original_inside C i A)
  have hs : Function.Surjective (FundamentalGroup.map f (j a₀)) := by
    intro g
    obtain ⟨u, hu⟩ := hf.2.2.2.2 a₀ g
    refine ⟨FundamentalGroup.map j a₀ u, ?_⟩
    exact (congrArg (fun h => h u)
      (LiteralDeformationMaps.original_kernel_triangle j f a₀)).trans hu
  intro x
  exact FinitePathCarrierGroups.surjective_at_other_basepoint f
    (PathConnectedSpace.somePath (j a₀) x) hs

def DomainData (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree)
    (hp : p ∉ O) (M : ℕ) : Prop :=
  ∀ m : ℕ, M ≤ m → ∃ N : ℕ, m < N ∧ ∀ n : ℕ, N ≤ n → ∀ i : Index O,
    let C := sequence O hO p hp m
    let D := sequence O hO p hp n
    ∀ b : coordinateCarrier C D i,
      ∃ (d : Reduction C D i b) (R : Realization d.data)
        (T : Neighborhood R.carrier d.source.carrier univ)
        (H : Filled d.source.carrier T.complex),
        OriginalCavityCore.Facts C D i b d R T H ∧
        OriginalRetainedLayerGoal.RetainedOriginalData C D i b d.toRetained.toReduction ∧
        Upgrade O hO p hp m n i b d R T H

/-- Fully original quantifiers. The only assumptions are the original
controlled domain, chartwise filling, omitted point, and non-engulfing
branch. All later supporting stages and final actual cores are produced. -/
theorem original_terminal_outer_filled
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ M : ℕ, DomainData O hO p hp M := by
  obtain ⟨M₀, _, hconf⟩ := OriginalGeometricConfinement.eventual_geometric_anchor O hO p hp hno
  obtain ⟨M₁, hM₁⟩ := OriginalIrreducibleCoreCertified.original_terminal_core_repair O hO p hp hSF hno
  refine ⟨max M₀ M₁, ?_⟩
  intro m hm
  have hm₀ : M₀ ≤ m := (le_max_left _ _).trans hm
  have hm₁ : M₁ ≤ m := (le_max_right _ _).trans hm
  obtain ⟨N, hmN, hN⟩ := hM₁ m hm₁
  refine ⟨N, hmN, ?_⟩
  intro n hn i
  dsimp only
  intro b
  obtain ⟨d, R, T, H, hf, hr⟩ := hN n hn i b
  have ht := OriginalTerminalTailFilling.tail_filling_of_confined O hO p hp hSF
    (sequence O hO p hp m) (hconf m hm₀)
  exact ⟨d, R, T, H, hf, hr,
    upgrade_repaired O hO p hp m n (lt_of_lt_of_le hmN hn) i ht b d R T H hf⟩

open R148ActualSphereCompactification CapLeafTailConfinement

def LeafData {O : Set SphereThree} (t : CapTree O) (hp : Oᶜ.Nonempty)
    (i : Fin t.leaves.length) (M : ℕ) : Prop :=
  CompletionBoundaryCharts.HasBoundaryCompletion (leafDomain t i) ∨
    DomainData (leafDomain t i) (leafControl t i) (leafPole t hp i)
      (leafPole_outside t hp i) M

/-- Every actual leaf is either already completed by the paid engulfing
branch or has the newly produced original outer-incompressible filled cores. -/
theorem each_actual_leaf {O : Set SphereThree} (t : CapTree O) (hp : Oᶜ.Nonempty)
    (i : Fin t.leaves.length) : ∃ M : ℕ, LeafData t hp i M := by
  by_cases h : BallEngulfing (leafDomain t i) (leafPole t hp i)
  · exact ⟨0, Or.inl (OriginalBallUnionCertified.original_frozen_boundary_completion
      (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i)
      (OriginalEngulfingExhaustion.exhaustion _ (leafControl t i) _
        (leafPole_outside t hp i) h))⟩
  · have hSF : ChartwiseSphereFilling (leafDomain t i) :=
      (t.leaf_domains _ (List.get_mem t.leaves i)).2
    obtain ⟨M, hM⟩ := original_terminal_outer_filled
      _ (leafControl t i) _ (leafPole_outside t hp i) hSF h
    exact ⟨M, Or.inr hM⟩

/-- Only the early threshold M is uniform across the actual finite leaf
set. The later capture N and supporting stage k keep their stated dependence
on the original parameters; no monotone cofinal family is asserted. -/
theorem one_stage_all_actual_leaves {O : Set SphereThree}
    (t : CapTree O) (hp : Oᶜ.Nonempty) :
    ∃ M : ℕ, ∀ i : Fin t.leaves.length, LeafData t hp i M := by
  choose threshold hthreshold using each_actual_leaf t hp
  refine ⟨Finset.univ.sup threshold, ?_⟩
  intro i
  rcases hthreshold i with hc | hd
  · exact Or.inl hc
  · exact Or.inr (fun m hm =>
      hd m ((Finset.le_sup (f := threshold) (Finset.mem_univ i)).trans hm))

open GlobalPairEmbedding GlobalSafeRemainder

/-- The new whole-core result is consumed at every actual capped leaf of
the same original n4 component, with one common early threshold. -/
theorem actual_n4_outer_filled_cores (q : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) (x : stablePlane)
    (hx : x ∈ interior (carrier A)) :
    let U := planeToSphere '' pathComponentIn (interior (carrier A)) x
    ∃ (t : CapTree U) (hp : Uᶜ.Nonempty) (M : ℕ),
      ∀ i : Fin t.leaves.length, LeafData t hp i M := by
  let U := planeToSphere '' pathComponentIn (interior (carrier A)) x
  obtain ⟨t⟩ := exists_finite_cap_tree U (actual_component_controlled q A hA x hx)
  have hp : Uᶜ.Nonempty := by
    refine ⟨infinity, ?_⟩
    rintro ⟨y, _, he⟩
    exact planeToSphere_ne_infinity y he
  obtain ⟨M, hM⟩ := one_stage_all_actual_leaves t hp
  exact ⟨t, hp, M, hM⟩

end RauzyN4.OriginalOuterFilledCertified
