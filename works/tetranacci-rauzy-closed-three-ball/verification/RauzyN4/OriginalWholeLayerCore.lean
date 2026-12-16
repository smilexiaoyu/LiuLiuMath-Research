import RauzyN4.OriginalOuterFilledCertified

/-! Outer filling with the ENTIRE original finite layer retained.  This
stronger seed condition makes compact capture compatible with later steps.
The common support stage is chosen for all actual end labels at once. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalWholeLayerCore
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalClosedSideGeometry OriginalSphereConfinementGoal OriginalLayerRootGerm
open OriginalIncompressibleEndSurfaces OriginalEndPi1Goal OriginalLayerMaps
open MixedCoreGoal RelativeInnerCoreGoal RelativeOuterMinimal OriginalOuterFilledCore
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

/-- Reambient the produced original layer, keeping its literal carrier,
connectedness and protected original boundary component. -/
theorem exists_end_seed (C D : EndSurfaceCore O hO p) (hp : p ∉ O)
    (hCD : C.carrier ⊆ interior D.carrier) (i : Index O) :
    ∃ seed : MultiCoreIn (endCoordinates C i),
      IsConnected seed.carrier ∧ seed.carrier = coordinateCarrier C D i ∧
      coordinateChart p '' seed.carrier = OriginalCompactLayer.carrier C D i ∧
      Protected (rootCoordinates C i) seed := by
  obtain ⟨N, hconn, heq, him, hroot⟩ :=
    exists_original_protected_source C D hp hCD i
  let seed : MultiCoreIn (endCoordinates C i) := {
    complex := N.complex
    finite_faces := N.finite_faces
    manifold := N.manifold
    inside := fun x hx => OriginalCompactLayer.carrier_in_earlier_branch C D i (N.inside hx)
  }
  exact ⟨seed, hconn, heq, him, hroot⟩

/-- All claims concern the same enlarged finite PL manifold. -/
theorem one_end
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m n : ℕ) (hmn : m < n) (i : Index O)
    (hfill : TailSphereFilling O hO p (sequence O hO p hp m))
    (hcap : LayerCapture (sequence O hO p hp m) (sequence O hO p hp n) i) :
    ∃ (k : ℕ) (seed A : MultiCoreIn (endCoordinates (sequence O hO p hp m) i)),
      n ≤ k ∧ seed.carrier = coordinateCarrier (sequence O hO p hp m)
        (sequence O hO p hp n) i ∧
      RootedExpansion (rootCoordinates (sequence O hO p hp m) i) seed A ∧
      OuterIncompressible (by simp [R3Coordinates]) A ∧ cost A ≤ cost seed ∧
      A.carrier ⊆ coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp k) i ∧
      RetainedChartFillings.ChartSphereFilling p A.carrier ∧
      ∀ x : coordinateChart p '' A.carrier,
        Function.Surjective (FundamentalGroup.map
          (ContinuousMap.inclusion (original_inside (sequence O hO p hp m) i A)) x) := by
  let C := sequence O hO p hp m
  let D := sequence O hO p hp n
  obtain ⟨seed, hconn, heq, him, hroot⟩ :=
    exists_end_seed C D hp (OriginalLayerExhaustion.strict_nested O hO p hp hmn) i
  obtain ⟨k, A, hnk, _, hA, hout, hcost, hsupport, hAf⟩ :=
    exists_outer_filled O hO p hp m n hmn i hfill seed hconn hroot
      univ isOpen_univ (subset_univ _) (by rw [heq])
  refine ⟨k, seed, A, hnk, heq, hA, hout, hcost, hsupport, hAf, ?_⟩
  apply all_original_basepoints_of_expansion C i seed A hA.connected hconn hA.subset
  intro x y
  let b : OriginalCompactLayer.carrier C D i := ⟨x.val, him.subset x.property⟩
  let j := ContinuousMap.inclusion him.symm.subset
  obtain ⟨g, hg⟩ := hcap b y
  refine ⟨FundamentalGroup.map j b g, ?_⟩
  have ht (u : FundamentalGroup (OriginalCompactLayer.carrier C D i) b) :
      FundamentalGroup.map (ContinuousMap.inclusion (original_inside C i seed)) (j b)
        (FundamentalGroup.map j b u) = FundamentalGroup.map (layerToBranch C D i) b u := by
    induction u using Path.Homotopic.Quotient.ind with
    | mk q => rfl
  exact (ht g).trans hg

/-- A common later support stage for the entire finite family of original
ends.  Its candidates retain whole layers, not just finite generator sets. -/
structure Step (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree)
    (hp : p ∉ O) (m n : ℕ) where
  supportStage : ℕ
  stage_le : n ≤ supportStage
  seed : ∀ i : Index O, MultiCoreIn (endCoordinates (sequence O hO p hp m) i)
  core : ∀ i : Index O, MultiCoreIn (endCoordinates (sequence O hO p hp m) i)
  seed_eq : ∀ i, (seed i).carrier = coordinateCarrier
    (sequence O hO p hp m) (sequence O hO p hp n) i
  rooted : ∀ i, RootedExpansion (rootCoordinates (sequence O hO p hp m) i) (seed i) (core i)
  outer : ∀ i, OuterIncompressible (by simp [R3Coordinates]) (core i)
  cost_le : ∀ i, cost (core i) ≤ cost (seed i)
  support : ∀ i, (core i).carrier ⊆ coordinateCarrier
    (sequence O hO p hp m) (sequence O hO p hp supportStage) i
  filling : ∀ i, RetainedChartFillings.ChartSphereFilling p (core i).carrier
  generation : ∀ i, ∀ x : coordinateChart p '' (core i).carrier,
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (original_inside (sequence O hO p hp m) i (core i))) x)

theorem exists_step
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m n : ℕ) (hmn : m < n)
    (hfill : TailSphereFilling O hO p (sequence O hO p hp m))
    (hcap : ∀ i, LayerCapture (sequence O hO p hp m) (sequence O hO p hp n) i) :
    Nonempty (Step O hO p hp m n) := by
  letI := OriginalFiniteEnds.actualComplementFinite O hO
  letI : Fintype (Index O) := Fintype.ofFinite _
  choose k seed A hnk heq hroot hout hcost hsupport hAf hgen using
    fun i => one_end O hO p hp m n hmn i hfill (hcap i)
  let K := max n (Finset.univ.sup k)
  have hk (i : Index O) : k i ≤ K :=
    (Finset.le_sup (f := k) (Finset.mem_univ i)).trans (le_max_right _ _)
  exact ⟨{
    supportStage := K
    stage_le := le_max_left _ _
    seed := seed
    core := A
    seed_eq := heq
    rooted := hroot
    outer := hout
    cost_le := hcost
    support := fun i x hx => OriginalLayerExhaustion.layer_mono_later
      O hO p hp m (hk i) i (hsupport i hx)
    filling := hAf
    generation := hgen
  }⟩

theorem Step.contains {hp : p ∉ O} {m n : ℕ} (d : Step O hO p hp m n) (i : Index O) :
    coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp n) i ⊆ (d.core i).carrier :=
  (d.seed_eq i).symm.subset.trans (d.rooted i).subset

end RauzyN4.OriginalWholeLayerCore
