import RauzyN4.R148PunctureNeighborhoodCohomology
import RauzyN4.R148BoundaryQZCohomology

/-! Comparison for all actual ambient neighborhoods of the whole boundary.

The generic argument uses a genuine neighborhood retraction and the accepted
open-track straight-line homotopy. The whole-boundary instance uses the proved
metric ANR and its original closed inclusion in the stable plane. The colimit
and every restriction map are exactly those in the puncture-neighborhood
module. No ANR assertion for the compact exhaustion stages is used.
-/

noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits

namespace RauzyN4.R148BoundaryNeighborhoodComparison

open R148PunctureNeighborhoodCohomology R148NeighborhoodHomotopy
open R148InjectiveHomologyDual R148QZHomotopy R148BoundaryQZCohomology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

section NormedAmbient

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual neighborhood retraction extends every singular cohomology class. -/
theorem extension_of_neighborhoodRetraction (e : C(X, E))
    (hR : ANR.NeighborhoodRetraction e) (degree : ℕ)
    (a : qzSingularCohomology (TopCat.of X) degree) :
    ∃ (U : AmbientNeighborhood e) (x : neighborhoodFamily e degree U),
      stagePullback e degree U x = a := by
  obtain ⟨N, hN, hNe, r, hr⟩ := hR
  let U : AmbientNeighborhood e := ⟨N, hN, by rintro _ ⟨x, rfl⟩; exact hNe x⟩
  have hrj : r.comp (stageInclusion e U) = ContinuousMap.id X := by
    apply ContinuousMap.ext
    intro x
    exact hr x
  refine ⟨U, qzSingularCohomologyMap degree (TopCat.ofHom r) a, ?_⟩
  change (qzSingularCohomologyMap degree (TopCat.ofHom r) ≫
    qzSingularCohomologyMap degree (TopCat.ofHom (stageInclusion e U))) a = a
  rw [← qzSingularCohomologyMap_comp]
  change qzSingularCohomologyMap degree (TopCat.ofHom (r.comp (stageInclusion e U))) a = a
  rw [hrj]
  change qzSingularCohomologyMap degree (𝟙 (TopCat.of X)) a = a
  rw [qzSingularCohomologyMap_id]
  rfl

/-- If restriction to the retract vanishes, the original class vanishes on
a smaller actual open neighborhood, by a homotopy inside the given one. -/
theorem eventual_zero_of_neighborhoodRetraction (e : C(X, E))
    (hR : ANR.NeighborhoodRetraction e) (degree : ℕ)
    (U : AmbientNeighborhood e) (x : neighborhoodFamily e degree U)
    (hx : stagePullback e degree U x = 0) :
    ∃ (V : AmbientNeighborhood e) (hUV : U ≤ V), restriction e degree U V hUV x = 0 := by
  obtain ⟨N, hN, hNe, r, hr⟩ := hR
  let j : C(X, N) := ⟨fun a => ⟨e a, hNe a⟩, e.continuous.subtype_mk _⟩
  let f : C(N, E) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(N, E) := e.comp r
  let H : f.Homotopy g := linearHomotopy f g
  let T : Set N := trackNeighborhood H.toContinuousMap U.carrier
  have hT : IsOpen T := trackNeighborhood_isOpen H.toContinuousMap U.carrier U.isOpen
  have hjT : Set.range j ⊆ T := by
    apply linear_trackNeighborhood_contains f g (Set.range j)
    · rintro _ ⟨a, rfl⟩
      change e a = e (r ⟨e a, hNe a⟩)
      rw [hr a]
    · rintro _ ⟨a, rfl⟩
      exact U.contains ⟨a, rfl⟩
  let W : Set E := Subtype.val '' T
  have hW : IsOpen W := hN.isOpenEmbedding_subtypeVal.isOpenMap T hT
  have hWN : W ⊆ N := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hWT (w : W) : (⟨w.val, hWN w.property⟩ : N) ∈ T := by
    obtain ⟨z, hz, hzw⟩ := w.property
    have heq : (⟨w.val, hWN w.property⟩ : N) = z := Subtype.ext hzw.symm
    rw [heq]
    exact hz
  have hWU : W ⊆ U.carrier := by
    rintro _ ⟨z, hz, rfl⟩
    exact ((startMap H U.carrier) ⟨z, hz⟩).property
  have heW : Set.range e ⊆ W := by
    rintro _ ⟨a, rfl⟩
    exact ⟨j a, hjT ⟨a, rfl⟩, rfl⟩
  let V : AmbientNeighborhood e := ⟨W, hW, heW⟩
  let ν : C(W, N) :=
    ⟨fun w => ⟨w.val, hWN w.property⟩, continuous_subtype_val.subtype_mk _⟩
  let τ : C(W, T) := ⟨fun w => ⟨ν w, hWT w⟩, ν.continuous.subtype_mk _⟩
  let i : C(X, U.carrier) := stageInclusion e U
  let k : C(W, U.carrier) := (startMap H U.carrier).comp τ
  let rW : C(W, X) := r.comp ν
  have hend : (endMap H U.carrier).comp τ = i.comp rW := by
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    rfl
  have hh : k.Homotopy (i.comp rW) :=
    ((restrictedHomotopy H U.carrier).compContinuousMap τ).cast rfl hend
  have hk : TopCat.ofHom k = IntegerHomology.setInclusion hWU := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro w
    rfl
  have hs : qzSingularCohomologyMap degree (TopCat.ofHom k) =
      qzSingularCohomologyMap degree (TopCat.ofHom i) ≫
        qzSingularCohomologyMap degree (TopCat.ofHom rW) := by
    exact (qzContinuousMap_homotopy hh degree).trans
      (qzSingularCohomologyMap_comp degree (TopCat.ofHom rW) (TopCat.ofHom i))
  refine ⟨V, hWU, ?_⟩
  change qzSingularCohomologyMap degree (IntegerHomology.setInclusion hWU) x = 0
  rw [← hk, hs]
  change qzSingularCohomologyMap degree (TopCat.ofHom rW) (stagePullback e degree U x) = 0
  rw [hx, map_zero]

/-- The canonical comparison itself is bijective; its maps are not replaced. -/
theorem comparison_bijective_of_neighborhoodRetraction (e : C(X, E))
    (hR : ANR.NeighborhoodRetraction e) (degree : ℕ) :
    Function.Bijective (comparison e degree) :=
  ⟨comparison_injective_of_eventual_vanishing e degree
      (eventual_zero_of_neighborhoodRetraction e hR degree),
    comparison_surjective_of_extensions e degree (extension_of_neighborhoodRetraction e hR degree)⟩

/-- Every closed metric-ANR embedding into a real normed space has the
actual neighborhood-colimit comparison in every degree. -/
def comparisonEquiv_of_metricANR (e : C(X, E)) (hX : ANR.MetricANR.{0,0} X)
    (he : IsClosedEmbedding e) (degree : ℕ) :
    NeighborhoodCohomology e degree ≃ₗ[Scalars] qzSingularCohomology (TopCat.of X) degree :=
  LinearEquiv.ofBijective (comparison e degree)
    (comparison_bijective_of_neighborhoodRetraction e (hX E inferInstance e he) degree)

@[simp] theorem comparisonEquiv_of_metricANR_apply (e : C(X, E))
    (hX : ANR.MetricANR.{0,0} X) (he : IsClosedEmbedding e) (degree : ℕ)
    (z : NeighborhoodCohomology e degree) :
    comparisonEquiv_of_metricANR e hX he degree z = comparison e degree z := rfl

end NormedAmbient

section ActualBoundary

/-- The unchanged inclusion of the whole original frontier in the stable plane. -/
def boundaryAmbientInclusion : C(BoundarySpace, stablePlane) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem boundaryAmbientInclusion_isClosedEmbedding : IsClosedEmbedding boundaryAmbientInclusion :=
  IsClosedEmbedding.subtypeVal isClosed_frontier

theorem boundary_neighborhoodRetraction : ANR.NeighborhoodRetraction boundaryAmbientInclusion :=
  BoundaryANR.original_boundary_neighborhood_retraction boundaryAmbientInclusion
    boundaryAmbientInclusion_isClosedEmbedding

/-- Supply linear operations on the existing stable-plane carrier and metric. -/
private def planeSubmodule : Submodule ℝ R4 where
  carrier := stablePlane
  zero_mem' := by simp [stablePlane, total]
  add_mem' := by
    intro x y hx hy
    change total x = 0 at hx
    change total y = 0 at hy
    change total (x + y) = 0
    rw [total_add, hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    change total x = 0 at hx
    change total (a • x) = 0
    rw [total_smul, hx, mul_zero]

private def originalPlaneMetric : MetricSpace stablePlane := inferInstance

local instance planeNormedAddCommGroup : NormedAddCommGroup stablePlane :=
  inferInstanceAs (NormedAddCommGroup planeSubmodule)

local instance planeNormedSpace : NormedSpace ℝ stablePlane :=
  inferInstanceAs (NormedSpace ℝ planeSubmodule)

private theorem planeMetric_unchanged :
    planeNormedAddCommGroup.toMetricSpace = originalPlaneMetric := rfl

abbrev BoundaryNeighborhood := AmbientNeighborhood boundaryAmbientInclusion
abbrev BoundaryNeighborhoodCohomology (degree : ℕ) :=
  NeighborhoodCohomology boundaryAmbientInclusion degree

abbrev boundaryComparison (degree : ℕ) := comparison boundaryAmbientInclusion degree

/-- No hypothesis is supplied at the actual whole-boundary instance. -/
def boundaryComparisonEquiv (degree : ℕ) :
    BoundaryNeighborhoodCohomology degree ≃ₗ[Scalars] BoundaryCohomology degree :=
  comparisonEquiv_of_metricANR boundaryAmbientInclusion BoundaryANR.original_boundary_ANR
    boundaryAmbientInclusion_isClosedEmbedding degree

@[simp] theorem boundaryComparisonEquiv_apply (degree : ℕ)
    (z : BoundaryNeighborhoodCohomology degree) :
    boundaryComparisonEquiv degree z = boundaryComparison degree z := rfl

@[simp] theorem boundaryComparisonEquiv_ofNeighborhood (degree : ℕ)
    (U : BoundaryNeighborhood) (x : neighborhoodFamily boundaryAmbientInclusion degree U) :
    boundaryComparisonEquiv degree (ofNeighborhood boundaryAmbientInclusion degree U x) =
      stagePullback boundaryAmbientInclusion degree U x :=
  comparison_ofNeighborhood boundaryAmbientInclusion degree U x

def boundaryComparisonIso (degree : ℕ) :
    ModuleCat.of Scalars (BoundaryNeighborhoodCohomology degree) ≅ BoundaryCohomology degree :=
  (boundaryComparisonEquiv degree).toModuleIso

/-- All positive degrees except two vanish in the actual neighborhood colimit. -/
theorem boundaryPositiveNeighborhoodIsZero (n : ℕ) (hn : 0 < n) (hn2 : n ≠ 2) :
    IsZero (ModuleCat.of Scalars (BoundaryNeighborhoodCohomology n)) :=
  (boundaryPositiveCohomologyIsZero n hn hn2).of_iso (boundaryComparisonIso n)

theorem boundaryNeighborhoodH1IsZero :
    IsZero (ModuleCat.of Scalars (BoundaryNeighborhoodCohomology 1)) :=
  boundaryH1IsZero.of_iso (boundaryComparisonIso 1)

/-- Every degree-one class on every actual whole-boundary neighborhood dies
on a smaller actual neighborhood, with the original inclusion as transition. -/
theorem boundaryNeighborhoodH1_eventual_zero (U : BoundaryNeighborhood)
    (x : neighborhoodFamily boundaryAmbientInclusion 1 U) :
    ∃ (V : BoundaryNeighborhood) (hUV : U ≤ V),
      restriction boundaryAmbientInclusion 1 U V hUV x = 0 := by
  apply eventual_zero_of_neighborhoodRetraction boundaryAmbientInclusion boundary_neighborhoodRetraction
  letI := ModuleCat.subsingleton_of_isZero boundaryH1IsZero
  exact Subsingleton.elim _ _

/-- The degree-two coordinate is the accepted whole-boundary UCT coordinate
applied to the actual restriction comparison. -/
def boundaryNeighborhoodH2Equiv : BoundaryNeighborhoodCohomology 2 ≃ₗ[ℤ]
    R148InjectiveCogenerator.QZ :=
  (boundaryComparisonEquiv 2).toAddEquiv.toIntLinearEquiv.trans boundaryH2Equiv

@[simp] theorem boundaryNeighborhoodH2Equiv_apply (z : BoundaryNeighborhoodCohomology 2) :
    boundaryNeighborhoodH2Equiv z = boundaryH2Equiv (boundaryComparison 2 z) := rfl

end ActualBoundary

end RauzyN4.R148BoundaryNeighborhoodComparison
