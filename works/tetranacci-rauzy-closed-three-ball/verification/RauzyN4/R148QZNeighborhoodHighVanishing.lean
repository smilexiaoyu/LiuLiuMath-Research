import RauzyN4.R148ActualPunctureH2
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldCompactHomology

/-! High-degree vanishing from actual open neighborhoods in the ambient S³.

This proof makes no covering-dimension assertion about the boundary.
For an actual proper open V in S³, the compact-complement relative group
H_(j+1)(S³,V) vanishes for j ≥ 3. The pair sequence therefore makes
H_j(V) → H_j(S³) injective. That same map factors through the actual sphere
minus a point of its complement, which is homeomorphic to R³, and is zero.
The actual injective Q/Z UCT and all-neighborhood colimit then give the
high-degree neighborhood vanishing. The final puncture passage uses the
already constructed actual interleaving and finite singular-chain support.
-/

noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
open scoped ContinuousMap
namespace RauzyN4.R148QZNeighborhoodHighVanishing

open R148BoundaryAbsoluteHomology R148ActualSphereCompactification
open R148InjectiveHomologyDual R148PunctureNeighborhoodCohomology
open R148SphereNeighborhoodCompactCohomology (subsetEmbedding)
open BoundaryPunctureExhaustion R148NeighborhoodAmbientTransport
open R148PunctureCohomologyInterleaving R148PunctureHomologyExhaustion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The actual compact complement supplies the high-degree relative
vanishing, using only the existing three-dimensional sphere charts. -/
theorem openSphere_relativeHigh_subsingleton (V : Set SphereThree) (hV : IsOpen V)
    (j : ℕ) (hj : 3 ≤ j) :
    Subsingleton (integralRelativeHomology (j + 1) V) := by
  have h := integralRelativeHomology_subsingleton_of_finrank_lt
    (E := EuclideanSpace ℝ (Fin 3)) (X := SphereThree)
    (j + 1) (by simpa using (show 3 < j + 1 by omega))
    Vᶜ hV.isClosed_compl.isCompact
  simpa only [compl_compl] using h

/-- The actual deleted-point sphere is the existing stereographic R³. -/
theorem puncturedSphere_positiveHomology_subsingleton (p : SphereThree)
    (j : ℕ) (hj : j ≠ 0) :
    Subsingleton (integralSingularHomology j ({p}ᶜ : Set SphereThree)) := by
  letI := integralSingularHomology_subsingleton_of_contractible
    j hj (EuclideanSpace ℝ (Fin 3))
  let e := integralSingularHomologyHomotopyEquiv j
    (R148ActualSphereCompactification.spherePunctureHomeomorph p).toHomotopyEquiv
  exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

/-- Every actual sphere open set omitting a point has zero singular
homology in degrees at least three. No compactum dimension bound is used. -/
theorem properOpenSphere_integralHigh_subsingleton
    (V : Set SphereThree) (hV : IsOpen V) (p : SphereThree) (hp : p ∉ V)
    (j : ℕ) (hj : 3 ≤ j) : Subsingleton (integralSingularHomology j V) := by
  letI := openSphere_relativeHigh_subsingleton V hV j hj
  letI := puncturedSphere_positiveHomology_subsingleton p j (by omega)
  have hVp : V ⊆ ({p}ᶜ : Set SphereThree) := by
    intro x hx hxp
    exact hp ((mem_singleton_iff.mp hxp) ▸ hx)
  let f : C(V, ({p}ᶜ : Set SphereThree)) := ContinuousMap.inclusion hVp
  let g : C(({p}ᶜ : Set SphereThree), SphereThree) := singularSubspaceInclusion _
  have hfactor : g.comp f = singularSubspaceInclusion V := by
    apply ContinuousMap.ext
    intro x
    rfl
  have hz (a : integralSingularHomology j V) : a = 0 := by
    have hmap : integralSingularHomologyMap j (singularSubspaceInclusion V) a = 0 := by
      have hf : integralSingularHomologyMap j f a = 0 := Subsingleton.elim _ _
      have hc := LinearMap.congr_fun (integralSingularHomologyMap_comp j f g) a
      rw [hfactor] at hc
      exact hc.trans (by rw [LinearMap.comp_apply, hf, map_zero])
    obtain ⟨b, rfl⟩ := (integralRelative_exact_subspace j V a).mp hmap
    rw [Subsingleton.elim b 0, map_zero]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- The coefficient change is the existing explicit ULift-Z to Z map. -/
theorem properOpenSphere_integerHigh_isZero
    (V : Set SphereThree) (hV : IsOpen V) (p : SphereThree) (hp : p ∉ V)
    (j : ℕ) (hj : 3 ≤ j) : IsZero (IntegerHomology.homology (TopCat.of V) j) := by
  letI := properOpenSphere_integralHigh_subsingleton V hV p hp j hj
  exact (ModuleCat.isZero_of_subsingleton (integralSingularHomology j V)).of_iso
    (R148BoundaryAbsoluteHomology.integerCoefficientIso j V).symm

/-- Actual Q/Z UCT turns the actual integer open-set vanishing into
vanishing of the unchanged singular cohomology group. -/
theorem properOpenSphere_qzHigh_isZero
    (V : Set SphereThree) (hV : IsOpen V) (p : SphereThree) (hp : p ∉ V)
    (j : ℕ) (hj : 3 ≤ j) : IsZero (qzSingularCohomology (TopCat.of V) j) :=
  (qzSingularCohomology_isZero_iff (TopCat.of V) j).mpr
    (properOpenSphere_integerHigh_isZero V hV p hp j hj)

/-- Every neighborhood may be genuinely shrunk to omit the specified
missing point; its ordinary high-degree Q/Z cohomology then vanishes. -/
theorem neighborhoodHigh_subsingleton_of_missingPoint
    (K : Set SphereThree) (p : SphereThree) (hp : p ∉ K)
    (j : ℕ) (hj : 3 ≤ j) :
    Subsingleton (NeighborhoodCohomology (subsetEmbedding K) j) := by
  have hz (z : NeighborhoodCohomology (subsetEmbedding K) j) : z = 0 := by
    obtain ⟨U, x, rfl⟩ := exists_representative (subsetEmbedding K) j z
    let V : AmbientNeighborhood (subsetEmbedding K) :=
      { carrier := U.carrier ∩ ({p}ᶜ : Set SphereThree)
        isOpen := U.isOpen.inter isOpen_compl_singleton
        contains := by
          rintro _ ⟨a, rfl⟩
          refine ⟨U.contains ⟨a, rfl⟩, ?_⟩
          intro hap
          exact hp ((mem_singleton_iff.mp hap) ▸ a.property) }
    have hUV : U ≤ V := inter_subset_left
    have hpV : p ∉ V.carrier := fun h => h.2 (mem_singleton p)
    letI : Subsingleton (neighborhoodFamily (subsetEmbedding K) j V) :=
      ModuleCat.subsingleton_of_isZero (properOpenSphere_qzHigh_isZero
        V.carrier V.isOpen p hpV j hj)
    have hx : restriction (subsetEmbedding K) j U V hUV x = 0 := Subsingleton.elim _ _
    exact (ofNeighborhood_eq_zero_iff (subsetEmbedding K) j U x).mpr ⟨V, hUV, hx⟩
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- In particular every proper compactum has the required high-degree
actual-neighborhood vanishing; closedness is not needed for this lemma. -/
theorem properSphereSubset_neighborhoodHigh_subsingleton
    (K : Set SphereThree) (hK : K ≠ univ) (j : ℕ) (hj : 3 ≤ j) :
    Subsingleton (NeighborhoodCohomology (subsetEmbedding K) j) := by
  have hex : ∃ p, p ∉ K := by
    by_contra h
    apply hK
    apply Set.eq_univ_of_forall
    intro p
    by_contra hp
    exact h ⟨p, hp⟩
  obtain ⟨p, hp⟩ := hex
  exact neighborhoodHigh_subsingleton_of_missingPoint K p hp j hj

/-- A literal closed puncture truncation omits its specified deleted point. -/
theorem sphereClosedNeighborhoodHigh_subsingleton (p : BoundarySpace) (n j : ℕ)
    (hj : 3 ≤ j) : Subsingleton (SphereClosedNeighborhoodCohomology p n j) :=
  neighborhoodHigh_subsingleton_of_missingPoint (sphereClosedStage p n)
    (boundaryToSphere p)
    (R148ActualPunctureH2.deletedPoint_not_mem_sphereClosedStage p n) j hj

theorem sphereClosedNeighborhoodHigh_eventualZero (p : BoundarySpace) (j : ℕ)
    (hj : 3 ≤ j) : EventualSphereClosedNeighborhoodZero p j := by
  intro n
  refine ⟨n, le_rfl, ?_⟩
  letI := sphereClosedNeighborhoodHigh_subsingleton p n j hj
  apply LinearMap.ext
  intro a
  exact Subsingleton.elim _ _

theorem actualPunctureHigh_eventualQZRestrictionZero (p : BoundarySpace) (j : ℕ)
    (hj : 3 ≤ j) : EventualQZRestrictionZero p j :=
  eventualQZRestrictionZero_of_eventualCompactNeighborhoodZero p j
    (eventualCompactNeighborhoodZero_of_sphere p j
      (sphereClosedNeighborhoodHigh_eventualZero p j hj))

/-- Actual integer homology of every actual boundary puncture vanishes
in every degree at least three, through the original finite-chain system. -/
theorem actualPunctureHigh_isZero (p : BoundarySpace) (j : ℕ) (hj : 3 ≤ j) :
    IsZero (IntegerHomology.homology (TopCat.of (puncture p)) j) := by
  cases j with
  | zero => omega
  | succ d =>
    exact positive_homology_isZero_of_eventualHomologyZero p d
      ((eventualHomologyZero_iff_eventualQZRestrictionZero p (d + 1)).mpr
        (actualPunctureHigh_eventualQZRestrictionZero p (d + 1) hj))

end RauzyN4.R148QZNeighborhoodHighVanishing
