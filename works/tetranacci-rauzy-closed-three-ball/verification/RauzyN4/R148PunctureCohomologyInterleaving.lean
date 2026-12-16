import RauzyN4.R148PunctureNeighborhoodCohomology
import RauzyN4.R148PunctureHomologyExhaustion

/-! Interleave the compact and open exhaustions of the actual puncture.

For `n + 1 ≤ m` the actual inclusions are
`On n → An (n + 1) → An m → On m`.  Pullback reverses these arrows.
All neighborhood-cohomology maps below are defined by reindexing the
literal ambient open neighborhoods in `stablePlane`.  The comparison is
used only for the open stages, and only its proved surjectivity is needed.

The compact-stage pro-zero condition remains an explicit hypothesis.
There is no assertion that closed stages are ANR and no comparison
isomorphism for them.  No Alexander or Mayer-Vietoris theorem is asserted.
-/

noncomputable section
open Set CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap

namespace RauzyN4.R148PunctureCohomologyInterleaving

open BoundaryPunctureExhaustion R148ActualPunctureNeighborhoods
open R148InjectiveHomologyDual R148PunctureNeighborhoodCohomology
open R148PunctureHomologyExhaustion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem an_mono {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    An p n ⊆ An p m := by
  intro x hx
  change εn n ≤ dist x p at hx
  change εn m ≤ dist x p
  exact (εn_antitone hnm).trans hx

/-- The original compact stage in its original stable-plane coordinates. -/
def anAmbientInclusion (p : BoundarySpace) (n : ℕ) : C(An p n, stablePlane) where
  toFun x := x.val.val
  continuous_toFun := continuous_subtype_val.comp continuous_subtype_val

def anInclusion {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    C(An p n, An p m) :=
  ⟨Set.inclusion (an_mono hnm), continuous_inclusion (an_mono hnm)⟩

theorem anInclusion_ambient {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    (anAmbientInclusion p m).comp (anInclusion hnm) = anAmbientInclusion p n := by
  ext x
  rfl

def anToOn (p : BoundarySpace) (n : ℕ) : C(An p n, On p n) :=
  ⟨Set.inclusion (An_subset_On p n), continuous_inclusion (An_subset_On p n)⟩

theorem anToOn_ambient (p : BoundarySpace) (n : ℕ) :
    (onAmbientInclusion p n).comp (anToOn p n) = anAmbientInclusion p n := by
  ext x
  rfl

def onToAnSucc (p : BoundarySpace) (n : ℕ) : C(On p n, An p (n + 1)) :=
  ⟨Set.inclusion (On_subset_An_succ p n), continuous_inclusion (On_subset_An_succ p n)⟩

theorem onToAnSucc_ambient (p : BoundarySpace) (n : ℕ) :
    (anAmbientInclusion p (n + 1)).comp (onToAnSucc p n) = onAmbientInclusion p n := by
  ext x
  rfl

/-- The forward geometric factorization is the unchanged On inclusion. -/
theorem interleaving_inclusion {p : BoundarySpace} {n m : ℕ} (hnm : n + 1 ≤ m) :
    (anToOn p m).comp ((anInclusion hnm).comp (onToAnSucc p n)) =
      onInclusion ((Nat.le_succ n).trans hnm) := by
  ext x
  rfl

abbrev AnNeighborhood (p : BoundarySpace) (n : ℕ) :=
  AmbientNeighborhood (anAmbientInclusion p n)

abbrev AnNeighborhoodCohomology (p : BoundarySpace) (n degree : ℕ) :=
  NeighborhoodCohomology (anAmbientInclusion p n) degree

/-- Bonding maps of the compact-stage neighborhood-colimit system.
These are defined without a singular comparison on the compact stages. -/
def anNeighborhoodMap {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) (degree : ℕ) :
    AnNeighborhoodCohomology p m degree →ₗ[Scalars] AnNeighborhoodCohomology p n degree :=
  neighborhoodPullback (anAmbientInclusion p n) (anAmbientInclusion p m)
    (anInclusion hnm) (anInclusion_ambient hnm) degree

/-- Restrict from the open stage to its contained compact stage. -/
def restrictOnToAn (p : BoundarySpace) (n degree : ℕ) :
    OnNeighborhoodCohomology p n degree →ₗ[Scalars] AnNeighborhoodCohomology p n degree :=
  neighborhoodPullback (anAmbientInclusion p n) (onAmbientInclusion p n)
    (anToOn p n) (anToOn_ambient p n) degree

/-- Restrict from the next compact stage to the preceding open stage. -/
def restrictAnSuccToOn (p : BoundarySpace) (n degree : ℕ) :
    AnNeighborhoodCohomology p (n + 1) degree →ₗ[Scalars]
      OnNeighborhoodCohomology p n degree :=
  neighborhoodPullback (onAmbientInclusion p n) (anAmbientInclusion p (n + 1))
    (onToAnSucc p n) (onToAnSucc_ambient p n) degree

/-- On every representative, both sides retain the same ambient open set
and the same cohomology class.  Thus the geometric factorization yields a
strict factorization of the specified neighborhood restriction maps. -/
theorem onNeighborhoodMap_interleaving {p : BoundarySpace} {n m : ℕ}
    (hnm : n + 1 ≤ m) (degree : ℕ) :
    onNeighborhoodMap (p := p) ((Nat.le_succ n).trans hnm) degree =
      (restrictAnSuccToOn p n degree).comp
        ((anNeighborhoodMap (p := p) hnm degree).comp (restrictOnToAn p m degree)) := by
  apply LinearMap.ext
  intro z
  obtain ⟨U, x, rfl⟩ := exists_representative (onAmbientInclusion p m) degree z
  simp only [LinearMap.comp_apply, onNeighborhoodMap, anNeighborhoodMap,
    restrictAnSuccToOn, restrictOnToAn, neighborhoodPullback_ofNeighborhood]
  rfl

theorem onNeighborhoodMap_eq_zero_of_anNeighborhoodMap_eq_zero
    {p : BoundarySpace} {n m : ℕ} (hnm : n + 1 ≤ m) (degree : ℕ)
    (h : anNeighborhoodMap (p := p) hnm degree = 0) :
    onNeighborhoodMap (p := p) ((Nat.le_succ n).trans hnm) degree = 0 := by
  rw [onNeighborhoodMap_interleaving hnm degree, h,
    LinearMap.zero_comp, LinearMap.comp_zero]

/-- Only the proved comparison on the larger OPEN stage is used to lift
classes.  Naturality identifies the resulting actual Q/Z restriction. -/
theorem qzRestriction_eq_zero_of_onNeighborhoodMap_eq_zero
    {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) (degree : ℕ)
    (h : onNeighborhoodMap (p := p) hnm degree = 0) :
    qzSingularCohomologyMap degree
      (IntegerHomology.setInclusion (On_mono (p := p) hnm)) = 0 := by
  apply ModuleCat.hom_ext
  ext a
  change qzSingularCohomologyMap degree
    (IntegerHomology.setInclusion (On_mono (p := p) hnm)) a = 0
  obtain ⟨z, hz⟩ := onComparison_surjective p m degree a
  rw [← hz]
  have hnat := LinearMap.congr_fun
    (comparison_naturality (onAmbientInclusion p n) (onAmbientInclusion p m)
      (onInclusion hnm) (onInclusion_ambient hnm) degree) z
  change onComparison p n degree (onNeighborhoodMap hnm degree z) =
    qzSingularCohomologyMap degree (IntegerHomology.setInclusion (On_mono (p := p) hnm))
      (onComparison p m degree z) at hnat
  rw [h, LinearMap.zero_apply, map_zero] at hnat
  exact hnat.symm

/-- A zero compact bonding map kills the actual singular Q/Z restriction
between the flanking open stages. -/
theorem qzRestriction_eq_zero_of_anNeighborhoodMap_eq_zero
    {p : BoundarySpace} {n m : ℕ} (hnm : n + 1 ≤ m) (degree : ℕ)
    (h : anNeighborhoodMap (p := p) hnm degree = 0) :
    qzSingularCohomologyMap degree
      (IntegerHomology.setInclusion (On_mono (p := p) ((Nat.le_succ n).trans hnm))) = 0 :=
  qzRestriction_eq_zero_of_onNeighborhoodMap_eq_zero
    ((Nat.le_succ n).trans hnm) degree
    (onNeighborhoodMap_eq_zero_of_anNeighborhoodMap_eq_zero hnm degree h)

/-- This is the remaining compact-stage pro-zero input.  It is not a
consequence asserted here of compactness or of the open-stage ANR result. -/
def EventualCompactNeighborhoodZero (p : BoundarySpace) (degree : ℕ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m, anNeighborhoodMap (p := p) hnm degree = 0

theorem eventualQZRestrictionZero_of_eventualCompactNeighborhoodZero
    (p : BoundarySpace) (degree : ℕ) (h : EventualCompactNeighborhoodZero p degree) :
    EventualQZRestrictionZero p degree := by
  intro n
  obtain ⟨m, hnm, hz⟩ := h (n + 1)
  exact ⟨m, (Nat.le_succ n).trans hnm,
    qzRestriction_eq_zero_of_anNeighborhoodMap_eq_zero hnm degree hz⟩

/-- The completed interleaving implication lands in the genuine integer
singular H1 of the actual BoundarySpace puncture. -/
theorem h1_isZero_of_eventualCompactNeighborhoodZero (p : BoundarySpace)
    (h : EventualCompactNeighborhoodZero p 1) :
    IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1) :=
  h1_isZero_of_eventualQZRestrictionZero p
    (eventualQZRestrictionZero_of_eventualCompactNeighborhoodZero p 1 h)

end RauzyN4.R148PunctureCohomologyInterleaving
