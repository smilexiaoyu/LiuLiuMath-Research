import RauzyN4.R148ActualPunctureQZComparison
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Filtered.Basic

/-! The filtered direct limit of ordinary QZ cohomology on all ambient
open neighborhoods of an actual open puncture stage.  The comparison map
is restriction to the stage, and its inverse exists by the already
constructed neighborhood retractions and open-track homotopies.

The scalar ring is End(QZ), exactly as in the existing QZ cohomology
functor.  This file calls the resulting object a neighborhood-colimit
model; it does not identify it with a separate nerve-based Cech theory.
No compactness of the puncture stage is assumed.
-/

noncomputable section
open Set CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap

namespace RauzyN4.R148PunctureNeighborhoodCohomology

open BoundaryPunctureExhaustion R148ActualPunctureNeighborhoods
open R148InjectiveHomologyDual R148QZHomotopy
open R148ActualPunctureQZComparison

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Retain the scalar action carried by the actual cohomology functor. -/
abbrev Scalars := End coefficientObject

section NeighborhoodSystem

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

/-- Every ambient open set containing the entire range of the specified
map.  In particular the index includes all actual open neighborhoods. -/
structure AmbientNeighborhood (e : C(X, E)) where
  carrier : Set E
  isOpen : IsOpen carrier
  contains : Set.range e ⊆ carrier

namespace AmbientNeighborhood

variable {e : C(X, E)}

/-- Restriction goes forward in the order: a later neighborhood is smaller. -/
instance : Preorder (AmbientNeighborhood e) where
  le U V := V.carrier ⊆ U.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ hUV hVW _ hx := hUV (hVW hx)

@[simp] theorem le_iff (U V : AmbientNeighborhood e) :
    U ≤ V ↔ V.carrier ⊆ U.carrier := Iff.rfl

def whole (e : C(X, E)) : AmbientNeighborhood e where
  carrier := Set.univ
  isOpen := isOpen_univ
  contains := subset_univ _

instance : Nonempty (AmbientNeighborhood e) := ⟨whole e⟩

instance : DecidableEq (AmbientNeighborhood e) := Classical.decEq _

def intersect (U V : AmbientNeighborhood e) : AmbientNeighborhood e where
  carrier := U.carrier ∩ V.carrier
  isOpen := U.isOpen.inter V.isOpen
  contains := fun _ hx => ⟨U.contains hx, V.contains hx⟩

instance : IsDirectedOrder (AmbientNeighborhood e) where
  directed U V := ⟨intersect U V, inter_subset_left, inter_subset_right⟩

/-- Nonempty reverse-inclusion neighborhoods form an actual filtered category. -/
theorem isFiltered (e : C(X, E)) : IsFiltered (AmbientNeighborhood e) := inferInstance

end AmbientNeighborhood

/-- The literal factorization of the ambient map through a neighborhood. -/
def stageInclusion (e : C(X, E)) (U : AmbientNeighborhood e) : C(X, U.carrier) where
  toFun x := ⟨e x, U.contains ⟨x, rfl⟩⟩
  continuous_toFun := e.continuous.subtype_mk _

@[simp] theorem stageInclusion_val (e : C(X, E)) (U : AmbientNeighborhood e) (x : X) :
    (stageInclusion e U x).val = e x := rfl

/-- A map with these ambient coordinates is the specified stage inclusion. -/
theorem stageInclusion_unique (e : C(X, E)) (U : AmbientNeighborhood e)
    (f : C(X, U.carrier)) (hf : ∀ x, (f x).val = e x) : f = stageInclusion e U := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (hf x)

theorem stageInclusion_comp (e : C(X, E)) (U V : AmbientNeighborhood e) (hUV : U ≤ V) :
    TopCat.ofHom (stageInclusion e V) ≫ IntegerHomology.setInclusion hUV =
      TopCat.ofHom (stageInclusion e U) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

abbrev neighborhoodModule (degree : ℕ) {e : C(X, E)} (U : AmbientNeighborhood e) :
    ModuleCat.{0} Scalars := qzSingularCohomology (TopCat.of U.carrier) degree

abbrev neighborhoodFamily (e : C(X, E)) (degree : ℕ) : AmbientNeighborhood e → Type :=
  fun U => neighborhoodModule degree U

/-- The transition is pullback by the actual inclusion of open subspaces. -/
def restriction (e : C(X, E)) (degree : ℕ) (U V : AmbientNeighborhood e) (hUV : U ≤ V) :
    neighborhoodFamily e degree U →ₗ[Scalars] neighborhoodFamily e degree V :=
  (qzSingularCohomologyMap degree (IntegerHomology.setInclusion hUV)).hom

instance restriction_directedSystem (e : C(X, E)) (degree : ℕ) :
    DirectedSystem (neighborhoodFamily e degree) (restriction e degree · · ·) where
  map_self {U} x := by
    have hi : IntegerHomology.setInclusion (show U.carrier ⊆ U.carrier from Subset.rfl) =
        𝟙 (TopCat.of U.carrier) := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro a
      rfl
    change qzSingularCohomologyMap degree
      (IntegerHomology.setInclusion (show U.carrier ⊆ U.carrier from Subset.rfl)) x = x
    rw [hi, qzSingularCohomologyMap_id]
    rfl
  map_map {W V U} hUV hVW x := by
    change (qzSingularCohomologyMap degree (IntegerHomology.setInclusion hUV) ≫
      qzSingularCohomologyMap degree (IntegerHomology.setInclusion hVW)) x =
        qzSingularCohomologyMap degree (IntegerHomology.setInclusion
          (show W.carrier ⊆ U.carrier from fun _ hx => hUV (hVW hx))) x
    rw [← qzSingularCohomologyMap_comp, IntegerHomology.setInclusion_comp]

/-- Ordinary QZ cohomology, indexed by all ambient open neighborhoods. -/
abbrev NeighborhoodCohomology (e : C(X, E)) (degree : ℕ) : Type :=
  Module.DirectLimit (neighborhoodFamily e degree) (restriction e degree)

/-- Its categorical diagram consists of the same modules and restriction maps. -/
def neighborhoodDiagram (e : C(X, E)) (degree : ℕ) :
    AmbientNeighborhood e ⥤ ModuleCat.{0} Scalars :=
  ModuleCat.directLimitDiagram (neighborhoodFamily e degree) (restriction e degree)

def neighborhoodCocone (e : C(X, E)) (degree : ℕ) :
    Cocone (neighborhoodDiagram e degree) :=
  ModuleCat.directLimitCocone (neighborhoodFamily e degree) (restriction e degree)

/-- Mathlib's universal property proves this model is a genuine colimit. -/
def neighborhoodIsColimit (e : C(X, E)) (degree : ℕ) :
    IsColimit (neighborhoodCocone e degree) :=
  ModuleCat.directLimitIsColimit (neighborhoodFamily e degree) (restriction e degree)

def ofNeighborhood (e : C(X, E)) (degree : ℕ) (U : AmbientNeighborhood e) :
    neighborhoodFamily e degree U →ₗ[Scalars] NeighborhoodCohomology e degree :=
  Module.DirectLimit.of Scalars (AmbientNeighborhood e)
    (neighborhoodFamily e degree) (restriction e degree) U

@[simp] theorem neighborhoodCocone_pt (e : C(X, E)) (degree : ℕ) :
    (neighborhoodCocone e degree).pt =
      ModuleCat.of Scalars (NeighborhoodCohomology e degree) := rfl

@[simp] theorem neighborhoodCocone_ι (e : C(X, E)) (degree : ℕ)
    (U : AmbientNeighborhood e) :
    (neighborhoodCocone e degree).ι.app U = ModuleCat.ofHom (ofNeighborhood e degree U) := rfl

@[simp] theorem ofNeighborhood_restriction (e : C(X, E)) (degree : ℕ)
    (U V : AmbientNeighborhood e) (hUV : U ≤ V) (x : neighborhoodFamily e degree U) :
    ofNeighborhood e degree V (restriction e degree U V hUV x) =
      ofNeighborhood e degree U x := Module.DirectLimit.of_f

theorem exists_representative (e : C(X, E)) (degree : ℕ)
    (z : NeighborhoodCohomology e degree) :
    ∃ U x, ofNeighborhood e degree U x = z := Module.DirectLimit.exists_of z

/-- Equality to zero is detected on a genuinely smaller ambient neighborhood. -/
theorem ofNeighborhood_eq_zero_iff (e : C(X, E)) (degree : ℕ)
    (U : AmbientNeighborhood e) (x : neighborhoodFamily e degree U) :
    ofNeighborhood e degree U x = 0 ↔
      ∃ (V : AmbientNeighborhood e) (hUV : U ≤ V), restriction e degree U V hUV x = 0 := by
  constructor
  · exact Module.DirectLimit.of.zero_exact
  · rintro ⟨V, hUV, hx⟩
    rw [← ofNeighborhood_restriction e degree U V hUV x, hx, map_zero]

def stagePullback (e : C(X, E)) (degree : ℕ) (U : AmbientNeighborhood e) :
    neighborhoodFamily e degree U →ₗ[Scalars] qzSingularCohomology (TopCat.of X) degree :=
  (qzSingularCohomologyMap degree (TopCat.ofHom (stageInclusion e U))).hom

theorem stagePullback_compatible (e : C(X, E)) (degree : ℕ)
    (U V : AmbientNeighborhood e) (hUV : U ≤ V) (x : neighborhoodFamily e degree U) :
    stagePullback e degree V (restriction e degree U V hUV x) = stagePullback e degree U x := by
  change (qzSingularCohomologyMap degree (IntegerHomology.setInclusion hUV) ≫
    qzSingularCohomologyMap degree (TopCat.ofHom (stageInclusion e V))) x =
      qzSingularCohomologyMap degree (TopCat.ofHom (stageInclusion e U)) x
  rw [← qzSingularCohomologyMap_comp, stageInclusion_comp]

/-- The canonical comparison is restriction on every representative. -/
def comparison (e : C(X, E)) (degree : ℕ) :
    NeighborhoodCohomology e degree →ₗ[Scalars] qzSingularCohomology (TopCat.of X) degree :=
  Module.DirectLimit.lift Scalars (AmbientNeighborhood e)
    (neighborhoodFamily e degree) (restriction e degree)
    (stagePullback e degree) (stagePullback_compatible e degree)

@[simp] theorem comparison_ofNeighborhood (e : C(X, E)) (degree : ℕ)
    (U : AmbientNeighborhood e) (x : neighborhoodFamily e degree U) :
    comparison e degree (ofNeighborhood e degree U x) = stagePullback e degree U x :=
  Module.DirectLimit.lift_of _ _ _

/-- Algebraic surjectivity criterion, later discharged by an actual retraction. -/
theorem comparison_surjective_of_extensions (e : C(X, E)) (degree : ℕ)
    (hext : ∀ a : qzSingularCohomology (TopCat.of X) degree,
      ∃ U x, stagePullback e degree U x = a) : Function.Surjective (comparison e degree) := by
  intro a
  obtain ⟨U, x, hx⟩ := hext a
  exact ⟨ofNeighborhood e degree U x, (comparison_ofNeighborhood e degree U x).trans hx⟩

/-- Algebraic injectivity criterion, later discharged by the open-track square. -/
theorem comparison_injective_of_eventual_vanishing (e : C(X, E)) (degree : ℕ)
    (hkill : ∀ (U : AmbientNeighborhood e) (x : neighborhoodFamily e degree U),
      stagePullback e degree U x = 0 →
        ∃ (V : AmbientNeighborhood e) (hUV : U ≤ V), restriction e degree U V hUV x = 0) :
    Function.Injective (comparison e degree) := by
  have hzero : ∀ z, comparison e degree z = 0 → z = 0 := by
    intro z hz
    obtain ⟨U, x, rfl⟩ := exists_representative e degree z
    rw [comparison_ofNeighborhood] at hz
    exact (ofNeighborhood_eq_zero_iff e degree U x).mpr (hkill U x hz)
  intro a b hab
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hab, sub_self]

end NeighborhoodSystem

section Naturality

variable {X Y E : Type}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

/-- A map commuting with ambient coordinates regards every neighborhood
of the target as a neighborhood of the source, with the same open set. -/
def reindexNeighborhood (eX : C(X, E)) (eY : C(Y, E)) (f : C(X, Y))
    (he : eY.comp f = eX) (U : AmbientNeighborhood eY) : AmbientNeighborhood eX where
  carrier := U.carrier
  isOpen := U.isOpen
  contains := by
    rintro y ⟨x, rfl⟩
    have hx : eY (f x) = eX x := congrArg (fun z : C(X, E) => z x) he
    rw [← hx]
    exact U.contains ⟨f x, rfl⟩

theorem reindexNeighborhood_mono (eX : C(X, E)) (eY : C(Y, E)) (f : C(X, Y))
    (he : eY.comp f = eX) {U V : AmbientNeighborhood eY} (hUV : U ≤ V) :
    reindexNeighborhood eX eY f he U ≤ reindexNeighborhood eX eY f he V := hUV

theorem stageInclusion_reindex (eX : C(X, E)) (eY : C(Y, E)) (f : C(X, Y))
    (he : eY.comp f = eX) (U : AmbientNeighborhood eY) :
    TopCat.ofHom f ≫ TopCat.ofHom (stageInclusion eY U) =
      TopCat.ofHom (stageInclusion eX (reindexNeighborhood eX eY f he U)) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun z : C(X, E) => z x) he

/-- The map of colimits is defined on the same literal open-set
representatives, independently of any comparison isomorphism. -/
def neighborhoodPullback (eX : C(X, E)) (eY : C(Y, E)) (f : C(X, Y))
    (he : eY.comp f = eX) (degree : ℕ) :
    NeighborhoodCohomology eY degree →ₗ[Scalars] NeighborhoodCohomology eX degree :=
  Module.DirectLimit.lift Scalars (AmbientNeighborhood eY)
    (neighborhoodFamily eY degree) (restriction eY degree)
    (fun U => ofNeighborhood eX degree (reindexNeighborhood eX eY f he U))
    (fun U V hUV x => ofNeighborhood_restriction eX degree
      (reindexNeighborhood eX eY f he U) (reindexNeighborhood eX eY f he V)
      (reindexNeighborhood_mono eX eY f he hUV) x)

@[simp] theorem neighborhoodPullback_ofNeighborhood
    (eX : C(X, E)) (eY : C(Y, E)) (f : C(X, Y))
    (he : eY.comp f = eX) (degree : ℕ) (U : AmbientNeighborhood eY)
    (x : neighborhoodFamily eY degree U) :
    neighborhoodPullback eX eY f he degree (ofNeighborhood eY degree U x) =
      ofNeighborhood eX degree (reindexNeighborhood eX eY f he U) x :=
  Module.DirectLimit.lift_of _ _ _

theorem stagePullback_reindex (eX : C(X, E)) (eY : C(Y, E)) (f : C(X, Y))
    (he : eY.comp f = eX) (degree : ℕ) (U : AmbientNeighborhood eY)
    (x : neighborhoodFamily eY degree U) :
    stagePullback eX degree (reindexNeighborhood eX eY f he U) x =
      qzSingularCohomologyMap degree (TopCat.ofHom f) (stagePullback eY degree U x) := by
  change qzSingularCohomologyMap degree
      (TopCat.ofHom (stageInclusion eX (reindexNeighborhood eX eY f he U))) x =
    (qzSingularCohomologyMap degree (TopCat.ofHom (stageInclusion eY U)) ≫
      qzSingularCohomologyMap degree (TopCat.ofHom f)) x
  rw [← qzSingularCohomologyMap_comp, stageInclusion_reindex eX eY f he U]
  rfl

/-- Naturality for the specified actual continuous map, at the level of
linear maps rather than merely isomorphism types of groups. -/
theorem comparison_naturality (eX : C(X, E)) (eY : C(Y, E)) (f : C(X, Y))
    (he : eY.comp f = eX) (degree : ℕ) :
    (comparison eX degree).comp (neighborhoodPullback eX eY f he degree) =
      (qzSingularCohomologyMap degree (TopCat.ofHom f)).hom.comp (comparison eY degree) := by
  apply LinearMap.ext
  intro z
  obtain ⟨U, x, rfl⟩ := exists_representative eY degree z
  simp only [LinearMap.comp_apply, neighborhoodPullback_ofNeighborhood,
    comparison_ofNeighborhood]
  exact stagePullback_reindex eX eY f he degree U x

end Naturality

section ActualOpenPunctureStages

abbrev OnNeighborhood (p : BoundarySpace) (n : ℕ) :=
  AmbientNeighborhood (onAmbientInclusion p n)

abbrev OnNeighborhoodCohomology (p : BoundarySpace) (n degree : ℕ) :=
  NeighborhoodCohomology (onAmbientInclusion p n) degree

abbrev onComparison (p : BoundarySpace) (n degree : ℕ) :=
  comparison (onAmbientInclusion p n) degree

/-- Every actual class on On extends to an actual ambient open
neighborhood, by pulling back along the supplied neighborhood retraction. -/
theorem on_extension (p : BoundarySpace) (n degree : ℕ)
    (a : qzSingularCohomology (TopCat.of (On p n)) degree) :
    ∃ (U : OnNeighborhood p n) (x : neighborhoodFamily (onAmbientInclusion p n) degree U),
      stagePullback (onAmbientInclusion p n) degree U x = a := by
  let T : OnNeighborhood p n := AmbientNeighborhood.whole (onAmbientInclusion p n)
  obtain ⟨D⟩ := exists_comparisonData p n T.carrier T.isOpen T.contains
  let U : OnNeighborhood p n := ⟨D.W, D.W_isOpen, D.contains⟩
  have hj : D.jW = stageInclusion (onAmbientInclusion p n) U :=
    stageInclusion_unique (onAmbientInclusion p n) U D.jW D.jW_val
  refine ⟨U, qzSingularCohomologyMap degree (TopCat.ofHom D.rW) a, ?_⟩
  have h := congrArg
    (fun z : qzSingularCohomology (TopCat.of (On p n)) degree ⟶
      qzSingularCohomology (TopCat.of (On p n)) degree => z a) (D.qz_retract degree)
  change qzSingularCohomologyMap degree (TopCat.ofHom D.jW)
    (qzSingularCohomologyMap degree (TopCat.ofHom D.rW) a) = a at h
  rw [hj] at h
  exact h

/-- A class whose restriction to On vanishes already vanishes on a
smaller actual open neighborhood.  This uses the actual inclusion square. -/
theorem on_eventual_zero (p : BoundarySpace) (n degree : ℕ)
    (U : OnNeighborhood p n) (x : neighborhoodFamily (onAmbientInclusion p n) degree U)
    (hx : stagePullback (onAmbientInclusion p n) degree U x = 0) :
    ∃ (V : OnNeighborhood p n) (hUV : U ≤ V),
      restriction (onAmbientInclusion p n) degree U V hUV x = 0 := by
  obtain ⟨D⟩ := exists_comparisonData p n U.carrier U.isOpen U.contains
  let V : OnNeighborhood p n := ⟨D.W, D.W_isOpen, D.contains⟩
  have hi : D.i = stageInclusion (onAmbientInclusion p n) U :=
    stageInclusion_unique (onAmbientInclusion p n) U D.i D.i_val
  have hx' : qzSingularCohomologyMap degree (TopCat.ofHom D.i) x = 0 := by
    rw [hi]
    exact hx
  refine ⟨V, D.W_subset_U, ?_⟩
  change qzSingularCohomologyMap degree (IntegerHomology.setInclusion D.W_subset_U) x = 0
  rw [D.qz_actualInclusion_square degree]
  change qzSingularCohomologyMap degree (TopCat.ofHom D.rW)
    (qzSingularCohomologyMap degree (TopCat.ofHom D.i) x) = 0
  rw [hx', map_zero]

theorem onComparison_surjective (p : BoundarySpace) (n degree : ℕ) :
    Function.Surjective (onComparison p n degree) :=
  comparison_surjective_of_extensions (onAmbientInclusion p n) degree (on_extension p n degree)

theorem onComparison_injective (p : BoundarySpace) (n degree : ℕ) :
    Function.Injective (onComparison p n degree) :=
  comparison_injective_of_eventual_vanishing (onAmbientInclusion p n) degree
    (on_eventual_zero p n degree)

/-- The canonical restriction map is an End(QZ)-linear equivalence for
every actual open puncture stage and every degree. -/
def onComparisonEquiv (p : BoundarySpace) (n degree : ℕ) :
    OnNeighborhoodCohomology p n degree ≃ₗ[Scalars]
      qzSingularCohomology (TopCat.of (On p n)) degree :=
  LinearEquiv.ofBijective (onComparison p n degree)
    ⟨onComparison_injective p n degree, onComparison_surjective p n degree⟩

@[simp] theorem onComparisonEquiv_apply (p : BoundarySpace) (n degree : ℕ)
    (z : OnNeighborhoodCohomology p n degree) :
    onComparisonEquiv p n degree z = onComparison p n degree z := rfl

/-- The equivalence's forward map retains restriction on each representative. -/
@[simp] theorem onComparisonEquiv_ofNeighborhood (p : BoundarySpace) (n degree : ℕ)
    (U : OnNeighborhood p n) (x : neighborhoodFamily (onAmbientInclusion p n) degree U) :
    onComparisonEquiv p n degree (ofNeighborhood (onAmbientInclusion p n) degree U x) =
      stagePullback (onAmbientInclusion p n) degree U x :=
  comparison_ofNeighborhood (onAmbientInclusion p n) degree U x

def onComparisonIso (p : BoundarySpace) (n degree : ℕ) :
    ModuleCat.of Scalars (OnNeighborhoodCohomology p n degree) ≅
      qzSingularCohomology (TopCat.of (On p n)) degree :=
  (onComparisonEquiv p n degree).toModuleIso

@[simp] theorem onComparisonIso_hom (p : BoundarySpace) (n degree : ℕ) :
    (onComparisonIso p n degree).hom = ModuleCat.ofHom (onComparison p n degree) := rfl

/-- This is the actual On_m ⊆ On_n inclusion from the accepted exhaustion. -/
def onInclusion {p : BoundarySpace} {m n : ℕ} (hmn : m ≤ n) : C(On p m, On p n) :=
  ⟨Set.inclusion (On_mono hmn), continuous_inclusion (On_mono hmn)⟩

theorem onInclusion_ambient {p : BoundarySpace} {m n : ℕ} (hmn : m ≤ n) :
    (onAmbientInclusion p n).comp (onInclusion hmn) = onAmbientInclusion p m := by
  apply ContinuousMap.ext
  intro x
  rfl

def onNeighborhoodReindex {p : BoundarySpace} {m n : ℕ} (hmn : m ≤ n)
    (U : OnNeighborhood p n) : OnNeighborhood p m :=
  reindexNeighborhood (onAmbientInclusion p m) (onAmbientInclusion p n)
    (onInclusion hmn) (onInclusion_ambient hmn) U

@[simp] theorem onNeighborhoodReindex_carrier {p : BoundarySpace} {m n : ℕ} (hmn : m ≤ n)
    (U : OnNeighborhood p n) : (onNeighborhoodReindex hmn U).carrier = U.carrier := rfl

/-- The actual exhaustion bonding map sends the class on U to the same
class on the same U, now regarded as a neighborhood of the smaller stage. -/
def onNeighborhoodMap {p : BoundarySpace} {m n : ℕ} (hmn : m ≤ n) (degree : ℕ) :
    OnNeighborhoodCohomology p n degree →ₗ[Scalars] OnNeighborhoodCohomology p m degree :=
  neighborhoodPullback (onAmbientInclusion p m) (onAmbientInclusion p n)
    (onInclusion hmn) (onInclusion_ambient hmn) degree

@[simp] theorem onNeighborhoodMap_ofNeighborhood {p : BoundarySpace} {m n : ℕ}
    (hmn : m ≤ n) (degree : ℕ) (U : OnNeighborhood p n)
    (x : neighborhoodFamily (onAmbientInclusion p n) degree U) :
    onNeighborhoodMap hmn degree (ofNeighborhood (onAmbientInclusion p n) degree U x) =
      ofNeighborhood (onAmbientInclusion p m) degree (onNeighborhoodReindex hmn U) x :=
  neighborhoodPullback_ofNeighborhood _ _ _ _ _ _ _

/-- The comparison equivalences preserve the actual On-inclusion maps. -/
theorem onComparison_naturality {p : BoundarySpace} {m n : ℕ} (hmn : m ≤ n) (degree : ℕ) :
    (onComparisonEquiv p m degree).toLinearMap.comp (onNeighborhoodMap hmn degree) =
      (qzSingularCohomologyMap degree (IntegerHomology.setInclusion (On_mono hmn))).hom.comp
        (onComparisonEquiv p n degree).toLinearMap :=
  comparison_naturality (onAmbientInclusion p m) (onAmbientInclusion p n)
    (onInclusion hmn) (onInclusion_ambient hmn) degree

/-- The same naturality square in the category of End(QZ)-modules. -/
theorem onComparisonIso_naturality {p : BoundarySpace} {m n : ℕ}
    (hmn : m ≤ n) (degree : ℕ) :
    ModuleCat.ofHom (onNeighborhoodMap hmn degree) ≫ (onComparisonIso p m degree).hom =
      (onComparisonIso p n degree).hom ≫
        qzSingularCohomologyMap degree (IntegerHomology.setInclusion (On_mono hmn)) := by
  apply ModuleCat.hom_ext
  exact onComparison_naturality hmn degree

end ActualOpenPunctureStages

end RauzyN4.R148PunctureNeighborhoodCohomology
