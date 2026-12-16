import RauzyN4.OriginalBoundaryPunctureExhaustion
import RauzyN4.R148InjectiveHomologyMaps
import DifferentialGeometry.Topology.Homology.ChainSupportCompact

/-! Actual integer singular homology of the actual boundary puncture.

Every positive-degree class is represented on one explicit open exhaustion
stage.  The proof uses the pinned finite-chain compact-support theorem and
the natural change of coefficients `ULift Z ≅ Z`.  Thus the theorem concerns
the same `IntegerHomology.chains` as the Q/Z universal-coefficient theorem.

Eventual vanishing of the stage maps is an explicit hypothesis below.  No
vanishing hypothesis is deduced from ANR, and no Cech comparison or inverse
limit exactness is used.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology

namespace RauzyN4.R148PunctureHomologyExhaustion

open BoundaryPunctureExhaustion
open R148InjectiveHomologyDual R148InjectiveHomologyMaps

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- The map on the project's unchanged full integer singular-chain complex. -/
abbrev integerHomologyMap (d : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    IntegerHomology.homology X d ⟶ IntegerHomology.homology Y d :=
  HomologicalComplex.homologyMap (IntegerHomology.chains.map f) d

theorem integerHomologyMap_comp (d : ℕ) {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    integerHomologyMap d (f ≫ g) =
      integerHomologyMap d f ≫ integerHomologyMap d g := by
  simp only [integerHomologyMap, Functor.map_comp,
    HomologicalComplex.homologyMap_comp]

/-- Natural coefficient change from the fixed vendor's universe lift of Z
to the actual integer coefficient object used by `IntegerHomology`. -/
def integerCoefficientComparison (d : ℕ) :
    (singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        integralSingularCoefficients ≅ IntegralSingular.homology d :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) d).mapIso
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso

def integerCoefficientIso (d : ℕ) (X : Type) [TopologicalSpace X] :
    integralSingularHomology d X ≅
      IntegerHomology.homology (TopCat.of X) d :=
  (integerCoefficientComparison d).app (TopCat.of X)

/-- Naturality identifies the induced maps, not only the abstract groups. -/
theorem integerCoefficientIso_naturality (d : ℕ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (a : integralSingularHomology d X) :
    integerHomologyMap d (TopCat.ofHom f) ((integerCoefficientIso d X).hom a) =
      (integerCoefficientIso d Y).hom (integralSingularHomologyMap d f a) := by
  have h := congrArg
    (fun g : integralSingularHomology d X ⟶
      IntegerHomology.homology (TopCat.of Y) d => g a)
    ((integerCoefficientComparison d).hom.naturality (TopCat.ofHom f))
  exact h.symm

/-- Every positive-degree class in the project's actual Z-coefficient
singular homology comes from a compact subspace.  The pinned input theorem
is proved using finite chain support and injectivity of subspace chains. -/
theorem exists_isCompact_integerHomologyMap_eq
    (d : ℕ) (X : Type) [TopologicalSpace X]
    (a : IntegerHomology.homology (TopCat.of X) (d + 1)) :
    ∃ K : Set X, IsCompact K ∧
      ∃ b : IntegerHomology.homology (TopCat.of K) (d + 1),
        integerHomologyMap (d + 1) (IntegerHomology.inclusion (TopCat.of X) K) b = a := by
  obtain ⟨K, hK, b, hb⟩ := exists_isCompact_integralSingularHomologyMap_eq d
    ((integerCoefficientIso (d + 1) X).inv a)
  refine ⟨K, hK, (integerCoefficientIso (d + 1) K).hom b, ?_⟩
  change integerHomologyMap (d + 1) (TopCat.ofHom (singularSubspaceInclusion K))
    ((integerCoefficientIso (d + 1) K).hom b) = a
  rw [integerCoefficientIso_naturality, hb]
  exact (integerCoefficientIso (d + 1) X).toLinearEquiv.apply_symm_apply a

theorem On_subset_puncture (p : BoundarySpace) (n : ℕ) :
    On p n ⊆ puncture p := by
  intro x hx
  rw [← iUnion_On_eq_puncture p]
  exact Set.mem_iUnion.mpr ⟨n, hx⟩

/-- The actual inclusion of the nth open ANR stage into the puncture. -/
def stageToPuncture (p : BoundarySpace) (n : ℕ) :
    TopCat.of (On p n) ⟶ TopCat.of (puncture p) :=
  IntegerHomology.setInclusion (On_subset_puncture p n)

/-- The actual inclusion between two ordered open exhaustion stages. -/
def stageInclusion (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m) :
    TopCat.of (On p n) ⟶ TopCat.of (On p m) :=
  IntegerHomology.setInclusion (On_mono hnm)

theorem stageInclusion_toPuncture (p : BoundarySpace)
    {n m : ℕ} (hnm : n ≤ m) :
    stageInclusion p hnm ≫ stageToPuncture p m = stageToPuncture p n := by
  ext x
  rfl

/-- The positive-degree representative theorem for the explicit `On`.
The image of a finite-chain compact carrier is contained in one stage by
the previously proved metric exhaustion theorem. -/
theorem positive_homology_representative_exists (p : BoundarySpace) (d : ℕ)
    (a : IntegerHomology.homology (TopCat.of (puncture p)) (d + 1)) :
    ∃ n : ℕ, ∃ b : IntegerHomology.homology (TopCat.of (On p n)) (d + 1),
      integerHomologyMap (d + 1) (stageToPuncture p n) b = a := by
  obtain ⟨K, hK, b, hb⟩ :=
    exists_isCompact_integerHomologyMap_eq d (puncture p) a
  have hKimage : IsCompact (Subtype.val '' K : Set BoundarySpace) :=
    hK.image continuous_subtype_val
  have hKpuncture : (Subtype.val '' K : Set BoundarySpace) ⊆ puncture p := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  obtain ⟨n, hn⟩ := compact_subset_On hKimage hKpuncture
  let j : TopCat.of K ⟶ TopCat.of (On p n) := TopCat.ofHom
    ⟨fun x => ⟨x.val.val, hn ⟨x.val, x.property, rfl⟩⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hcomp : j ≫ stageToPuncture p n =
      IntegerHomology.inclusion (TopCat.of (puncture p)) K := by
    ext x
    rfl
  refine ⟨n, integerHomologyMap (d + 1) j b, ?_⟩
  calc
    integerHomologyMap (d + 1) (stageToPuncture p n)
        (integerHomologyMap (d + 1) j b) =
      integerHomologyMap (d + 1) (j ≫ stageToPuncture p n) b := by
        rw [integerHomologyMap_comp]
        rfl
    _ = a := by rw [hcomp]; exact hb

/-- In particular every genuine integer H1 class of the actual puncture
is in the image of one genuine stage inclusion. -/
theorem h1_representative_exists (p : BoundarySpace)
    (a : IntegerHomology.homology (TopCat.of (puncture p)) 1) :
    ∃ n : ℕ, ∃ b : IntegerHomology.homology (TopCat.of (On p n)) 1,
      integerHomologyMap 1 (stageToPuncture p n) b = a :=
  positive_homology_representative_exists p 0 a

/-- This hypothesis concerns whole induced maps; it is not asserted to
hold merely because the stages are ANR. -/
def EventualHomologyZero (p : BoundarySpace) (d : ℕ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
    integerHomologyMap d (stageInclusion p hnm) = 0

/-- The Q/Z condition uses actual contravariant singular cohomology
restriction maps for the same stage inclusions. -/
def EventualQZRestrictionZero (p : BoundarySpace) (d : ℕ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
    qzSingularCohomologyMap d (stageInclusion p hnm) = 0

theorem eventualHomologyZero_iff_eventualQZRestrictionZero
    (p : BoundarySpace) (d : ℕ) :
    EventualHomologyZero p d ↔ EventualQZRestrictionZero p d := by
  constructor
  · intro h n
    obtain ⟨m, hnm, hz⟩ := h n
    exact ⟨m, hnm, (singular_homologyMap_eq_zero_iff (stageInclusion p hnm) d).mp hz⟩
  · intro h n
    obtain ⟨m, hnm, hz⟩ := h n
    exact ⟨m, hnm, (singular_homologyMap_eq_zero_iff (stageInclusion p hnm) d).mpr hz⟩

/-- A compactly represented class dies on a later stage if the specified
stage map vanishes.  Thus actual singular homology vanishes. -/
theorem positive_homology_isZero_of_eventualHomologyZero
    (p : BoundarySpace) (d : ℕ) (h : EventualHomologyZero p (d + 1)) :
    IsZero (IntegerHomology.homology (TopCat.of (puncture p)) (d + 1)) := by
  have hzero (a : IntegerHomology.homology (TopCat.of (puncture p)) (d + 1)) :
      a = 0 := by
    obtain ⟨n, b, hb⟩ := positive_homology_representative_exists p d a
    obtain ⟨m, hnm, hz⟩ := h n
    rw [← hb, ← stageInclusion_toPuncture p hnm,
      integerHomologyMap_comp, hz, zero_comp]
    rfl
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun a b => by rw [hzero a, hzero b]⟩

theorem h1_isZero_of_eventualHomologyZero (p : BoundarySpace)
    (h : EventualHomologyZero p 1) :
    IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1) :=
  positive_homology_isZero_of_eventualHomologyZero p 0 h

/-- The desired Q/Z-to-integer-H1 conclusion is conditional precisely on
eventual zero of the actual Q/Z restriction maps. -/
theorem h1_isZero_of_eventualQZRestrictionZero (p : BoundarySpace)
    (h : EventualQZRestrictionZero p 1) :
    IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1) :=
  h1_isZero_of_eventualHomologyZero p
    ((eventualHomologyZero_iff_eventualQZRestrictionZero p 1).mpr h)

end RauzyN4.R148PunctureHomologyExhaustion
