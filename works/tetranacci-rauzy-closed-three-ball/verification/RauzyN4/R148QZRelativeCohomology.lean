import RauzyN4.R148InjectiveHomologyMaps
import RauzyN4.SingularRelativeNaturality
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Actual relative QZ cochains and their natural long exact sequence.

Relative cochains are Hom_Z(C_*(X)/C_*(A), QZ) on the accepted full
singular-chain cokernel.  The cochain short exact sequence is proved
degreewise by dualizing the actual integer short exact sequence, using
the already proved injectivity of QZ.  No relative exactness hypothesis,
finite model, or geometric vanishing assertion is substituted for it.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

namespace RauzyN4.R148QZRelativeCohomology

open R148InjectiveCogenerator R148InjectiveHomologyDual

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

abbrev Scalars := End coefficientObject

local instance coefficientObject_injective : Injective coefficientObject :=
  qz_moduleCat_injective

/-- The functor packages exactly the accepted QZ cochains and cochain maps. -/
def qzCochainsFunctor : IntegerChainsᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Scalars) ℕ :=
  HomologicalComplex.opFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) ⋙
    dualFunctor.mapHomologicalComplex (ComplexShape.up ℕ)

instance qzCochainsFunctor_additive : qzCochainsFunctor.Additive := by
  dsimp [qzCochainsFunctor]
  infer_instance

@[simp] theorem qzCochainsFunctor_obj (K : IntegerChains) :
    qzCochainsFunctor.obj (op K) = qzCochains K := rfl

@[simp] theorem qzCochainsFunctor_map {K L : IntegerChains} (f : K ⟶ L) :
    qzCochainsFunctor.map f.op = qzCochainMap f := rfl

@[simp] theorem qzCochainMap_id (K : IntegerChains) :
    qzCochainMap (𝟙 K) = 𝟙 (qzCochains K) :=
  qzCochainsFunctor.map_id (op K)

theorem qzCochainMap_comp {K L M : IntegerChains} (f : K ⟶ L) (g : L ⟶ M) :
    qzCochainMap (f ≫ g) = qzCochainMap g ≫ qzCochainMap f :=
  qzCochainsFunctor.map_comp g.op f.op

/-- Cochains on the actual relative singular-chain quotient. -/
abbrev qzRelativeCochains (X : TopCat.{0}) (A : Set X) :=
  qzCochains (IntegerHomology.relativeChains X A)

abbrev qzRelativeCohomology (X : TopCat.{0}) (A : Set X) (n : ℕ) :=
  (qzRelativeCochains X A).homology n

/-- All integer-linear QZ-valued maps on the literal relative chain module. -/
def qzRelativeCochainLinearEquiv (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    (qzRelativeCochains X A).X n ≃ₗ[ℤ]
      ((IntegerHomology.relativeChains X A).X n →ₗ[ℤ] QZ) :=
  qzCochainLinearEquiv (IntegerHomology.relativeChains X A) n

theorem qzRelativeCochains_d_apply (X : TopCat.{0}) (A : Set X) (i j : ℕ)
    (χ : (qzRelativeCochains X A).X i)
    (x : (IntegerHomology.relativeChains X A).X j) :
    qzRelativeCochainLinearEquiv X A j ((qzRelativeCochains X A).d i j χ) x =
      qzRelativeCochainLinearEquiv X A i χ
        ((IntegerHomology.relativeChains X A).d j i x) :=
  qzCochains_d_apply (IntegerHomology.relativeChains X A) i j χ x

/-- This is `C*(X,A;QZ) → C*(X;QZ) → C*(A;QZ)`, with the actual maps. -/
def qzPairSequence (X : TopCat.{0}) (A : Set X) :
    ShortComplex (CochainComplex (ModuleCat.{0} Scalars) ℕ) :=
  (IntegerHomology.pairSequence X A).op.map qzCochainsFunctor

@[simp] theorem qzPairSequence_X₁ (X : TopCat.{0}) (A : Set X) :
    (qzPairSequence X A).X₁ = qzRelativeCochains X A := rfl

@[simp] theorem qzPairSequence_X₂ (X : TopCat.{0}) (A : Set X) :
    (qzPairSequence X A).X₂ = qzSingularCochains X := rfl

@[simp] theorem qzPairSequence_X₃ (X : TopCat.{0}) (A : Set X) :
    (qzPairSequence X A).X₃ = qzSingularCochains (TopCat.of A) := rfl

@[simp] theorem qzPairSequence_f (X : TopCat.{0}) (A : Set X) :
    (qzPairSequence X A).f =
      qzCochainMap (cokernel.π (IntegerHomology.chains.map (IntegerHomology.inclusion X A))) :=
  rfl

@[simp] theorem qzPairSequence_g (X : TopCat.{0}) (A : Set X) :
    (qzPairSequence X A).g =
      qzCochainMap (IntegerHomology.chains.map (IntegerHomology.inclusion X A)) := rfl

/-- Evaluation gives exactly the dual of the integer degreewise pair sequence. -/
theorem qzPairSequence_degreewise_eq (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    (qzPairSequence X A).map
        (HomologicalComplex.eval (ModuleCat.{0} Scalars) (ComplexShape.up ℕ) n) =
      (((IntegerHomology.pairSequence X A).map
        (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n)).op.map
          dualFunctor) := rfl

/-- Injectivity of the actual coefficient proves degreewise exactness. -/
theorem qzPairSequence_degreewise_shortExact (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    ((qzPairSequence X A).map
      (HomologicalComplex.eval (ModuleCat.{0} Scalars) (ComplexShape.up ℕ) n)).ShortExact := by
  rw [qzPairSequence_degreewise_eq]
  exact (IntegerHomology.pairSequence_degreewise_shortExact X A n).op.map_of_exact dualFunctor

/-- The actual relative QZ cochain sequence is short exact. -/
theorem qzPairSequence_shortExact (X : TopCat.{0}) (A : Set X) :
    (qzPairSequence X A).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact (qzPairSequence X A)).mpr
    (qzPairSequence_degreewise_shortExact X A)

section PairMaps

variable {X Y Z : TopCat.{0}} {A : Set X} {B : Set Y} {D : Set Z}

/-- Pullback along the specified actual relative singular-chain map. -/
def qzRelativeCochainMap (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    qzRelativeCochains Y B ⟶ qzRelativeCochains X A :=
  qzCochainMap (IntegerHomology.relativeChainsMap f hf)

def qzRelativeCohomologyMap (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ) :
    qzRelativeCohomology Y B n ⟶ qzRelativeCohomology X A n :=
  HomologicalComplex.homologyMap (qzRelativeCochainMap f hf) n

theorem qzRelativeCochainMap_apply (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ)
    (χ : (qzRelativeCochains Y B).X n)
    (x : (IntegerHomology.relativeChains X A).X n) :
    qzRelativeCochainLinearEquiv X A n ((qzRelativeCochainMap f hf).f n χ) x =
      qzRelativeCochainLinearEquiv Y B n χ
        ((IntegerHomology.relativeChainsMap f hf).f n x) :=
  qzCochainMap_apply (IntegerHomology.relativeChainsMap f hf) n χ x

@[simp] theorem qzRelativeCochainMap_id (X : TopCat.{0}) (A : Set X) :
    qzRelativeCochainMap (𝟙 X) (show Set.MapsTo (𝟙 X) A A from fun _ hx => hx) =
      𝟙 (qzRelativeCochains X A) := by
  simp only [qzRelativeCochainMap, IntegerHomology.relativeChainsMap_id, qzCochainMap_id]

theorem qzRelativeCochainMap_comp (f : X ⟶ Y) (hf : Set.MapsTo f A B)
    (g : Y ⟶ Z) (hg : Set.MapsTo g B D) :
    qzRelativeCochainMap (f ≫ g) (hg.comp hf) =
      qzRelativeCochainMap g hg ≫ qzRelativeCochainMap f hf := by
  dsimp only [qzRelativeCochainMap]
  rw [IntegerHomology.relativeChainsMap_comp f hf g hg, qzCochainMap_comp]

@[simp] theorem qzRelativeCohomologyMap_id (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    qzRelativeCohomologyMap (𝟙 X) (show Set.MapsTo (𝟙 X) A A from fun _ hx => hx) n =
      𝟙 (qzRelativeCohomology X A n) := by
  simp only [qzRelativeCohomologyMap, qzRelativeCochainMap_id,
    HomologicalComplex.homologyMap_id]

theorem qzRelativeCohomologyMap_comp (f : X ⟶ Y) (hf : Set.MapsTo f A B)
    (g : Y ⟶ Z) (hg : Set.MapsTo g B D) (n : ℕ) :
    qzRelativeCohomologyMap (f ≫ g) (hg.comp hf) n =
      qzRelativeCohomologyMap g hg n ≫ qzRelativeCohomologyMap f hf n := by
  dsimp only [qzRelativeCohomologyMap]
  rw [qzRelativeCochainMap_comp f hf g hg, HomologicalComplex.homologyMap_comp]

/-- The map of short exact sequences is the dual of the actual pair-sequence map. -/
def qzPairSequenceMap (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    qzPairSequence Y B ⟶ qzPairSequence X A :=
  qzCochainsFunctor.mapShortComplex.map
    (ShortComplex.opMap (IntegerHomology.pairSequenceMap f hf))

@[simp] theorem qzPairSequenceMap_τ₁ (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    (qzPairSequenceMap f hf).τ₁ = qzRelativeCochainMap f hf := rfl

@[simp] theorem qzPairSequenceMap_τ₂ (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    (qzPairSequenceMap f hf).τ₂ = qzCochainMap (IntegerHomology.chains.map f) := rfl

@[simp] theorem qzPairSequenceMap_τ₃ (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    (qzPairSequenceMap f hf).τ₃ =
      qzCochainMap (IntegerHomology.chains.map (IntegerHomology.subspaceMap f hf)) := rfl

end PairMaps

/-- The specified relative-to-absolute cohomology map. -/
def qzRelativeToAbsolute (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    qzRelativeCohomology X A n ⟶ qzSingularCohomology X n :=
  HomologicalComplex.homologyMap (qzPairSequence X A).f n

/-- The actual connecting morphism `H^n(A;QZ) → H^(n+1)(X,A;QZ)`. -/
def qzConnecting (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    qzSingularCohomology (TopCat.of A) n ⟶ qzRelativeCohomology X A (n + 1) :=
  (qzPairSequence_shortExact X A).δ n (n + 1) (by simp)

/-- Six consecutive actual objects and five actual maps of the cohomology LES. -/
def qzLongExactSegment (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    ComposableArrows (ModuleCat.{0} Scalars) 5 :=
  ComposableArrows.mk₅ (qzRelativeToAbsolute X A n)
    (qzSingularCohomologyMap n (IntegerHomology.inclusion X A))
    (qzConnecting X A n) (qzRelativeToAbsolute X A (n + 1))
    (qzSingularCohomologyMap (n + 1) (IntegerHomology.inclusion X A))

theorem qzLongExactSegment_exact (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    (qzLongExactSegment X A n).Exact :=
  HomologicalComplex.HomologySequence.composableArrows₅_exact
    (qzPairSequence_shortExact X A) n (n + 1) (by simp)

@[reassoc (attr := simp)] theorem qzConnecting_comp (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    qzConnecting X A n ≫ qzRelativeToAbsolute X A (n + 1) = 0 :=
  (qzPairSequence_shortExact X A).δ_comp n (n + 1) (by simp)

@[reassoc (attr := simp)] theorem comp_qzConnecting (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    qzSingularCohomologyMap n (IntegerHomology.inclusion X A) ≫ qzConnecting X A n = 0 :=
  (qzPairSequence_shortExact X A).comp_δ n (n + 1) (by simp)

/-- Naturality uses the specified actual pair map in both the relative and subspace terms. -/
@[reassoc] theorem qzConnecting_naturality {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ) :
    qzConnecting Y B n ≫ qzRelativeCohomologyMap f hf (n + 1) =
      qzSingularCohomologyMap n (IntegerHomology.subspaceMap f hf) ≫ qzConnecting X A n :=
  HomologicalComplex.HomologySequence.δ_naturality (qzPairSequenceMap f hf)
    (qzPairSequence_shortExact Y B) (qzPairSequence_shortExact X A) n (n + 1) (by simp)

/-- Vanishing of exactly the two adjacent ambient groups makes the actual δ an isomorphism. -/
def qzConnectingIso (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (hn : IsZero (qzSingularCohomology X n))
    (hs : IsZero (qzSingularCohomology X (n + 1))) :
    qzSingularCohomology (TopCat.of A) n ≅ qzRelativeCohomology X A (n + 1) :=
  (qzPairSequence_shortExact X A).δIso n (n + 1) (by simp) hn hs

@[simp] theorem qzConnectingIso_hom (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (hn : IsZero (qzSingularCohomology X n))
    (hs : IsZero (qzSingularCohomology X (n + 1))) :
    (qzConnectingIso X A n hn hs).hom = qzConnecting X A n := rfl

@[reassoc] theorem qzConnectingIso_naturality {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ)
    (hXn : IsZero (qzSingularCohomology X n))
    (hXs : IsZero (qzSingularCohomology X (n + 1)))
    (hYn : IsZero (qzSingularCohomology Y n))
    (hYs : IsZero (qzSingularCohomology Y (n + 1))) :
    (qzConnectingIso Y B n hYn hYs).hom ≫ qzRelativeCohomologyMap f hf (n + 1) =
      qzSingularCohomologyMap n (IntegerHomology.subspaceMap f hf) ≫
        (qzConnectingIso X A n hXn hXs).hom :=
  qzConnecting_naturality f hf n

/-- For a contractible ambient space, the positive-degree hypotheses are proved. -/
def qzRelativeSuccIso (X : TopCat.{0}) [ContractibleSpace X]
    (A : Set X) (n : ℕ) (hn : n ≠ 0) :
    qzSingularCohomology (TopCat.of A) n ≅ qzRelativeCohomology X A (n + 1) :=
  qzConnectingIso X A n
    ((qzSingularCohomology_isZero_iff X n).mpr (IntegerHomology.positive_isZero X n hn))
    ((qzSingularCohomology_isZero_iff X (n + 1)).mpr
      (IntegerHomology.positive_isZero X (n + 1) (by omega)))

section RelativeUCT

/-- Natural injective-coefficient UCT on the actual relative chain quotient. -/
def qzRelativeUCT (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    qzRelativeCohomology X A n ≃ₗ[ℤ] (IntegerHomology.relativeHomology X A n →ₗ[ℤ] QZ) :=
  qzUCTLinearEquiv (IntegerHomology.relativeChains X A) n

def qzRelativeHomologyDualIso (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    qzRelativeCohomology X A n ≅ dualFunctor.obj (op (IntegerHomology.relativeHomology X A n)) :=
  qzHomologyDualIso (IntegerHomology.relativeChains X A) n

@[reassoc] theorem qzRelativeHomologyDualIso_naturality
    {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ) :
    qzRelativeCohomologyMap f hf n ≫ (qzRelativeHomologyDualIso X A n).hom =
      (qzRelativeHomologyDualIso Y B n).hom ≫
        dualFunctor.map (IntegerHomology.relativeHomologyMap f hf n).op :=
  qzHomologyDualIso_naturality (IntegerHomology.relativeChainsMap f hf) n

theorem qzRelativeUCT_naturality {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ)
    (a : qzRelativeCohomology Y B n) :
    qzRelativeUCT X A n (qzRelativeCohomologyMap f hf n a) =
      (qzRelativeUCT Y B n a).comp (IntegerHomology.relativeHomologyMap f hf n).hom :=
  qzUCTLinearEquiv_naturality (IntegerHomology.relativeChainsMap f hf) n a

theorem qzRelativeCohomology_isZero_iff (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    IsZero (qzRelativeCohomology X A n) ↔ IsZero (IntegerHomology.relativeHomology X A n) :=
  qzCohomology_isZero_iff (IntegerHomology.relativeChains X A) n

/-- QZ detects the zero map for the specified actual relative pair map. -/
theorem qzRelativeCohomologyMap_eq_zero_iff
    {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ) :
    qzRelativeCohomologyMap f hf n = 0 ↔ IntegerHomology.relativeHomologyMap f hf n = 0 :=
  (R148InjectiveHomologyMaps.homologyMap_eq_zero_iff_qzCohomologyMap_eq_zero
    (IntegerHomology.relativeChainsMap f hf) n).symm

end RelativeUCT

end RauzyN4.R148QZRelativeCohomology
