import RauzyN4.R148InjectiveCogenerator
import RauzyN4.SingularRelativeHomology
import Mathlib.CategoryTheory.Abelian.Injective.Basic
import Mathlib.Algebra.Homology.Opposite

/-! Injective-coefficient universal coefficients, with actual chain maps.

The cochains below are all integer-linear maps to the existing rational
circle, with differential given by precomposition with the chain differential.
Mathlib's preadditive Yoneda construction also retains an End(QZ)-module
structure; the final equivalence is explicitly integer-linear.

The source chains have the same universe as `IntegerHomology.chains`.
No connectedness, finite generation, or freeness hypothesis is needed.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

namespace RauzyN4.R148InjectiveHomologyDual

open R148InjectiveCogenerator

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

abbrev coefficientObject : ModuleCat.{0} ℤ := ModuleCat.of ℤ QZ

local instance coefficientObject_injective : Injective coefficientObject :=
  qz_moduleCat_injective

/-- Actual contravariant integer-linear Hom into QZ. -/
abbrev dualFunctor : (ModuleCat.{0} ℤ)ᵒᵖ ⥤ ModuleCat.{0} (End coefficientObject) :=
  preadditiveYonedaObj coefficientObject

/-- Exactness is obtained from the proved injectivity of this coefficient. -/
theorem dualFunctor_preservesHomology : dualFunctor.PreservesHomology :=
  inferInstance

section ShortComplex

variable (S : ShortComplex (ModuleCat.{0} ℤ))

/-- First commute the exact Hom functor with homology, then identify the
homology of the opposite short complex. -/
def shortDualHomologyIso :
    (S.op.map dualFunctor).homology ≅ dualFunctor.obj (op S.homology) :=
  S.op.mapHomologyIso dualFunctor ≪≫ dualFunctor.mapIso S.homologyOpIso

variable {S} {T : ShortComplex (ModuleCat.{0} ℤ)}

/-- This is the naturality square for the actual three component maps. -/
@[reassoc] theorem shortDualHomologyIso_naturality (f : S ⟶ T) :
    ShortComplex.homologyMap (dualFunctor.mapShortComplex.map (ShortComplex.opMap f)) ≫
        (shortDualHomologyIso S).hom =
      (shortDualHomologyIso T).hom ≫
        dualFunctor.map (ShortComplex.homologyMap f).op := by
  simp only [shortDualHomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ShortComplex.mapHomologyIso_hom_naturality,
    Category.assoc, ← Functor.map_comp, ShortComplex.homologyOpIso_hom_naturality,
    Functor.map_comp]
  simp only [Category.assoc]

end ShortComplex

abbrev IntegerChains := ChainComplex (ModuleCat.{0} ℤ) ℕ

/-- All QZ-valued cochains on the given actual integer chain complex. -/
def qzCochains (K : IntegerChains) :
    CochainComplex (ModuleCat.{0} (End coefficientObject)) ℕ :=
  (dualFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj K.op

/-- The pullback of every cochain along a chain map. -/
def qzCochainMap {K L : IntegerChains} (f : K ⟶ L) : qzCochains L ⟶ qzCochains K :=
  (dualFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map
    ((HomologicalComplex.opFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ)).map f.op)

/-- The extra End(QZ)-action does not change the group of integer-linear cochains. -/
def qzCochainLinearEquiv (K : IntegerChains) (n : ℕ) :
    (qzCochains K).X n ≃ₗ[ℤ] ((K.X n) →ₗ[ℤ] QZ) :=
  (ModuleCat.homAddEquiv (M := K.X n) (N := coefficientObject)).toIntLinearEquiv

/-- The cochain differential is exactly precomposition with the chain differential. -/
theorem qzCochains_d_apply (K : IntegerChains) (i j : ℕ)
    (χ : (qzCochains K).X i) (x : K.X j) :
    qzCochainLinearEquiv K j ((qzCochains K).d i j χ) x =
      qzCochainLinearEquiv K i χ (K.d j i x) := rfl

/-- The cochain map is exactly pullback by each component of the supplied chain map. -/
theorem qzCochainMap_apply {K L : IntegerChains} (f : K ⟶ L) (n : ℕ)
    (χ : (qzCochains L).X n) (x : K.X n) :
    qzCochainLinearEquiv K n ((qzCochainMap f).f n χ) x =
      qzCochainLinearEquiv L n χ (f.f n x) := rfl

/-- Universal coefficients in every degree, before forgetting the extra action. -/
def qzHomologyDualIso (K : IntegerChains) (n : ℕ) :
    (qzCochains K).homology n ≅ dualFunctor.obj (op (K.homology n)) :=
  shortDualHomologyIso (K.sc n)

/-- The UCT square for every actual chain map, with its contravariant direction. -/
@[reassoc] theorem qzHomologyDualIso_naturality {K L : IntegerChains}
    (f : K ⟶ L) (n : ℕ) :
    HomologicalComplex.homologyMap (qzCochainMap f) n ≫
        (qzHomologyDualIso K n).hom =
      (qzHomologyDualIso L n).hom ≫
        dualFunctor.map (HomologicalComplex.homologyMap f n).op :=
  shortDualHomologyIso_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) n).map f)

/-- The requested integer-linear isomorphism
`H^n(Hom_ℤ(K,QZ)) ≃ Hom_ℤ(H_n(K),QZ)`. -/
def qzUCTLinearEquiv (K : IntegerChains) (n : ℕ) :
    (qzCochains K).homology n ≃ₗ[ℤ] ((K.homology n) →ₗ[ℤ] QZ) :=
  ((qzHomologyDualIso K n).toLinearEquiv.toAddEquiv.trans
    (ModuleCat.homAddEquiv (M := K.homology n) (N := coefficientObject))).toIntLinearEquiv

/-- Elementwise form of the same naturality square, using genuine induced maps. -/
theorem qzUCTLinearEquiv_naturality {K L : IntegerChains} (f : K ⟶ L) (n : ℕ)
    (a : (qzCochains L).homology n) :
    qzUCTLinearEquiv K n (HomologicalComplex.homologyMap (qzCochainMap f) n a) =
      (qzUCTLinearEquiv L n a).comp (HomologicalComplex.homologyMap f n).hom := by
  have h := congrArg
    (fun g : (qzCochains L).homology n ⟶ dualFunctor.obj (op (K.homology n)) => g a)
    (qzHomologyDualIso_naturality f n)
  exact congrArg (fun χ : K.homology n ⟶ coefficientObject => χ.hom) h

/-- Respect the integer action stored in a `ModuleCat` object.  That action
equals zsmul, but need not be definitionally the canonical integer module. -/
private def qzLinearMapOfAddHom (M : ModuleCat.{0} ℤ) (χ : M →+ QZ) :
    M →ₗ[ℤ] QZ where
  toFun := χ
  map_add' := χ.map_add
  map_smul' m x := by
    change χ (M.isModule.smul m x) =
      (inferInstance : Module ℤ QZ).smul m (χ x)
    rw [int_smul_eq_zsmul M.isModule m x,
      int_smul_eq_zsmul (inferInstance : Module ℤ QZ) m (χ x)]
    exact χ.map_zsmul m x

/-- A zero actual cohomology group implies a zero integer homology group.
The cohomology-vanishing hypothesis is an input, not a geometric conclusion. -/
theorem integerHomology_isZero_of_qzCohomology_isZero (K : IntegerChains) (n : ℕ)
    (h : IsZero ((qzCochains K).homology n)) : IsZero (K.homology n) := by
  letI : Subsingleton ((qzCochains K).homology n) := ModuleCat.subsingleton_of_isZero h
  have hdual (χ : K.homology n →ₗ[ℤ] QZ) : χ = 0 := by
    have hz : (qzUCTLinearEquiv K n).symm χ = 0 := Subsingleton.elim _ _
    simpa only [hz, map_zero] using ((qzUCTLinearEquiv K n).apply_symm_apply χ).symm
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply R148InjectiveCogenerator.subsingleton_of_qz_linearHom_eq_zero
  intro χ
  let χ' := qzLinearMapOfAddHom (K.homology n) χ.toAddMonoidHom
  apply DFunLike.ext
  intro a
  exact LinearMap.congr_fun (hdual χ') a

/-- Injective QZ coefficients detect precisely the zero homology groups. -/
theorem qzCohomology_isZero_iff (K : IntegerChains) (n : ℕ) :
    IsZero ((qzCochains K).homology n) ↔ IsZero (K.homology n) := by
  constructor
  · exact integerHomology_isZero_of_qzCohomology_isZero K n
  · intro h
    letI : Subsingleton (K.homology n) := ModuleCat.subsingleton_of_isZero h
    have hdual : Subsingleton (K.homology n →ₗ[ℤ] QZ) := by
      refine ⟨fun χ ψ => ?_⟩
      ext a
      have ha : a = 0 := Subsingleton.elim _ _
      simp only [ha, map_zero]
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun a b => (qzUCTLinearEquiv K n).injective ?_⟩
    exact hdual.elim _ _

section ActualSingularChains

/-- QZ cochains on the already accepted full integer singular-chain complex. -/
abbrev qzSingularCochains (X : TopCat.{0}) := qzCochains (IntegerHomology.chains.obj X)

abbrev qzSingularCohomology (X : TopCat.{0}) (n : ℕ) :=
  (qzSingularCochains X).homology n

def qzSingularCohomologyMap {X Y : TopCat.{0}} (n : ℕ) (f : X ⟶ Y) :
    qzSingularCohomology Y n ⟶ qzSingularCohomology X n :=
  HomologicalComplex.homologyMap (qzCochainMap (IntegerHomology.chains.map f)) n

/-- The actual singular UCT, in particular available at degree one. -/
def qzSingularUCT (X : TopCat.{0}) (n : ℕ) :
    qzSingularCohomology X n ≃ₗ[ℤ] (IntegerHomology.homology X n →ₗ[ℤ] QZ) :=
  qzUCTLinearEquiv (IntegerHomology.chains.obj X) n

/-- Continuous maps, including every actual subset inclusion, satisfy this square. -/
theorem qzSingularUCT_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : qzSingularCohomology Y n) :
    qzSingularUCT X n (qzSingularCohomologyMap n f a) =
      (qzSingularUCT Y n a).comp
        (HomologicalComplex.homologyMap (IntegerHomology.chains.map f) n).hom :=
  qzUCTLinearEquiv_naturality (IntegerHomology.chains.map f) n a

/-- The zero-detection statement on all of the accepted actual singular chains. -/
theorem qzSingularCohomology_isZero_iff (X : TopCat.{0}) (n : ℕ) :
    IsZero (qzSingularCohomology X n) ↔ IsZero (IntegerHomology.homology X n) :=
  qzCohomology_isZero_iff (IntegerHomology.chains.obj X) n

end ActualSingularChains

end RauzyN4.R148InjectiveHomologyDual
