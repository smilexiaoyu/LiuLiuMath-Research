import RauzyN4.R148InjectiveHomologyMaps
import Mathlib.Topology.Homotopy.Equiv

/-! Homotopy invariance of the actual QZ singular-cohomology maps.

The functor below packages exactly the previously defined maps.  Its
identity and composition laws are strict functor laws.  Homotopy
invariance comes from actual integer singular homology and natural UCT.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open scoped ContinuousMap

namespace RauzyN4.R148QZHomotopy

open R148InjectiveHomologyDual

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- The existing QZ cohomology maps, packaged contravariantly. -/
def qzSingularCohomologyFunctor (n : ℕ) :
    TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} (End coefficientObject) :=
  IntegerHomology.chains.op ⋙
    HomologicalComplex.opFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) ⋙
    dualFunctor.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} (End coefficientObject))
      (ComplexShape.up ℕ) n

@[simp] theorem qzSingularCohomologyFunctor_obj (n : ℕ) (X : TopCat.{0}) :
    (qzSingularCohomologyFunctor n).obj (op X) = qzSingularCohomology X n := rfl

@[simp] theorem qzSingularCohomologyFunctor_map (n : ℕ)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (qzSingularCohomologyFunctor n).map f.op = qzSingularCohomologyMap n f := rfl

/-- Pullback by the actual identity map is the identity. -/
@[simp] theorem qzSingularCohomologyMap_id (n : ℕ) (X : TopCat.{0}) :
    qzSingularCohomologyMap n (𝟙 X) = 𝟙 (qzSingularCohomology X n) :=
  (qzSingularCohomologyFunctor n).map_id (op X)

/-- The order of the two actual maps reverses under pullback. -/
theorem qzSingularCohomologyMap_comp (n : ℕ) {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    qzSingularCohomologyMap n (f ≫ g) =
      qzSingularCohomologyMap n g ≫ qzSingularCohomologyMap n f :=
  (qzSingularCohomologyFunctor n).map_comp g.op f.op

/-- Naturality of UCT transfers equality of the specified induced integer
maps to equality of their actual QZ cohomology maps. -/
theorem qzCohomologyMap_eq_of_homologyMap_eq
    {K L : IntegerChains} {f g : K ⟶ L} (n : ℕ)
    (h : HomologicalComplex.homologyMap f n = HomologicalComplex.homologyMap g n) :
    HomologicalComplex.homologyMap (qzCochainMap f) n =
      HomologicalComplex.homologyMap (qzCochainMap g) n := by
  apply ModuleCat.hom_ext
  ext a
  change HomologicalComplex.homologyMap (qzCochainMap f) n a =
    HomologicalComplex.homologyMap (qzCochainMap g) n a
  apply (qzUCTLinearEquiv K n).injective
  simp only [qzUCTLinearEquiv_naturality, h]

/-- A genuine continuous homotopy acts identically on every QZ
cohomology degree, through the full singular-chain homotopy theorem. -/
theorem qzSingularCohomologyMap_homotopy
    {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) (n : ℕ) :
    qzSingularCohomologyMap n f = qzSingularCohomologyMap n g := by
  apply qzCohomologyMap_eq_of_homologyMap_eq n
  exact H.congr_homologyMap_singularChainComplexFunctor IntegerHomology.coefficients n

/-- Direct interface for actual `ContinuousMap.Homotopy` values, including
homotopies obtained by restricting an ambient homotopy to an open track. -/
theorem qzContinuousMap_homotopy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (n : ℕ) :
    qzSingularCohomologyMap n (TopCat.ofHom f) =
      qzSingularCohomologyMap n (TopCat.ofHom g) :=
  qzSingularCohomologyMap_homotopy H n

/-- Proposition-valued form of the same actual-homotopy interface. -/
theorem qzContinuousMap_homotopic
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) :
    qzSingularCohomologyMap n (TopCat.ofHom f) =
      qzSingularCohomologyMap n (TopCat.ofHom g) := by
  obtain ⟨H⟩ := h
  exact qzContinuousMap_homotopy H n

/-- A supplied homotopy equivalence induces a cohomology isomorphism.
Its forward arrow is exactly pullback along the supplied forward map. -/
def qzHomotopyEquivIso
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    qzSingularCohomology (TopCat.of Y) n ≅
      qzSingularCohomology (TopCat.of X) n where
  hom := qzSingularCohomologyMap n (TopCat.ofHom e.toFun)
  inv := qzSingularCohomologyMap n (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← qzSingularCohomologyMap_comp]
    have H : TopCat.Homotopy
        (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun)
        (𝟙 (TopCat.of Y)) := Classical.choice e.right_inv
    exact (qzSingularCohomologyMap_homotopy H n).trans
      (qzSingularCohomologyMap_id n (TopCat.of Y))
  inv_hom_id := by
    rw [← qzSingularCohomologyMap_comp]
    have H : TopCat.Homotopy
        (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun)
        (𝟙 (TopCat.of X)) := Classical.choice e.left_inv
    exact (qzSingularCohomologyMap_homotopy H n).trans
      (qzSingularCohomologyMap_id n (TopCat.of X))

@[simp] theorem qzHomotopyEquivIso_hom
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (qzHomotopyEquivIso e n).hom =
      qzSingularCohomologyMap n (TopCat.ofHom e.toFun) := rfl

@[simp] theorem qzHomotopyEquivIso_inv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (qzHomotopyEquivIso e n).inv =
      qzSingularCohomologyMap n (TopCat.ofHom e.invFun) := rfl

/-- Integer-linear form, forgetting only the extra End(QZ) action. -/
def qzHomotopyEquivLinearEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    qzSingularCohomology (TopCat.of Y) n ≃ₗ[ℤ]
      qzSingularCohomology (TopCat.of X) n :=
  (qzHomotopyEquivIso e n).toLinearEquiv.toAddEquiv.toIntLinearEquiv

@[simp] theorem qzHomotopyEquivLinearEquiv_apply
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) (a : qzSingularCohomology (TopCat.of Y) n) :
    qzHomotopyEquivLinearEquiv e n a =
      qzSingularCohomologyMap n (TopCat.ofHom e.toFun) a := rfl

end RauzyN4.R148QZHomotopy
