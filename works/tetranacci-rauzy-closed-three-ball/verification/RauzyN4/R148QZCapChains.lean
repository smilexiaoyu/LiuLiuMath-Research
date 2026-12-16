import RauzyN4.R148QZReducedH0
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CapProduct

/-!
The actual coefficient-group cap product on singular chains.

The orientation-chain input remains integral.  A cochain takes values in an
arbitrary integer module `D`, and the output is the actual singular chain
complex with coefficient object `D`.  Its simplex formula inserts the value
of the cochain into the tail-simplex coproduct summand.  In particular no
ring structure or scalar multiplication by an element of Q/Z is used.

This file constructs the chain operation, proves its simplex formula and
naturality, and identifies the Q/Z specialization with the existing R/S
complexes.  It does not assert Poincare or Alexander duality.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open scoped Simplicial
open DifferentialGeometry.Topology

namespace RauzyN4.R148QZCapChains

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The full singular complex, with its actual specified coefficient object. -/
abbrev coefficientChains (D : ModuleCat.{0} ℤ) (X : Type) [TopologicalSpace X] :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj D).obj (TopCat.of X)

abbrev coefficientChainMap (D : ModuleCat.{0} ℤ) (f : ContinuousMap X Y) :
    coefficientChains D X ⟶ coefficientChains D Y :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj D).map (TopCat.ofHom f)

/-- Insert a coefficient into this actual simplex summand. -/
def coefficientSimplex (D : ModuleCat.{0} ℤ) (n : ℕ)
    (σ : integralSingularSimplex n X) : D →ₗ[ℤ] (coefficientChains D X).X n :=
  ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := D) σ).hom

theorem coefficientSimplex_map (D : ModuleCat.{0} ℤ) (n : ℕ)
    (f : ContinuousMap X Y) (σ : integralSingularSimplex n X) (a : D) :
    (coefficientChainMap D f).f n (coefficientSimplex D n σ a) =
      coefficientSimplex D n (integralSingularSimplexMap n f σ) a := by
  exact congrArg (fun h : D ⟶ (coefficientChains D Y).X n => h a)
    (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X))
      (TopCat.toSSet.obj (TopCat.of Y)) (TopCat.toSSet.map (TopCat.ofHom f)) D σ)

/-- Alternating faces for arbitrary coefficients, including torsion coefficients. -/
theorem coefficientSimplex_boundary (D : ModuleCat.{0} ℤ) (n : ℕ)
    (σ : integralSingularSimplex (n + 1) X) (a : D) :
    (coefficientChains D X).d (n + 1) n (coefficientSimplex D (n + 1) σ a) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        coefficientSimplex D n ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) a := by
  have h := (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := D) σ
  let ev : (D ⟶ (coefficientChains D X).X n) →+ (coefficientChains D X).X n :=
    { toFun := fun f => f a
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg ev h
  refine he.trans ?_
  refine (map_sum ev _ Finset.univ).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  simpa only [ev, coefficientSimplex, Int.cast_id] using!
    (map_intCast_smul ev ℤ ℤ ((-1 : ℤ) ^ i.val)
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := D)
        ((TopCat.toSSet.obj (TopCat.of X)).δ i σ))).trans
      (int_smul_eq_zsmul ((coefficientChains D X).X n).isModule
        ((-1 : ℤ) ^ i.val)
        (ev ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := D)
          ((TopCat.toSSet.obj (TopCat.of X)).δ i σ))))

def simplexSubinterval {n : ℕ} (j k : ℕ) (hjk : j + k ≤ n)
    (σ : integralSingularSimplex n X) : integralSingularSimplex k X :=
  (TopCat.toSSet.obj (TopCat.of X)).map (SimplexCategory.subinterval j k hjk).op σ

theorem simplexSubinterval_natural {n : ℕ} (j k : ℕ) (hjk : j + k ≤ n)
    (f : ContinuousMap X Y) (σ : integralSingularSimplex n X) :
    integralSingularSimplexMap k f (simplexSubinterval j k hjk σ) =
      simplexSubinterval j k hjk (integralSingularSimplexMap n f σ) :=
  congrArg (fun h : integralSingularSimplex n X ⟶ integralSingularSimplex k Y => h σ)
    ((TopCat.toSSet.map (TopCat.ofHom f)).naturality
      (SimplexCategory.subinterval j k hjk).op)

/-- The cochain is Hom over the integers, not chains with coefficient D. -/
abbrev coefficientCochain (D : ModuleCat.{0} ℤ) (k : ℕ) (X : Type)
    [TopologicalSpace X] := (integralSingularChains X).X k →ₗ[ℤ] D

def coefficientCoboundary (D : ModuleCat.{0} ℤ) (i j : ℕ)
    (φ : coefficientCochain D i X) : coefficientCochain D j X :=
  φ.comp ((integralSingularChains X).d j i).hom

/-- The genuine coefficient-group cap operation with an integral chain. -/
def coefficientCapProduct (D : ModuleCat.{0} ℤ) (k m : ℕ) :
    coefficientCochain D k X →ₗ[ℤ]
      (integralSingularChains X).X (k + m) →ₗ[ℤ] (coefficientChains D X).X m where
  toFun φ := (integralSingularChainBasis (k + m) X).constr ℕ (fun σ =>
    coefficientSimplex D m (simplexSubinterval k m le_rfl σ)
      (φ (integralSimplexChain k (simplexSubinterval 0 k (by omega) σ))))
  map_add' φ ψ := by
    apply (integralSingularChainBasis (k + m) X).ext
    intro σ
    simp only [Basis.constr_basis, LinearMap.add_apply, map_add]
  map_smul' z φ := by
    let F : coefficientCochain D k X →+
        ((integralSingularChains X).X (k + m) →ₗ[ℤ] (coefficientChains D X).X m) :=
      { toFun := fun ψ => (integralSingularChainBasis (k + m) X).constr ℕ (fun σ =>
          coefficientSimplex D m (simplexSubinterval k m le_rfl σ)
            (ψ (integralSimplexChain k (simplexSubinterval 0 k (by omega) σ))))
        map_zero' := by
          apply (integralSingularChainBasis (k + m) X).ext
          intro σ
          simp only [Basis.constr_basis, LinearMap.zero_apply, map_zero]
        map_add' := fun ψ χ => by
          apply (integralSingularChainBasis (k + m) X).ext
          intro σ
          simp only [Basis.constr_basis, LinearMap.add_apply, map_add] }
    simpa only [Int.cast_id, RingHom.id_apply] using! map_intCast_smul F ℤ ℤ z φ

theorem coefficientCapProduct_simplex (D : ModuleCat.{0} ℤ) (k m : ℕ)
    (φ : coefficientCochain D k X) (σ : integralSingularSimplex (k + m) X) :
    coefficientCapProduct D k m φ (integralSimplexChain (k + m) σ) =
      coefficientSimplex D m (simplexSubinterval k m le_rfl σ)
        (φ (integralSimplexChain k (simplexSubinterval 0 k (by omega) σ))) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis (k + m) X).constr_basis ℕ _ σ

/-- The actual cap square for every continuous map and coefficient module. -/
theorem coefficientCapProduct_natural (D : ModuleCat.{0} ℤ) (k m : ℕ)
    (f : ContinuousMap X Y) (φ : coefficientCochain D k Y) :
    ((coefficientChainMap D f).f m).hom.comp
        (coefficientCapProduct D k m (φ.comp ((integralSingularChainMap f).f k).hom)) =
      (coefficientCapProduct D k m φ).comp ((integralSingularChainMap f).f (k + m)).hom := by
  apply (integralSingularChainBasis (k + m) X).ext
  intro σ
  simp only [LinearMap.comp_apply, integralSingularChainBasis_apply,
    coefficientCapProduct_simplex, coefficientSimplex_map, integralSimplexChain_map,
    simplexSubinterval_natural]

/-- Remove only the vendor's universe lift on the integer coefficients.
This is a coefficient-induced isomorphism of the actual chain complexes. -/
def vendorIntegerChainsIso (X : Type) [TopologicalSpace X] :
    integralSingularChains X ≅ IntegerHomology.chains.obj (TopCat.of X) :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (TopCat.of X)

theorem vendorIntegerChainsIso_natural (f : ContinuousMap X Y) :
    integralSingularChainMap f ≫ (vendorIntegerChainsIso Y).hom =
      (vendorIntegerChainsIso X).hom ≫ IntegerHomology.chains.map (TopCat.ofHom f) :=
  (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).hom).naturality (TopCat.ofHom f)

/-- The R cochains expressed on the vendor's integral orientation-chain model. -/
def qzCochainOnVendor (X : Type) [TopologicalSpace X] (k : ℕ)
    (φ : (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).X k) :
    coefficientCochain R148QZReducedH0.coefficients k X :=
  (R148InjectiveHomologyDual.qzCochainLinearEquiv
    (IntegerHomology.chains.obj (TopCat.of X)) k φ).comp
      ((vendorIntegerChainsIso X).hom.f k).hom

/-- No cochains are lost by expressing them on the integral orientation model. -/
def qzCochainOnVendorEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).X k ≃ₗ[ℤ]
      coefficientCochain R148QZReducedH0.coefficients k X :=
  (R148InjectiveHomologyDual.qzCochainLinearEquiv
    (IntegerHomology.chains.obj (TopCat.of X)) k).trans
      (LinearEquiv.congrLeft R148InjectiveCogenerator.QZ ℤ
        (((HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) k).mapIso
          (vendorIntegerChainsIso X)).toLinearEquiv.symm))

@[simp] theorem qzCochainOnVendorEquiv_apply (X : Type) [TopologicalSpace X] (k : ℕ)
    (φ : (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).X k) :
    qzCochainOnVendorEquiv X k φ = qzCochainOnVendor X k φ := rfl

theorem qzCochainOnVendor_d (i j : ℕ)
    (φ : (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).X i) :
    qzCochainOnVendor X j
        ((R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).d i j φ) =
      coefficientCoboundary R148QZReducedH0.coefficients i j (qzCochainOnVendor X i φ) := by
  ext c
  change R148InjectiveHomologyDual.qzCochainLinearEquiv
      (IntegerHomology.chains.obj (TopCat.of X)) i φ
      ((IntegerHomology.chains.obj (TopCat.of X)).d j i
        ((vendorIntegerChainsIso X).hom.f j c)) =
    R148InjectiveHomologyDual.qzCochainLinearEquiv
      (IntegerHomology.chains.obj (TopCat.of X)) i φ
      ((vendorIntegerChainsIso X).hom.f i ((integralSingularChains X).d j i c))
  exact congrArg _ (congrArg
    (fun g : (integralSingularChains X).X j ⟶
      (IntegerHomology.chains.obj (TopCat.of X)).X i => g c)
    ((vendorIntegerChainsIso X).hom.comm j i))

theorem qzCochainOnVendor_natural (k : ℕ) (f : ContinuousMap X Y)
    (φ : (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of Y)).X k) :
    qzCochainOnVendor X k
        ((R148InjectiveHomologyDual.qzCochainMap
          (IntegerHomology.chains.map (TopCat.ofHom f))).f k φ) =
      (qzCochainOnVendor Y k φ).comp ((integralSingularChainMap f).f k).hom := by
  ext c
  change R148InjectiveHomologyDual.qzCochainLinearEquiv
      (IntegerHomology.chains.obj (TopCat.of Y)) k φ
      ((IntegerHomology.chains.map (TopCat.ofHom f)).f k
        ((vendorIntegerChainsIso X).hom.f k c)) =
    R148InjectiveHomologyDual.qzCochainLinearEquiv
      (IntegerHomology.chains.obj (TopCat.of Y)) k φ
      ((vendorIntegerChainsIso Y).hom.f k ((integralSingularChainMap f).f k c))
  exact congrArg _ (congrArg
    (fun g : integralSingularChains X ⟶ IntegerHomology.chains.obj (TopCat.of Y) =>
      g.f k c) (vendorIntegerChainsIso_natural f)).symm

/-- This output is definitionally the existing S singular-chain object. -/
abbrev qzCapProduct (k m : ℕ)
    (φ : (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).X k) :
    (integralSingularChains X).X (k + m) →ₗ[ℤ]
      (R148QZReducedH0.chains.obj (TopCat.of X)).X m :=
  coefficientCapProduct R148QZReducedH0.coefficients k m (qzCochainOnVendor X k φ)

/-- The R-to-S cap operation commutes with the original continuous chain maps. -/
theorem qzCapProduct_natural (k m : ℕ) (f : ContinuousMap X Y)
    (φ : (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of Y)).X k) :
    ((R148QZReducedH0.chains.map (TopCat.ofHom f)).f m).hom.comp
        (qzCapProduct k m ((R148InjectiveHomologyDual.qzCochainMap
          (IntegerHomology.chains.map (TopCat.ofHom f))).f k φ)) =
      (qzCapProduct k m φ).comp ((integralSingularChainMap f).f (k + m)).hom := by
  dsimp only [qzCapProduct]
  rw [qzCochainOnVendor_natural]
  exact coefficientCapProduct_natural R148QZReducedH0.coefficients k m f
    (qzCochainOnVendor Y k φ)

end RauzyN4.R148QZCapChains
