import RauzyN4.R148InjectiveHomologyDual
import RauzyN4.R148LocalReducedH0

/-! QZ detects the vanishing of actual induced homology maps.

This is a statement about the specified chain map, not only about its
source and target groups.  The reverse implication uses surjectivity of
the natural UCT and character separation.  The subspace wrappers retain
the already existing continuous inclusion maps.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace RauzyN4.R148InjectiveHomologyMaps

open R148InjectiveCogenerator R148InjectiveHomologyDual

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- An additive character respects the integer action stored in a module
object, even when that action is not definitionally the canonical one. -/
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

/-- Character separation detects the zero categorical map with its actual
stored integer actions. -/
theorem moduleHom_eq_zero_of_qz_postcomp_eq_zero
    {M N : ModuleCat.{0} ℤ} (f : M ⟶ N)
    (h : ∀ χ : N →ₗ[ℤ] QZ, χ.comp f.hom = 0) : f = 0 := by
  apply ModuleCat.hom_ext
  ext a
  change f a = 0
  apply R148InjectiveCogenerator.eq_zero_of_qz_linear_apply
  intro χ
  let χ' := qzLinearMapOfAddHom N χ.toAddMonoidHom
  exact LinearMap.congr_fun (h χ') a

/-- If the specified integer homology map vanishes, its contravariant
QZ cohomology map vanishes, by the injectivity of the UCT equivalence. -/
theorem qzCohomologyMap_eq_zero_of_homologyMap_eq_zero
    {K L : IntegerChains} (f : K ⟶ L) (n : ℕ)
    (h : HomologicalComplex.homologyMap f n = 0) :
    HomologicalComplex.homologyMap (qzCochainMap f) n = 0 := by
  apply ModuleCat.hom_ext
  ext a
  change HomologicalComplex.homologyMap (qzCochainMap f) n a = 0
  apply (qzUCTLinearEquiv K n).injective
  simpa only [h, ModuleCat.hom_zero, LinearMap.comp_zero, map_zero] using
    qzUCTLinearEquiv_naturality f n a

/-- Every target homology character has an actual cohomology preimage under
UCT.  Naturality and vanishing of the pullback kill each postcomposition,
so QZ detects the zero integer homology map. -/
theorem homologyMap_eq_zero_of_qzCohomologyMap_eq_zero
    {K L : IntegerChains} (f : K ⟶ L) (n : ℕ)
    (h : HomologicalComplex.homologyMap (qzCochainMap f) n = 0) :
    HomologicalComplex.homologyMap f n = 0 := by
  apply moduleHom_eq_zero_of_qz_postcomp_eq_zero
  intro χ
  obtain ⟨a, ha⟩ := (qzUCTLinearEquiv L n).surjective χ
  have hz : HomologicalComplex.homologyMap (qzCochainMap f) n a = 0 := by
    rw [h]
    rfl
  calc
    χ.comp (HomologicalComplex.homologyMap f n).hom =
        qzUCTLinearEquiv K n
          (HomologicalComplex.homologyMap (qzCochainMap f) n a) := by
      rw [qzUCTLinearEquiv_naturality, ha]
    _ = 0 := by rw [hz, map_zero]

/-- The actual map, in every degree, is zero exactly when its QZ-dual
cohomology map is zero.  Neither homology group must itself vanish. -/
theorem homologyMap_eq_zero_iff_qzCohomologyMap_eq_zero
    {K L : IntegerChains} (f : K ⟶ L) (n : ℕ) :
    HomologicalComplex.homologyMap f n = 0 ↔
      HomologicalComplex.homologyMap (qzCochainMap f) n = 0 :=
  ⟨qzCohomologyMap_eq_zero_of_homologyMap_eq_zero f n,
    homologyMap_eq_zero_of_qzCohomologyMap_eq_zero f n⟩

section ActualSingularMaps

/-- The full singular-chain map of the supplied continuous map is used on
both sides, with cohomology flowing from target to source. -/
theorem singular_homologyMap_eq_zero_iff {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap (IntegerHomology.chains.map f) n = 0 ↔
      qzSingularCohomologyMap n f = 0 :=
  homologyMap_eq_zero_iff_qzCohomologyMap_eq_zero
    (IntegerHomology.chains.map f) n

/-- The same statement for a bundled continuous function between spaces. -/
theorem continuousMap_homologyMap_eq_zero_iff
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) :
    HomologicalComplex.homologyMap
        (IntegerHomology.chains.map (TopCat.ofHom f)) n = 0 ↔
      qzSingularCohomologyMap n (TopCat.ofHom f) = 0 :=
  singular_homologyMap_eq_zero_iff (TopCat.ofHom f) n

/-- The existing inclusion of a subspace into its ambient space. -/
theorem inclusion_homologyMap_eq_zero_iff
    (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap
        (IntegerHomology.chains.map (IntegerHomology.inclusion X A)) n = 0 ↔
      qzSingularCohomologyMap n (IntegerHomology.inclusion X A) = 0 :=
  singular_homologyMap_eq_zero_iff (IntegerHomology.inclusion X A) n

/-- The existing actual inclusion of nested subspaces, including the
neighborhood inclusions used by the local reduced-H0 interface. -/
theorem setInclusion_homologyMap_eq_zero_iff
    {X : Type} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) (n : ℕ) :
    HomologicalComplex.homologyMap
        (IntegerHomology.chains.map (IntegerHomology.setInclusion hAB)) n = 0 ↔
      qzSingularCohomologyMap n (IntegerHomology.setInclusion hAB) = 0 :=
  singular_homologyMap_eq_zero_iff (IntegerHomology.setInclusion hAB) n

end ActualSingularMaps

end RauzyN4.R148InjectiveHomologyMaps
