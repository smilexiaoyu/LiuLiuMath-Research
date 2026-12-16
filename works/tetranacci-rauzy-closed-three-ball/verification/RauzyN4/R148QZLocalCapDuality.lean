import RauzyN4.R148QZRelativeCapHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop

/-! Local Q/Z duality from the actual integer orientation and cap pairing.

The integer generator is retained throughout.  The proof uses exact Hom into
Q/Z, evaluates that character on the generator, and identifies this evaluation
with the augmentation of the actual cap product on representatives.
No global Poincare duality or local cap bijectivity is an input.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open DifferentialGeometry.Topology
open scoped Simplicial

namespace RauzyN4.R148QZLocalCapDuality

open R148InjectiveCogenerator R148InjectiveHomologyDual
open R148QZRelativeCohomology R148QZCapChains R148QZRelativeCapChains
open R148QZRelativeCapHomology

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

local instance : dualFunctor.PreservesHomology := dualFunctor_preservesHomology

private local instance localIntegerComm (M : Type*) [AddCommGroup M] [h : Module ℤ M] :
    @SMulCommClass ℤ ℤ M h.toSMul h.toSMul :=
  @smulCommClass_self ℤ M inferInstance h.toMulAction

private local instance localIntegerLinearModule (M N : Type*)
    [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N] :
    Module ℤ (M →ₗ[ℤ] N) := LinearMap.module

private def intLinearOfAddHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' z x := by
    simpa only [Int.cast_id, RingHom.id_apply] using! map_intCast_smul f ℤ ℤ z x

/-- Evaluation at the inverse image of `1` under the supplied integer
coordinate is an actual linear equivalence of character groups. -/
def characterEvaluationEquiv {M : Type*} [AddCommGroup M] [Module ℤ M]
    (e : M ≃ₗ[ℤ] ℤ) : (M →ₗ[ℤ] QZ) ≃ₗ[ℤ] QZ :=
  (e.arrowCongr (LinearEquiv.refl ℤ QZ)).trans (LinearMap.ringLmapEquivSelf ℤ ℤ QZ)

@[simp] theorem characterEvaluationEquiv_apply
    {M : Type*} [AddCommGroup M] [Module ℤ M]
    (e : M ≃ₗ[ℤ] ℤ) (χ : M →ₗ[ℤ] QZ) :
    characterEvaluationEquiv e χ = χ (e.symm 1) := rfl

/-- No generator for Q/Z is used: a generator is required only for the
integer homology group in the source of the characters. -/
theorem character_evaluation_bijective_of_generator
    {M : Type*} [AddCommGroup M] [Module ℤ M] (c : M)
    (hc : Function.Bijective (fun z : ℤ => z • c)) :
    Function.Bijective (fun χ : M →ₗ[ℤ] QZ => χ c) := by
  let g : ℤ →+ M :=
    { toFun := fun z => z • c
      map_zero' := zero_smul ℤ c
      map_add' := fun z w => add_zsmul c z w }
  let e : ℤ ≃ₗ[ℤ] M := LinearEquiv.ofBijective (intLinearOfAddHom g) hc
  have he : e 1 = c := by
    change (1 : ℤ) • c = c
    exact one_smul ℤ c
  have hh : (fun χ : M →ₗ[ℤ] QZ => characterEvaluationEquiv e.symm χ) =
      (fun χ : M →ₗ[ℤ] QZ => χ c) := by
    funext χ
    change χ (e 1) = χ c
    rw [he]
  rw [← hh]
  exact (characterEvaluationEquiv e.symm).bijective

/-- The natural UCT, evaluated at a specified actual integral generator. -/
theorem qzUCT_evaluation_bijective_of_generator (K : IntegerChains) (n : ℕ)
    (c : K.homology n) (hc : Function.Bijective (fun z : ℤ => z • c)) :
    Function.Bijective (fun a : (qzCochains K).homology n => qzUCTLinearEquiv K n a c) :=
  (character_evaluation_bijective_of_generator c hc).comp (qzUCTLinearEquiv K n).bijective

/-! The canonical categorical UCT evaluates the original cycle representatives. -/

private theorem shortDualHomologyIso_eq_right (S : ShortComplex (ModuleCat.{0} ℤ)) :
    shortDualHomologyIso S =
      (S.rightHomologyData.op.map dualFunctor).homologyIso ≪≫
        dualFunctor.mapIso S.rightHomologyData.homologyIso.op := by
  have ho : S.homologyOpIso =
      S.rightHomologyData.op.homologyIso ≪≫ S.rightHomologyData.homologyIso.op := by
    simp only [ShortComplex.homologyOpIso, ShortComplex.LeftHomologyData.homologyIso,
      ShortComplex.leftHomologyOpIso,
      ShortComplex.RightHomologyData.homologyIso_rightHomologyData]
    rfl
  rw [shortDualHomologyIso, S.rightHomologyData.op.mapHomologyIso_eq dualFunctor, ho]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.map_comp, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id]
  calc
    _ = (S.rightHomologyData.op.map dualFunctor).homologyIso.hom ≫
        𝟙 (dualFunctor.obj S.rightHomologyData.op.H) ≫
          dualFunctor.map S.rightHomologyData.homologyIso.op.hom :=
      congrArg
        (fun t : dualFunctor.obj S.rightHomologyData.op.H ⟶
            dualFunctor.obj S.rightHomologyData.op.H =>
          (S.rightHomologyData.op.map dualFunctor).homologyIso.hom ≫ t ≫
            dualFunctor.map S.rightHomologyData.homologyIso.op.hom)
        (dualFunctor.map_id S.rightHomologyData.op.H)
    _ = _ :=
      congrArg
        (fun t : dualFunctor.obj S.rightHomologyData.op.H ⟶
            dualFunctor.obj (op S.homology) =>
          (S.rightHomologyData.op.map dualFunctor).homologyIso.hom ≫ t)
        (Category.id_comp (dualFunctor.map S.rightHomologyData.homologyIso.op.hom))

/-- This square says that the UCT character on a class is obtained by
evaluating the original cocycle on the original cycle. -/
private theorem shortDualHomologyIso_pairing (S : ShortComplex (ModuleCat.{0} ℤ)) :
    (S.op.map dualFunctor).homologyπ ≫ (shortDualHomologyIso S).hom ≫
        dualFunctor.map S.homologyπ.op =
      (S.op.map dualFunctor).iCycles ≫ dualFunctor.map S.iCycles.op := by
  let r := S.rightHomologyData
  let h := r.op.map dualFunctor
  have hr : S.homologyπ ≫ r.homologyIso.hom ≫ r.ι = S.iCycles ≫ r.p := by
    rw [r.homologyIso_hom_comp_ι, S.homology_π_ι_assoc,
      r.pOpcycles_comp_opcyclesIso_hom]
  rw [shortDualHomologyIso_eq_right]
  calc
    _ = h.cyclesIso.hom ≫
        dualFunctor.map (S.homologyπ ≫ r.homologyIso.hom ≫ r.ι).op := by
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, op_comp,
        Functor.map_comp, Category.assoc]
      rw [← Category.assoc, ← Category.assoc, h.homologyπ_comp_homologyIso_hom]
      rfl
    _ = h.cyclesIso.hom ≫ dualFunctor.map (S.iCycles ≫ r.p).op := by rw [hr]
    _ = _ := by
      simp only [op_comp, Functor.map_comp, ← Category.assoc]
      change (h.cyclesIso.hom ≫ h.i) ≫ dualFunctor.map S.iCycles.op = _
      rw [h.cyclesIso_hom_comp_i]

theorem qzUCTLinearEquiv_class (K : IntegerChains) (n : ℕ)
    (φ : LinearMap.ker ((qzCochains K).sc n).g.hom)
    (c : LinearMap.ker (K.sc n).g.hom) :
    qzUCTLinearEquiv K n (moduleHomologyClass ((qzCochains K).sc n) φ)
        (moduleHomologyClass (K.sc n) c) =
      qzCochainLinearEquiv K n φ.val c.val := by
  let S := K.sc n
  let D := S.op.map dualFunctor
  have hvalue := congrArg
    (fun f : D.cycles ⟶ dualFunctor.obj (op S.cycles) =>
      f (D.moduleCatCyclesIso.inv φ))
    (shortDualHomologyIso_pairing S)
  have h := congrArg
    (fun χ : S.cycles ⟶ coefficientObject => χ.hom (S.moduleCatCyclesIso.inv c))
    hvalue
  have hφ₀ : D.iCycles (D.moduleCatCyclesIso.inv φ) = φ.val :=
    congrArg (fun f => f φ) D.moduleCatCyclesIso_inv_iCycles
  have hφ :
      (show S.X₂ ⟶ coefficientObject from D.iCycles (D.moduleCatCyclesIso.inv φ)) =
        (show S.X₂ ⟶ coefficientObject from φ.val) := hφ₀
  have hc : S.iCycles (S.moduleCatCyclesIso.inv c) = c.val :=
    congrArg (fun f => f c) S.moduleCatCyclesIso_inv_iCycles
  change qzUCTLinearEquiv K n (moduleHomologyClass ((qzCochains K).sc n) φ)
      (moduleHomologyClass (K.sc n) c) =
    (show S.X₂ ⟶ coefficientObject from
      D.iCycles (D.moduleCatCyclesIso.inv φ)).hom
        (S.iCycles (S.moduleCatCyclesIso.inv c)) at h
  exact h.trans
    (congrArg₂ (fun (χ : S.X₂ ⟶ coefficientObject) (x : S.X₂) => χ.hom x) hφ hc)

variable {X : Type} [TopologicalSpace X]

/-- The actual degree-zero augmentation, pulled back to all zero chains. -/
def zeroChainAugmentation (X : Type) [TopologicalSpace X] :
    (R148QZReducedH0.chains.obj (TopCat.of X)).X 0 →ₗ[ℤ] QZ :=
  ((R148QZReducedH0.chains.obj (TopCat.of X)).cycles₀Iso.inv ≫
    (R148QZReducedH0.chains.obj (TopCat.of X)).homologyπ 0 ≫
    R148QZReducedH0.pointAugmentation (TopCat.of X)).hom

theorem pointAugmentation_class
    (c : LinearMap.ker ((R148QZReducedH0.chains.obj (TopCat.of X)).sc 0).g.hom) :
    R148QZReducedH0.pointAugmentation (TopCat.of X)
        (moduleHomologyClass ((R148QZReducedH0.chains.obj (TopCat.of X)).sc 0) c) =
      zeroChainAugmentation X c.val := by
  let K := R148QZReducedH0.chains.obj (TopCat.of X)
  have hc : (K.sc 0).moduleCatCyclesIso.inv c = K.cycles₀Iso.inv c.val := by
    apply K.cycles₀Iso.toLinearEquiv.injective
    change K.cycles₀Iso.hom ((K.sc 0).moduleCatCyclesIso.inv c) =
      K.cycles₀Iso.hom (K.cycles₀Iso.inv c.val)
    rw [Iso.inv_hom_id_apply]
    exact congrArg (fun f => f c) (K.sc 0).moduleCatCyclesIso_inv_iCycles
  change R148QZReducedH0.pointAugmentation (TopCat.of X)
    (K.homologyπ 0 ((K.sc 0).moduleCatCyclesIso.inv c)) = _
  rw [hc]
  rfl

theorem zeroChainAugmentation_simplex (σ : integralSingularSimplex 0 X) (a : QZ) :
    zeroChainAugmentation X (coefficientSimplex R148QZReducedH0.coefficients 0 σ a) = a := by
  let K := R148QZReducedH0.chains.obj (TopCat.of X)
  let T := TopCat.toSSet.obj (TopCat.of X)
  have hs : T.ιChainComplex (R := R148QZReducedH0.coefficients) σ ≫ K.cycles₀Iso.inv =
      K.liftCycles (T.ιChainComplex σ) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).1
    simp [Category.assoc, ChainComplex.cycles₀Iso]
    exact Category.comp_id _
  have h : T.ιChainComplex (R := R148QZReducedH0.coefficients) σ ≫
      K.cycles₀Iso.inv ≫ K.homologyπ 0 ≫
        R148QZReducedH0.pointAugmentation (TopCat.of X) = 𝟙 _ := by
    rw [R148QZReducedH0.pointAugmentation_eq_singularAugmentation]
    simp only [← Category.assoc, hs]
    exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε T
      R148QZReducedH0.coefficients σ
  exact congrArg (fun f => f a) h

private theorem simplexSubinterval_full (n : ℕ) (σ : integralSingularSimplex n X) :
    simplexSubinterval 0 n (by omega) σ = σ := by
  have h : SimplexCategory.subinterval 0 n (show 0 + n ≤ n by omega) = 𝟙 ⦋n⦌ := by
    ext j
    rfl
  simp only [simplexSubinterval, h, op_id]
  exact congrArg (fun f : integralSingularSimplex n X ⟶ integralSingularSimplex n X => f σ)
    ((TopCat.toSSet.obj (TopCat.of X)).map_id (op ⦋n⦌))

/-- Augmenting a top-degree cap chain is exactly cochain evaluation. -/
theorem zeroChainAugmentation_capProduct (k : ℕ)
    (φ : coefficientCochain R148QZReducedH0.coefficients k X)
    (c : (integralSingularChains X).X k) :
    zeroChainAugmentation X (coefficientCapProduct R148QZReducedH0.coefficients k 0 φ c) = φ c := by
  have h : (zeroChainAugmentation X).comp
      (coefficientCapProduct R148QZReducedH0.coefficients k 0 φ) = φ := by
    apply (integralSingularChainBasis k X).ext
    intro σ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply]
    calc
      _ = zeroChainAugmentation X
          (coefficientSimplex R148QZReducedH0.coefficients 0 (simplexSubinterval k 0 le_rfl σ)
            (φ (integralSimplexChain k (simplexSubinterval 0 k (by omega) σ)))) :=
        congrArg (zeroChainAugmentation X)
          (coefficientCapProduct_simplex R148QZReducedH0.coefficients k 0 φ σ)
      _ = φ (integralSimplexChain k (simplexSubinterval 0 k (by omega) σ)) :=
        zeroChainAugmentation_simplex _ _
      _ = φ (integralSimplexChain k σ) :=
        congrArg (fun τ => φ (integralSimplexChain k τ)) (simplexSubinterval_full k σ)
  exact LinearMap.congr_fun h c

theorem zeroChainAugmentation_relativeCap (A : Set X) (k : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k)
    (c : (integralRelativeChains A).X k) :
    zeroChainAugmentation X (qzRelativeCapProductToAbsolute A k 0 φ c) =
      qzRelativeCochainLinearEquiv (TopCat.of X) A k φ
        ((vendorIntegerRelativeChainsIso A).hom.f k c) := by
  obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) k c
  calc
    _ = zeroChainAugmentation X (coefficientCapProduct R148QZReducedH0.coefficients k 0
        (qzRelativeAmbientCochain A k φ) b) :=
      congrArg (zeroChainAugmentation X) (qzRelativeCapProductToAbsolute_π A k 0 φ b)
    _ = qzRelativeAmbientCochain A k φ b := zeroChainAugmentation_capProduct k _ b
    _ = _ := LinearMap.congr_fun (qzRelativeAmbientCochain_factor A k φ) b

/-- The actual cap/UCT evaluation relation, first in the vendor's integral
chain model.  Both homology objects are the original categorical objects. -/
theorem qzRelativeCap_augmentation (A : Set X) (k : ℕ)
    (a : qzRelativeCohomology (TopCat.of X) A k) (c : integralRelativeHomology k A) :
    R148QZReducedH0.pointAugmentation (TopCat.of X)
        (qzRelativeCohomologyCapToAbsolute A k 0 a c) =
      qzRelativeUCT (TopCat.of X) A k a ((vendorIntegerRelativeHomologyIso A k).hom c) := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective
    ((qzRelativeCochains (TopCat.of X) A).sc k) a
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc k) c
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ) k).map (vendorIntegerRelativeChainsIso A).hom
  have hc := moduleHomologyClass_map F c
  change (vendorIntegerRelativeHomologyIso A k).hom _ = _ at hc
  calc
    _ = R148QZReducedH0.pointAugmentation (TopCat.of X)
        (moduleHomologyClass ((R148QZReducedH0.chains.obj (TopCat.of X)).sc 0)
          (qzRelativeCapToAbsoluteCycleMap A k 0 φ c)) :=
      congrArg (R148QZReducedH0.pointAugmentation (TopCat.of X))
        (qzRelativeCohomologyCapToAbsolute_class A k 0 φ c)
    _ = zeroChainAugmentation X (qzRelativeCapToAbsoluteCycleMap A k 0 φ c).val :=
      pointAugmentation_class _
    _ = zeroChainAugmentation X (qzRelativeCapProductToAbsolute A k 0 φ.val c.val) :=
      congrArg (zeroChainAugmentation X) (qzRelativeCapToAbsoluteCycleMap_apply A k 0 φ c)
    _ = qzRelativeCochainLinearEquiv (TopCat.of X) A k φ.val
        ((vendorIntegerRelativeChainsIso A).hom.f k c.val) :=
      zeroChainAugmentation_relativeCap A k φ.val c.val
    _ = qzRelativeUCT (TopCat.of X) A k
        (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) A).sc k) φ)
        (moduleHomologyClass ((IntegerHomology.relativeChains (TopCat.of X) A).sc k)
          (moduleCycleMap F c)) :=
      (qzUCTLinearEquiv_class (IntegerHomology.relativeChains (TopCat.of X) A) k
        φ (moduleCycleMap F c)).symm
    _ = _ := congrArg (qzRelativeUCT (TopCat.of X) A k
      (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) A).sc k) φ)) hc.symm

/-- Augmenting the actual cap on an actual integer homology class is
evaluation of the natural injective UCT character on that same class. -/
theorem qzActualRelativeCap_augmentation (A : Set X) (k : ℕ)
    (a : qzRelativeCohomology (TopCat.of X) A k)
    (c : IntegerHomology.relativeHomology (TopCat.of X) A k) :
    R148QZReducedH0.pointAugmentation (TopCat.of X)
        (qzActualRelativeCohomologyCapToAbsolute A k 0 a c) =
      qzRelativeUCT (TopCat.of X) A k a c := by
  change R148QZReducedH0.pointAugmentation (TopCat.of X)
    (qzRelativeCohomologyCapToAbsolute A k 0 a ((vendorIntegerRelativeHomologyIso A k).inv c)) = _
  exact (qzRelativeCap_augmentation A k a ((vendorIntegerRelativeHomologyIso A k).inv c)).trans
    (congrArg (qzRelativeUCT (TopCat.of X) A k a)
      ((vendorIntegerRelativeHomologyIso A k).toLinearEquiv.apply_symm_apply c))

/-- A genuine local top-degree cap theorem.  The only algebraic input is
that the supplied actual integer orientation generates the relative group. -/
theorem qzActualRelativeCap_bijective_of_generator [PathConnectedSpace X]
    (A : Set X) (k : ℕ) (c : IntegerHomology.relativeHomology (TopCat.of X) A k)
    (hc : Function.Bijective (fun z : ℤ => z • c)) :
    Function.Bijective (fun a : qzRelativeCohomology (TopCat.of X) A k =>
      qzActualRelativeCohomologyCapToAbsolute A k 0 a c) := by
  have he := qzUCT_evaluation_bijective_of_generator
    (IntegerHomology.relativeChains (TopCat.of X) A) k c hc
  have haug := (ModuleCat.mono_iff_injective
    (R148QZReducedH0.pointAugmentation (TopCat.of X))).mp inferInstance
  constructor
  · intro a b hab
    apply he.1
    change qzRelativeUCT (TopCat.of X) A k a c = qzRelativeUCT (TopCat.of X) A k b c
    exact (qzActualRelativeCap_augmentation A k a c).symm.trans
      ((congrArg (R148QZReducedH0.pointAugmentation (TopCat.of X)) hab).trans
        (qzActualRelativeCap_augmentation A k b c))
  · intro b
    obtain ⟨a, ha⟩ := he.2 (R148QZReducedH0.pointAugmentation (TopCat.of X) b)
    refine ⟨a, haug ?_⟩
    rw [qzActualRelativeCap_augmentation]
    exact ha

/-- Explicit integer coordinate at every Euclidean point in dimension at
least two, transported by the established actual chain-model isomorphism. -/
def actualEuclideanLocalTopEquiv (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hd : Module.finrank ℝ E = n + 2) (p : E) :
    IntegerHomology.relativeHomology (TopCat.of E) ({p}ᶜ : Set E) (n + 2) ≃ₗ[ℤ] ℤ :=
  (vendorIntegerRelativeHomologyIso ({p}ᶜ : Set E) (n + 2)).symm.toLinearEquiv.trans
    (integralEuclideanLocalTopEquiv E n hd p)

def actualEuclideanLocalOrientation (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hd : Module.finrank ℝ E = n + 2) (p : E) :
    IntegerHomology.relativeHomology (TopCat.of E) ({p}ᶜ : Set E) (n + 2) :=
  (actualEuclideanLocalTopEquiv E n hd p).symm 1

theorem actualEuclideanLocalOrientation_generator (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hd : Module.finrank ℝ E = n + 2) (p : E) :
    Function.Bijective (fun z : ℤ => z • actualEuclideanLocalOrientation E n hd p) := by
  let e := actualEuclideanLocalTopEquiv E n hd p
  have h (z : ℤ) : e (z • actualEuclideanLocalOrientation E n hd p) = z := by
    rw [map_zsmul]
    change z • e (e.symm 1) = z
    rw [e.apply_symm_apply]
    exact mul_one z
  constructor
  · intro z w hzw
    exact (h z).symm.trans ((congrArg e hzw).trans (h w))
  · intro c
    exact ⟨e c, e.injective (h (e c))⟩

theorem qzEuclideanLocalCap_bijective (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hd : Module.finrank ℝ E = n + 2) (p : E) :
    Function.Bijective (fun a : qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) (n + 2) =>
      qzActualRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E) (n + 2) 0 a
        (actualEuclideanLocalOrientation E n hd p)) :=
  qzActualRelativeCap_bijective_of_generator ({p}ᶜ : Set E) (n + 2) _
    (actualEuclideanLocalOrientation_generator E n hd p)

/-- In all finite real dimensions, the fixed library supplies an actual
integer local generator, and that same generator gives Q/Z cap bijectivity. -/
theorem exists_qzNormedLocalCap_bijective (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : E) :
    ∃ c : IntegerHomology.relativeHomology (TopCat.of E) ({p}ᶜ : Set E) (Module.finrank ℝ E),
      Function.Bijective (fun z : ℤ => z • c) ∧
      Function.Bijective (fun a : qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E)
          (Module.finrank ℝ E) =>
        qzActualRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E) (Module.finrank ℝ E) 0 a c) := by
  obtain ⟨c, hc⟩ := exists_integralLocalHomology_generator p
  let e := (vendorIntegerRelativeHomologyIso ({p}ᶜ : Set E) (Module.finrank ℝ E)).toLinearEquiv
  have hgen : Function.Bijective (fun z : ℤ => z • e c) := by
    simpa only [Function.comp_def, map_zsmul] using e.bijective.comp hc
  exact ⟨e c, hgen, qzActualRelativeCap_bijective_of_generator _ _ _ hgen⟩

end RauzyN4.R148QZLocalCapDuality
