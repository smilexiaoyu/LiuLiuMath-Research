import RauzyN4.R148QZCapBoundary
import RauzyN4.R148QZRelativeCohomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCapToAbsolute

/-!
Relative Q/Z cochains cap integral relative chains to absolute Q/Z chains.

The cochain input is the existing `qzRelativeCochains`, namely integer-linear
Hom of the original relative chain quotient into Q/Z.  The orientation input
is the vendor's actual relative integer chain complex; the two integer chain
models are explicitly identified, naturally, by descending the actual
coefficient isomorphism through the actual subspace-inclusion cokernel.

The relative cochain pulls back to an ambient cochain vanishing on subspace
chains.  The actual cap naturality theorem then proves that capping kills
the kernel of the relative-chain projection.  Thus the resulting absolute
Q/Z chain is independent of the chosen relative-chain representative.
No homology-level quotient, Poincare duality, or geometric conclusion is
asserted here.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology
open RauzyN4.R148QZCapChains RauzyN4.R148QZCapBoundary
open RauzyN4.R148QZRelativeCohomology

namespace RauzyN4.R148QZRelativeCapChains

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The coefficient isomorphism descends through the actual inclusion cokernel. -/
def vendorIntegerRelativeChainsIso (A : Set X) :
    integralRelativeChains A ≅ IntegerHomology.relativeChains (TopCat.of X) A :=
  cokernel.mapIso (integralSingularChainMap (singularSubspaceInclusion A))
    (IntegerHomology.chains.map (IntegerHomology.inclusion (TopCat.of X) A))
    (vendorIntegerChainsIso A) (vendorIntegerChainsIso X)
    (vendorIntegerChainsIso_natural (singularSubspaceInclusion A))

/-- This is an isomorphism of the original quotient diagrams, not of abstract ranks. -/
@[reassoc] theorem vendorIntegerRelativeChainsIso_π (A : Set X) :
    (integralRelativeChainSequence A).g ≫ (vendorIntegerRelativeChainsIso A).hom =
      (vendorIntegerChainsIso X).hom ≫ (IntegerHomology.pairSequence (TopCat.of X) A).g :=
  cokernel.π_desc _ _ _

/-- The quotient model change commutes with every actual pair map. -/
@[reassoc] theorem vendorIntegerRelativeChainsIso_natural
    (f : ContinuousMap X Y) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    integralRelativeChainMap f hf ≫ (vendorIntegerRelativeChainsIso B).hom =
      (vendorIntegerRelativeChainsIso A).hom ≫
        IntegerHomology.relativeChainsMap (TopCat.ofHom f) hf := by
  apply (cancel_epi (cokernel.π
    (integralSingularChainMap (singularSubspaceInclusion A)))).1
  change (integralRelativeChainSequence A).g ≫
      (integralRelativeChainMap f hf ≫ (vendorIntegerRelativeChainsIso B).hom) =
    (integralRelativeChainSequence A).g ≫
      ((vendorIntegerRelativeChainsIso A).hom ≫
        IntegerHomology.relativeChainsMap (TopCat.ofHom f) hf)
  have hmap : integralSingularChainMap f ≫ (integralRelativeChainSequence B).g =
      (integralRelativeChainSequence A).g ≫ integralRelativeChainMap f hf :=
    (integralRelativeSequenceMap f hf).comm₂₃
  have hquot : (IntegerHomology.pairSequence (TopCat.of X) A).g ≫
      IntegerHomology.relativeChainsMap (TopCat.ofHom f) hf =
      IntegerHomology.chains.map (TopCat.ofHom f) ≫
        (IntegerHomology.pairSequence (TopCat.of Y) B).g :=
    IntegerHomology.quotient_map_comm (TopCat.ofHom f) hf
  calc
    _ = ((integralRelativeChainSequence A).g ≫ integralRelativeChainMap f hf) ≫
        (vendorIntegerRelativeChainsIso B).hom := (Category.assoc _ _ _).symm
    _ = (integralSingularChainMap f ≫ (integralRelativeChainSequence B).g) ≫
        (vendorIntegerRelativeChainsIso B).hom :=
      congrArg (fun t : integralSingularChains X ⟶ integralRelativeChains B =>
        t ≫ (vendorIntegerRelativeChainsIso B).hom) hmap.symm
    _ = integralSingularChainMap f ≫
        ((integralRelativeChainSequence B).g ≫ (vendorIntegerRelativeChainsIso B).hom) :=
      Category.assoc _ _ _
    _ = integralSingularChainMap f ≫
        ((vendorIntegerChainsIso Y).hom ≫ (IntegerHomology.pairSequence (TopCat.of Y) B).g) :=
      congrArg (fun t : integralSingularChains Y ⟶
        IntegerHomology.relativeChains (TopCat.of Y) B => integralSingularChainMap f ≫ t)
        (vendorIntegerRelativeChainsIso_π B)
    _ = (integralSingularChainMap f ≫ (vendorIntegerChainsIso Y).hom) ≫
        (IntegerHomology.pairSequence (TopCat.of Y) B).g := (Category.assoc _ _ _).symm
    _ = ((vendorIntegerChainsIso X).hom ≫ IntegerHomology.chains.map (TopCat.ofHom f)) ≫
        (IntegerHomology.pairSequence (TopCat.of Y) B).g :=
      congrArg (fun t : integralSingularChains X ⟶
        IntegerHomology.chains.obj (TopCat.of Y) =>
          t ≫ (IntegerHomology.pairSequence (TopCat.of Y) B).g)
        (vendorIntegerChainsIso_natural f)
    _ = (vendorIntegerChainsIso X).hom ≫
        (IntegerHomology.chains.map (TopCat.ofHom f) ≫
          (IntegerHomology.pairSequence (TopCat.of Y) B).g) := Category.assoc _ _ _
    _ = (vendorIntegerChainsIso X).hom ≫
        ((IntegerHomology.pairSequence (TopCat.of X) A).g ≫
          IntegerHomology.relativeChainsMap (TopCat.ofHom f) hf) :=
      congrArg (fun t : IntegerHomology.chains.obj (TopCat.of X) ⟶
        IntegerHomology.relativeChains (TopCat.of Y) B =>
          (vendorIntegerChainsIso X).hom ≫ t) hquot.symm
    _ = ((vendorIntegerChainsIso X).hom ≫ (IntegerHomology.pairSequence (TopCat.of X) A).g) ≫
        IntegerHomology.relativeChainsMap (TopCat.ofHom f) hf := (Category.assoc _ _ _).symm
    _ = ((integralRelativeChainSequence A).g ≫ (vendorIntegerRelativeChainsIso A).hom) ≫
        IntegerHomology.relativeChainsMap (TopCat.ofHom f) hf :=
      congrArg (fun t : integralSingularChains X ⟶
        IntegerHomology.relativeChains (TopCat.of X) A =>
          t ≫ IntegerHomology.relativeChainsMap (TopCat.ofHom f) hf)
        (vendorIntegerRelativeChainsIso_π A).symm
    _ = _ := Category.assoc _ _ _

/-- Pull the actual relative Q/Z cochain back along the original quotient,
and express the result on the vendor integral orientation-chain model. -/
def qzRelativeAmbientCochain (A : Set X) (k : ℕ) :
    (qzRelativeCochains (TopCat.of X) A).X k →ₗ[ℤ]
      coefficientCochain R148QZReducedH0.coefficients k X where
  toFun φ := (qzRelativeCochainLinearEquiv (TopCat.of X) A k φ).comp
    (((IntegerHomology.pairSequence (TopCat.of X) A).g.f k).hom.comp
      ((vendorIntegerChainsIso X).hom.f k).hom)
  map_add' φ ψ := by
    ext c
    simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply]
  map_smul' z φ := by
    ext c
    simp only [map_smul, LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]

/-- The same cochain is obtained by the previously constructed actual
relative-to-absolute cochain map. -/
theorem qzRelativeAmbientCochain_eq (A : Set X) (k : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k) :
    qzRelativeAmbientCochain A k φ =
      qzCochainOnVendor X k ((qzPairSequence (TopCat.of X) A).f.f k φ) := by
  ext c
  rfl

/-- The quotient-model isomorphism is the actual factor in the cochain formula. -/
theorem qzRelativeAmbientCochain_factor (A : Set X) (k : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k) :
    qzRelativeAmbientCochain A k φ =
      ((qzRelativeCochainLinearEquiv (TopCat.of X) A k φ).comp
        ((vendorIntegerRelativeChainsIso A).hom.f k).hom).comp
          ((integralRelativeChainSequence A).g.f k).hom := by
  ext c
  exact congrArg (qzRelativeCochainLinearEquiv (TopCat.of X) A k φ)
    (congrArg (fun g : integralSingularChains X ⟶
      IntegerHomology.relativeChains (TopCat.of X) A => g.f k c)
        (vendorIntegerRelativeChainsIso_π A)).symm

/-- Relative cochains vanish on the actual subspace chains. -/
theorem qzRelativeAmbientCochain_pullback_zero (A : Set X) (k : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k) :
    (qzRelativeAmbientCochain A k φ).comp
      ((integralSingularChainMap (singularSubspaceInclusion A)).f k).hom = 0 := by
  rw [qzRelativeAmbientCochain_factor]
  ext c
  have hzero : (integralRelativeChainSequence A).g.f k
      ((integralSingularChainMap (singularSubspaceInclusion A)).f k c) = 0 :=
    congrArg (fun g : integralSingularChains A ⟶ integralRelativeChains A => g.f k c)
      (cokernel.condition (integralSingularChainMap (singularSubspaceInclusion A)))
  change qzRelativeCochainLinearEquiv (TopCat.of X) A k φ
    ((vendorIntegerRelativeChainsIso A).hom.f k
      ((integralRelativeChainSequence A).g.f k
        ((integralSingularChainMap (singularSubspaceInclusion A)).f k c))) = 0
  rw [hzero, map_zero, map_zero]

/-- This pullback respects the actual cochain differential. -/
theorem qzRelativeAmbientCochain_d (A : Set X) (i j : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X i) :
    qzRelativeAmbientCochain A j ((qzRelativeCochains (TopCat.of X) A).d i j φ) =
      coefficientCoboundary R148QZReducedH0.coefficients i j
        (qzRelativeAmbientCochain A i φ) := by
  have hφ : (qzPairSequence (TopCat.of X) A).f.f j
      ((qzRelativeCochains (TopCat.of X) A).d i j φ) =
      (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).d i j
        ((qzPairSequence (TopCat.of X) A).f.f i φ) :=
    (congrArg (fun g : (qzRelativeCochains (TopCat.of X) A).X i ⟶
      (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).X j => g φ)
        ((qzPairSequence (TopCat.of X) A).f.comm i j)).symm
  simp only [qzRelativeAmbientCochain_eq]
  rw [hφ, qzCochainOnVendor_d]

/-- Naturality uses the existing relative cochain pair map and original
integer singular-chain map on the ambient space. -/
theorem qzRelativeAmbientCochain_natural (k : ℕ) (f : ContinuousMap X Y)
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (φ : (qzRelativeCochains (TopCat.of Y) B).X k) :
    qzRelativeAmbientCochain A k
        ((qzRelativeCochainMap (TopCat.ofHom f) hf).f k φ) =
      (qzRelativeAmbientCochain B k φ).comp ((integralSingularChainMap f).f k).hom := by
  have hφ : (qzPairSequence (TopCat.of X) A).f.f k
      ((qzRelativeCochainMap (TopCat.ofHom f) hf).f k φ) =
      (R148InjectiveHomologyDual.qzCochainMap
        (IntegerHomology.chains.map (TopCat.ofHom f))).f k
        ((qzPairSequence (TopCat.of Y) B).f.f k φ) :=
    congrArg (fun g : qzRelativeCochains (TopCat.of Y) B ⟶
      R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X) => g.f k φ)
        (qzPairSequenceMap (TopCat.ofHom f) hf).comm₁₂
  simp only [qzRelativeAmbientCochain_eq]
  rw [hφ, qzCochainOnVendor_natural]

/-- Actual cap naturality proves the required kernel containment. -/
theorem qzRelativeAmbientCap_ker (A : Set X) (k m : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k) :
    LinearMap.ker ((integralRelativeChainSequence A).g.f (k + m)).hom ≤
      LinearMap.ker (coefficientCapProduct R148QZReducedH0.coefficients k m
        (qzRelativeAmbientCochain A k φ)) := by
  intro c hc
  change (integralRelativeChainSequence A).g.f (k + m) c = 0 at hc
  obtain ⟨b, rfl⟩ := (chainCokernelπ_eq_zero_iff
    (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c).1 hc
  have h := LinearMap.congr_fun
    (coefficientCapProduct_natural R148QZReducedH0.coefficients k m
      (singularSubspaceInclusion A) (qzRelativeAmbientCochain A k φ)) b
  change (coefficientChainMap R148QZReducedH0.coefficients
      (singularSubspaceInclusion A)).f m
    (coefficientCapProduct R148QZReducedH0.coefficients k m
      ((qzRelativeAmbientCochain A k φ).comp
        ((integralSingularChainMap (singularSubspaceInclusion A)).f k).hom) b) = _ at h
  rw [qzRelativeAmbientCochain_pullback_zero, map_zero, LinearMap.zero_apply, map_zero] at h
  exact h.symm

private local instance quotientIntegerModule (M : Type*) [AddCommGroup M]
    [Module ℤ M] (S : Submodule ℤ M) : Module ℤ (M ⧸ S) :=
  Submodule.Quotient.module S

private def relativeCochainCapLinear (A : Set X) (k m : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k) :
    (integralRelativeChains A).X (k + m) →ₗ[ℤ]
      (R148QZReducedH0.chains.obj (TopCat.of X)).X m :=
  (LinearMap.ker ((integralRelativeChainSequence A).g.f (k + m)).hom).liftQ
      (coefficientCapProduct R148QZReducedH0.coefficients k m (qzRelativeAmbientCochain A k φ))
      (qzRelativeAmbientCap_ker A k m φ) |>.comp
    ((((integralRelativeChainSequence A).g.f (k + m)).hom.quotKerEquivOfSurjective
      (chainCokernelπ_surjective _ (k + m))).symm.toLinearMap)

private theorem relativeCochainCapLinear_π (A : Set X) (k m : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k)
    (c : (integralSingularChains X).X (k + m)) :
    relativeCochainCapLinear A k m φ ((integralRelativeChainSequence A).g.f (k + m) c) =
      coefficientCapProduct R148QZReducedH0.coefficients k m
        (qzRelativeAmbientCochain A k φ) c := by
  let π := ((integralRelativeChainSequence A).g.f (k + m)).hom
  let ψ := coefficientCapProduct R148QZReducedH0.coefficients k m
    (qzRelativeAmbientCochain A k φ)
  exact congrArg (π.ker.liftQ ψ (qzRelativeAmbientCap_ker A k m φ))
    (LinearMap.quotKerEquivOfSurjective_symm_apply π
      (chainCokernelπ_surjective _ (k + m)) c)

/-- Bilinear cap from actual Q/Z relative cochains and integral relative
chains to the actual absolute Q/Z chain object. -/
def qzRelativeCapProductToAbsolute (A : Set X) (k m : ℕ) :
    (qzRelativeCochains (TopCat.of X) A).X k →ₗ[ℤ]
      (integralRelativeChains A).X (k + m) →ₗ[ℤ]
        (R148QZReducedH0.chains.obj (TopCat.of X)).X m where
  toFun := relativeCochainCapLinear A k m
  map_add' φ ψ := by
    ext c
    obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
      (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c
    change relativeCochainCapLinear A k m (φ + ψ)
        ((integralRelativeChainSequence A).g.f (k + m) b) =
      relativeCochainCapLinear A k m φ ((integralRelativeChainSequence A).g.f (k + m) b) +
        relativeCochainCapLinear A k m ψ ((integralRelativeChainSequence A).g.f (k + m) b)
    erw [relativeCochainCapLinear_π, relativeCochainCapLinear_π,
      relativeCochainCapLinear_π, map_add, map_add, LinearMap.add_apply]
  map_smul' z φ := by
    ext c
    obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
      (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c
    change relativeCochainCapLinear A k m (z • φ)
        ((integralRelativeChainSequence A).g.f (k + m) b) =
      z • relativeCochainCapLinear A k m φ ((integralRelativeChainSequence A).g.f (k + m) b)
    erw [relativeCochainCapLinear_π, relativeCochainCapLinear_π,
      map_smul, map_smul]
    exact map_zsmul
      (LinearMap.applyₗ (R := ℤ)
        (M₂ := (coefficientChains R148QZReducedH0.coefficients X).X m) b)
      z (coefficientCapProduct R148QZReducedH0.coefficients k m
        (qzRelativeAmbientCochain A k φ))

/-- Exact representative formula on the original relative projection. -/
theorem qzRelativeCapProductToAbsolute_π (A : Set X) (k m : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k)
    (c : (integralSingularChains X).X (k + m)) :
    qzRelativeCapProductToAbsolute A k m φ
        ((integralRelativeChainSequence A).g.f (k + m) c) =
      coefficientCapProduct R148QZReducedH0.coefficients k m
        (qzRelativeAmbientCochain A k φ) c :=
  relativeCochainCapLinear_π A k m φ c

/-- The representative formula also uses the prior R-to-S absolute cap directly. -/
theorem qzRelativeCapProductToAbsolute_π_qzCap (A : Set X) (k m : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k)
    (c : (integralSingularChains X).X (k + m)) :
    qzRelativeCapProductToAbsolute A k m φ
        ((integralRelativeChainSequence A).g.f (k + m) c) =
      qzCapProduct k m ((qzPairSequence (TopCat.of X) A).f.f k φ) c := by
  rw [qzRelativeCapProductToAbsolute_π, qzRelativeAmbientCochain_eq]
  rfl

/-- The exact actual-pair-map cap square.  Both chain maps and the
relative cochain pullback are the previously defined singular ones. -/
theorem qzRelativeCapProductToAbsolute_natural (k m : ℕ) (f : ContinuousMap X Y)
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (φ : (qzRelativeCochains (TopCat.of Y) B).X k) :
    ((R148QZReducedH0.chains.map (TopCat.ofHom f)).f m).hom.comp
        (qzRelativeCapProductToAbsolute A k m
          ((qzRelativeCochainMap (TopCat.ofHom f) hf).f k φ)) =
      (qzRelativeCapProductToAbsolute B k m φ).comp
        ((integralRelativeChainMap f hf).f (k + m)).hom := by
  ext c
  obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c
  have hπ : (integralRelativeChainMap f hf).f (k + m)
      ((integralRelativeChainSequence A).g.f (k + m) b) =
      (integralRelativeChainSequence B).g.f (k + m) ((integralSingularChainMap f).f (k + m) b) :=
    (congrArg (fun g : integralSingularChains X ⟶ integralRelativeChains B => g.f (k + m) b)
      (integralRelativeSequenceMap f hf).comm₂₃).symm
  change (R148QZReducedH0.chains.map (TopCat.ofHom f)).f m
    (qzRelativeCapProductToAbsolute A k m _
      ((integralRelativeChainSequence A).g.f (k + m) b)) =
    qzRelativeCapProductToAbsolute B k m φ ((integralRelativeChainMap f hf).f (k + m)
      ((integralRelativeChainSequence A).g.f (k + m) b))
  rw [qzRelativeCapProductToAbsolute_π, hπ, qzRelativeCapProductToAbsolute_π,
    qzRelativeAmbientCochain_natural]
  exact LinearMap.congr_fun
    (coefficientCapProduct_natural R148QZReducedH0.coefficients k m f
      (qzRelativeAmbientCochain B k φ)) b

/-- Signed boundary identity after the actual relative-chain descent. -/
theorem qzRelativeCapProductToAbsolute_boundary (A : Set X) (k m : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k)
    (c : (integralRelativeChains A).X (k + m + 1)) :
    qzRelativeCapProductToAbsolute A k m φ
        ((integralRelativeChains A).d (k + m + 1) (k + m) c) =
      qzRelativeCapProductToAbsolute A (k + 1) m
        ((qzRelativeCochains (TopCat.of X) A).d k (k + 1) φ)
        (((integralRelativeChains A).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom c) +
      (-1 : ℤ) ^ k • (R148QZReducedH0.chains.obj (TopCat.of X)).d (m + 1) m
        (qzRelativeCapProductToAbsolute A k (m + 1) φ c) := by
  obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) (k + m + 1) c
  have hd : (integralRelativeChains A).d (k + m + 1) (k + m)
      ((integralRelativeChainSequence A).g.f (k + m + 1) b) =
      (integralRelativeChainSequence A).g.f (k + m)
        ((integralSingularChains X).d (k + m + 1) (k + m) b) :=
    congrArg (fun g : (integralSingularChains X).X (k + m + 1) ⟶
      (integralRelativeChains A).X (k + m) => g b)
      ((integralRelativeChainSequence A).g.comm (k + m + 1) (k + m))
  have hcast : ((integralRelativeChains A).XIsoOfEq
      (show k + m + 1 = (k + 1) + m by omega)).hom
        ((integralRelativeChainSequence A).g.f (k + m + 1) b) =
      (integralRelativeChainSequence A).g.f ((k + 1) + m)
        (((integralSingularChains X).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom b) :=
    congrArg (fun g : (integralSingularChains X).X (k + m + 1) ⟶
      (integralRelativeChains A).X ((k + 1) + m) => g b)
      (HomologicalComplex.XIsoOfEq_hom_naturality (integralRelativeChainSequence A).g
        (show k + m + 1 = (k + 1) + m by omega))
  change qzRelativeCapProductToAbsolute A k m φ
    ((integralRelativeChains A).d (k + m + 1) (k + m)
      ((integralRelativeChainSequence A).g.f (k + m + 1) b)) = _
  erw [hd, qzRelativeCapProductToAbsolute_π, hcast,
    qzRelativeCapProductToAbsolute_π, qzRelativeCapProductToAbsolute_π,
    qzRelativeAmbientCochain_d]
  exact LinearMap.congr_fun
    (coefficientCapProduct_boundary R148QZReducedH0.coefficients k m
      (qzRelativeAmbientCochain A k φ)) b

/-- A genuine relative cocycle and relative integral cycle produce an
absolute Q/Z cycle, with no cycle representative choices in the result. -/
theorem qzRelativeCapProductToAbsolute_boundary_eq_zero (A : Set X) (k m : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k)
    (hφ : (qzRelativeCochains (TopCat.of X) A).d k (k + 1) φ = 0)
    (c : (integralRelativeChains A).X (k + m + 1))
    (hc : (integralRelativeChains A).d (k + m + 1) (k + m) c = 0) :
    (R148QZReducedH0.chains.obj (TopCat.of X)).d (m + 1) m
      (qzRelativeCapProductToAbsolute A k (m + 1) φ c) = 0 := by
  have h := qzRelativeCapProductToAbsolute_boundary A k m φ c
  rw [hc, hφ, map_zero, map_zero, LinearMap.zero_apply, zero_add] at h
  rcases Nat.even_or_odd k with hk | hk
  · simpa only [hk.neg_one_pow, one_zsmul] using h.symm
  · simpa only [hk.neg_one_pow, neg_one_zsmul, neg_eq_zero] using h.symm

end RauzyN4.R148QZRelativeCapChains
