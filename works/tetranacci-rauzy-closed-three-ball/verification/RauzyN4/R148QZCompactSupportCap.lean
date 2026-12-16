import RauzyN4.R148QZRelativeCapHomology
import RauzyN4.R148QZCompactSupportOpen
import RauzyN4.R148AmbientOrientation

/-! The actual Q/Z compact-support cap map.

A compatible family of actual relative integer classes caps every supported
Q/Z cohomology class.  Actual pair-map naturality proves support compatibility,
so the map descends to the already defined compact-support colimit.  The same
actual maps give its square with extension by zero on a literal open subspace.
No cap bijectivity or Poincare duality is an input or conclusion here.
-/

noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace RauzyN4.R148QZCompactSupportCap

open R148QZRelativeCohomology R148QZRelativeCapHomology
open R148QZCompactSupport R148QZCompactSupportOpen

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

private local instance compactCapIntegerComm (M : Type*) [AddCommGroup M] [h : Module ℤ M] :
    @SMulCommClass ℤ ℤ M h.toSMul h.toSMul :=
  @smulCommClass_self ℤ M inferInstance h.toMulAction

private local instance compactCapIntegerLinearModule (M N : Type*)
    [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N] :
    Module ℤ (M →ₗ[ℤ] N) := LinearMap.module

private def intLinearOfAddHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' z x := by
    simpa only [Int.cast_id, RingHom.id_apply] using! map_intCast_smul f ℤ ℤ z x

variable (X : TopCat.{0})

local instance compactDecidableEq : DecidableEq (Compacts X) := Classical.decEq _

/-- Integral relative classes with the actual complementary-pair restriction
equations.  Local generation is a separate condition, unnecessary for descent. -/
structure CompatibleIntegerFamily (n : ℕ) where
  classAt : ∀ K : Compacts X, IntegerHomology.relativeHomology X (K : Set X)ᶜ n
  restriction : ∀ (K L : Compacts X) (hKL : K ≤ L),
    IntegerHomology.relativeHomologyMap (𝟙 X) (complement_mapsTo X K L hKL) n
      (classAt L) = classAt K

/-! Integer-linear maps out of the existing End(Q/Z)-module colimit.

The underlying additive quotient is literally the existing direct limit.
This does not replace it by a second colimit or put an unproved End(Q/Z)
module structure on the Q/Z singular homology target.
-/

def liftInt (k : ℕ) {M : Type} [AddCommGroup M] [Module ℤ M]
    (f : ∀ K : Compacts X, supportFamily X k K →ₗ[ℤ] M)
    (hf : ∀ K L hKL a, f L (supportMap X k K L hKL a) = f K a) :
    CompactCohomology X k →ₗ[ℤ] M :=
  intLinearOfAddHom <|
    AddCon.lift _ (DirectSum.toAddMonoid (fun K => (f K).toAddMonoidHom))
      (AddCon.addConGen_le.2 (fun _ _ h => by
        cases h with
        | of_map hKL a =>
          simpa only [AddCon.ker_rel, DirectSum.lof_eq_of, DirectSum.toAddMonoid_of, LinearMap.toAddMonoidHom_coe] using
            (hf _ _ hKL a).symm))

@[simp] theorem liftInt_ofSupport (k : ℕ) {M : Type} [AddCommGroup M] [Module ℤ M]
    (f : ∀ K : Compacts X, supportFamily X k K →ₗ[ℤ] M)
    (hf : ∀ K L hKL a, f L (supportMap X k K L hKL a) = f K a)
    (K : Compacts X) (a : supportFamily X k K) :
    liftInt X k f hf (ofSupport X k K a) = f K a :=
  DirectSum.toAddMonoid_of (fun K => (f K).toAddMonoidHom) K a

theorem liftInt_unique (k : ℕ) {M : Type} [AddCommGroup M] [Module ℤ M]
    (f g : CompactCohomology X k →ₗ[ℤ] M)
    (h : ∀ K a, f (ofSupport X k K a) = g (ofSupport X k K a)) : f = g := by
  ext a
  obtain ⟨K, a, rfl⟩ := exists_support_representative X k a
  exact h K a

/-- Naturality of the actual cap under the identity complementary-pair map
is exactly the compatibility needed by the actual support colimit. -/
theorem supportCap_compatible (k m : ℕ) (c : CompatibleIntegerFamily X (k + m))
    (K L : Compacts X) (hKL : K ≤ L) (a : supportFamily X k K) :
    qzActualRelativeCohomologyCapToAbsolute (L : Set X)ᶜ k m
        (supportMap X k K L hKL a) (c.classAt L) =
      qzActualRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m a (c.classAt K) := by
  have h := qzActualRelativeCohomologyCapToAbsolute_natural k m (ContinuousMap.id X)
    (complement_mapsTo X K L hKL) a (c.classAt L)
  change R148QZReducedH0.homologyMap (𝟙 X) m
    (qzActualRelativeCohomologyCapToAbsolute (L : Set X)ᶜ k m
      (supportMap X k K L hKL a) (c.classAt L)) =
    qzActualRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m a
      (IntegerHomology.relativeHomologyMap (𝟙 X) (complement_mapsTo X K L hKL)
        (k + m) (c.classAt L)) at h
  rw [R148QZReducedH0.homologyMap_id] at h
  change qzActualRelativeCohomologyCapToAbsolute (L : Set X)ᶜ k m
      (supportMap X k K L hKL a) (c.classAt L) =
    qzActualRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m a
      (IntegerHomology.relativeHomologyMap (𝟙 X) (complement_mapsTo X K L hKL)
        (k + m) (c.classAt L)) at h
  rw [c.restriction K L hKL] at h
  exact h

/-- The actual Q/Z compact-support cap, with actual integer orientation
classes and the original Q/Z singular homology target. -/
def compactSupportCap (k m : ℕ) (c : CompatibleIntegerFamily X (k + m)) :
    CompactCohomology X k →ₗ[ℤ] R148QZReducedH0.homology X m :=
  liftInt X k
    (fun K => (qzActualRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m).flip (c.classAt K))
    (supportCap_compatible X k m c)

@[simp] theorem compactSupportCap_ofSupport (k m : ℕ)
    (c : CompatibleIntegerFamily X (k + m)) (K : Compacts X) (a : supportFamily X k K) :
    compactSupportCap X k m c (ofSupport X k K a) =
      qzActualRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m a (c.classAt K) :=
  liftInt_ofSupport X k _ _ K a

theorem compactSupportCap_unique (k m : ℕ) (c : CompatibleIntegerFamily X (k + m))
    (D : CompactCohomology X k →ₗ[ℤ] R148QZReducedH0.homology X m)
    (hD : ∀ K a, D (ofSupport X k K a) =
      qzActualRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m a (c.classAt K)) :
    D = compactSupportCap X k m c := by
  apply liftInt_unique X k
  intro K a
  rw [hD K a, compactSupportCap_ofSupport]

theorem exists_unique_compactSupportCap (k m : ℕ)
    (c : CompatibleIntegerFamily X (k + m)) :
    ∃! D : CompactCohomology X k →ₗ[ℤ] R148QZReducedH0.homology X m,
      ∀ K a, D (ofSupport X k K a) =
        qzActualRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m a (c.classAt K) :=
  ⟨compactSupportCap X k m c, compactSupportCap_ofSupport X k m c,
    fun D hD => compactSupportCap_unique X k m c D hD⟩

section OpenNaturality

variable [T2Space X]

/-- The already accepted extension-by-zero map, retaining only its
integer-linear structure for the cap square. -/
def extensionByZeroInt (U : Set X) (hU : IsOpen U) (k : ℕ) :
    CompactCohomology (TopCat.of U) k →ₗ[ℤ] CompactCohomology X k :=
  intLinearOfAddHom (extensionByZero X U hU k).toAddMonoidHom

@[simp] theorem extensionByZeroInt_apply (U : Set X) (hU : IsOpen U) (k : ℕ)
    (a : CompactCohomology (TopCat.of U) k) :
    extensionByZeroInt X U hU k a = extensionByZero X U hU k a := rfl

/-- The actual cap square at one compact support, using the inverse of
actual excision and the actual map of the integral relative classes. -/
theorem compactSupportCap_extensionAtSupport (U : Set X) (hU : IsOpen U) (k m : ℕ)
    (cU : CompatibleIntegerFamily (TopCat.of U) (k + m))
    (cX : CompatibleIntegerFamily X (k + m))
    (hc : ∀ K : Compacts U,
      IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion X U)
          (supportInclusion_mapsTo X U K) (k + m) (cU.classAt K) =
        cX.classAt (supportInAmbient X U K))
    (K : Compacts U) (a : supportFamily (TopCat.of U) k K) :
    R148QZReducedH0.homologyMap (IntegerHomology.inclusion X U) m
        (qzActualRelativeCohomologyCapToAbsolute (K : Set U)ᶜ k m a (cU.classAt K)) =
      qzActualRelativeCohomologyCapToAbsolute
        (supportInAmbient X U K : Set X)ᶜ k m
        (extensionAtSupport X U hU k K a) (cX.classAt (supportInAmbient X U K)) := by
  have h := qzActualRelativeCohomologyCapToAbsolute_natural k m
    (IntegerHomology.inclusion X U).hom (supportInclusion_mapsTo X U K)
    (extensionAtSupport X U hU k K a) (cU.classAt K)
  change R148QZReducedH0.homologyMap (IntegerHomology.inclusion X U) m
      (qzActualRelativeCohomologyCapToAbsolute (K : Set U)ᶜ k m
        (supportRestriction X U k K (extensionAtSupport X U hU k K a)) (cU.classAt K)) =
    qzActualRelativeCohomologyCapToAbsolute (supportInAmbient X U K : Set X)ᶜ k m
      (extensionAtSupport X U hU k K a)
      (IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion X U)
        (supportInclusion_mapsTo X U K) (k + m) (cU.classAt K)) at h
  rwa [supportRestriction_extensionAtSupport, hc K] at h

/-- Naturality on the actual compact-support colimit.  The left homology
arrow is induced by the literal open inclusion; the right cohomology arrow
is the already constructed extension by zero. -/
theorem compactSupportCap_extensionByZero (U : Set X) (hU : IsOpen U) (k m : ℕ)
    (cU : CompatibleIntegerFamily (TopCat.of U) (k + m))
    (cX : CompatibleIntegerFamily X (k + m))
    (hc : ∀ K : Compacts U,
      IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion X U)
          (supportInclusion_mapsTo X U K) (k + m) (cU.classAt K) =
        cX.classAt (supportInAmbient X U K)) :
    (R148QZReducedH0.homologyMap (IntegerHomology.inclusion X U) m).hom.comp
        (compactSupportCap (TopCat.of U) k m cU) =
      (compactSupportCap X k m cX).comp (extensionByZeroInt X U hU k) := by
  apply liftInt_unique (TopCat.of U) k
  intro K a
  simp only [LinearMap.comp_apply, compactSupportCap_ofSupport,
    extensionByZeroInt_apply, extensionByZero_ofSupport]
  exact compactSupportCap_extensionAtSupport X U hU k m cU cX hc K a

end OpenNaturality

/-! The fixed vendor's integral compact orientations produce the actual
integer family by the already proved natural chain-model isomorphism. -/

def integerFamilyOfVendor (n : ℕ) (o : R148AmbientOrientation.CompactOrientation n X) :
    CompatibleIntegerFamily X n where
  classAt K := (vendorIntegerRelativeHomologyIso (K : Set X)ᶜ n).hom (o.classAt K)
  restriction K L hKL := by
    have h := congrArg
      (fun f : integralRelativeHomology n (L : Set X)ᶜ ⟶
        IntegerHomology.relativeHomology X (K : Set X)ᶜ n => f (o.classAt L))
      (vendorIntegerRelativeHomologyIso_natural n (ContinuousMap.id X)
        (complement_mapsTo X K L hKL))
    change (vendorIntegerRelativeHomologyIso (K : Set X)ᶜ n).hom
      (integralRelativeHomologyMap n (ContinuousMap.id X)
        (complement_mapsTo X K L hKL) (o.classAt L)) = _ at h
    rw [o.restriction K L hKL] at h
    exact h.symm

theorem integerFamilyOfVendor_localGenerator (n : ℕ)
    (o : R148AmbientOrientation.CompactOrientation n X) (p : X) :
    Function.Bijective (fun z : ℤ => z • (integerFamilyOfVendor X n o).classAt {p}) := by
  let e := (vendorIntegerRelativeHomologyIso ({p}ᶜ : Set X) n).toLinearEquiv
  change Function.Bijective (fun z : ℤ => z • e (o.classAt {p}))
  simpa only [Function.comp_def, map_zsmul] using e.bijective.comp (o.localGenerator p)

/-- The naturality square transports compact orientation compatibility;
it does not select an unrelated isomorphism of homology groups. -/
theorem integerFamilyOfVendor_map {Y : TopCat.{0}} (n : ℕ) (f : X ⟶ Y)
    (hf : Function.Injective f)
    (oX : R148AmbientOrientation.CompactOrientation n X)
    (oY : R148AmbientOrientation.CompactOrientation n Y)
    (hc : ∀ K : Compacts X,
      integralRelativeHomologyMap n f.hom
          (mapsTo_iff_image_subset.mpr (image_compl_subset hf)) (oX.classAt K) =
        oY.classAt (K.map f f.hom.continuous))
    (K : Compacts X) :
    IntegerHomology.relativeHomologyMap f
        (mapsTo_iff_image_subset.mpr (image_compl_subset hf)) n
        ((integerFamilyOfVendor X n oX).classAt K) =
      (integerFamilyOfVendor Y n oY).classAt (K.map f f.hom.continuous) := by
  have h := congrArg
    (fun g : integralRelativeHomology n (K : Set X)ᶜ ⟶
      IntegerHomology.relativeHomology Y (K.map f f.hom.continuous : Set Y)ᶜ n =>
        g (oX.classAt K))
    (vendorIntegerRelativeHomologyIso_natural n f.hom
      (mapsTo_iff_image_subset.mpr (image_compl_subset hf)))
  change (vendorIntegerRelativeHomologyIso (K.map f f.hom.continuous : Set Y)ᶜ n).hom
    (integralRelativeHomologyMap n f.hom
      (mapsTo_iff_image_subset.mpr (image_compl_subset hf)) (oX.classAt K)) = _ at h
  erw [hc K] at h
  exact h.symm

/-- The fixed ambient orientation supplies actual integral families for
every open subset of the actual three-sphere. -/
def sphereOpenIntegerFamily (U : Set SphereThree) (hU : IsOpen U) :
    CompatibleIntegerFamily (TopCat.of U) 3 :=
  integerFamilyOfVendor (TopCat.of U) 3
    (Classical.choose (R148AmbientOrientation.sphereThree_open_compactOrientation U hU))

/-- The degree (2,1) map needed by the original route, without asserting
the global compact-support duality that remains to be proved. -/
def sphereOpenCap (U : Set SphereThree) (hU : IsOpen U) :
    CompactCohomology (TopCat.of U) 2 →ₗ[ℤ] R148QZReducedH0.homology (TopCat.of U) 1 :=
  compactSupportCap (TopCat.of U) 2 1 (sphereOpenIntegerFamily U hU)

end RauzyN4.R148QZCompactSupportCap
