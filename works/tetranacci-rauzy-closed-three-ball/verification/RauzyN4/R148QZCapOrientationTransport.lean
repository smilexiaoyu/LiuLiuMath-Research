import RauzyN4.R148QZCompactSupportHomeomorph
import DifferentialGeometry.Topology.Homology.CompactHomologyLocalGenerators
import DifferentialGeometry.Topology.Homology.CompactHomologyFamilyNaturality

/-! Actual compact integer families under open embeddings.  Restriction is
constructed from the fixed vendor's proved open excision and transported
through the natural chain-model isomorphism.  No cap duality is assumed. -/
noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148QZCapOrientationTransport
open R148QZRelativeCapHomology R148QZCompactSupportCap R148QZCompactSupport
open R148QZCompactSupportOpen R148QZCompactSupportHomeomorph
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def vendorFamily (n : ℕ) (c : CompatibleIntegerFamily (TopCat.of X) n)
    (K : Compacts X) : integralRelativeHomology n (K : Set X)ᶜ :=
  (vendorIntegerRelativeHomologyIso (K : Set X)ᶜ n).inv (c.classAt K)

theorem vendorFamily_restriction (n : ℕ) (c : CompatibleIntegerFamily (TopCat.of X) n)
    (K L : Compacts X) (hKL : K ≤ L) :
    integralRelativeHomologyMap n (ContinuousMap.id X) (compl_subset_compl.mpr hKL)
      (vendorFamily n c L) = vendorFamily n c K := by
  have h := congrArg (fun f : IntegerHomology.relativeHomology (TopCat.of X)
      (L : Set X)ᶜ n ⟶ integralRelativeHomology n (K : Set X)ᶜ => f (c.classAt L))
    (vendorIntegerRelativeHomologyIso_inv_natural n (ContinuousMap.id X)
      (complement_mapsTo (TopCat.of X) K L hKL))
  change integralRelativeHomologyMap n (ContinuousMap.id X) _ (vendorFamily n c L) =
    (vendorIntegerRelativeHomologyIso (K : Set X)ᶜ n).inv
      (IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of X))
        (complement_mapsTo (TopCat.of X) K L hKL) n (c.classAt L)) at h
  rw [c.restriction K L hKL] at h
  exact h

def actualFamily (n : ℕ) (c : ∀ K : Compacts X, integralRelativeHomology n (K : Set X)ᶜ)
    (hc : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap n (ContinuousMap.id X) (compl_subset_compl.mpr h)
        (c L) = c K) : CompatibleIntegerFamily (TopCat.of X) n where
  classAt K := (vendorIntegerRelativeHomologyIso (K : Set X)ᶜ n).hom (c K)
  restriction K L hKL := by
    have h := congrArg (fun f : integralRelativeHomology n (L : Set X)ᶜ ⟶
        IntegerHomology.relativeHomology (TopCat.of X) (K : Set X)ᶜ n => f (c L))
      (vendorIntegerRelativeHomologyIso_natural n (ContinuousMap.id X)
        (complement_mapsTo (TopCat.of X) K L hKL))
    change (vendorIntegerRelativeHomologyIso (K : Set X)ᶜ n).hom
      (integralRelativeHomologyMap n (ContinuousMap.id X) _ (c L)) = _ at h
    rw [hc K L hKL] at h
    exact h.symm

theorem vendorFamily_localGenerator (n : ℕ) (c : CompatibleIntegerFamily (TopCat.of X) n)
    (p : X) (hp : Function.Bijective (fun z : ℤ => z • c.classAt {p})) :
    Function.Bijective (fun z : ℤ => z • vendorFamily n c {p}) := by
  let e := (vendorIntegerRelativeHomologyIso ({p}ᶜ : Set X) n).symm.toLinearEquiv
  change Function.Bijective (fun z : ℤ => z • e (c.classAt {p}))
  simpa only [Function.comp_def, map_zsmul] using e.bijective.comp hp

theorem vendorFamily_map_iff (n : ℕ) (f : C(X, Y)) (hf : Function.Injective f)
    (cX : CompatibleIntegerFamily (TopCat.of X) n)
    (cY : CompatibleIntegerFamily (TopCat.of Y) n) (K : Compacts X) :
    IntegerHomology.relativeHomologyMap (TopCat.ofHom f)
        (mapsTo_iff_image_subset.mpr (image_compl_subset hf)) n (cX.classAt K) =
      cY.classAt (K.map f f.continuous) ↔
    integralRelativeHomologyMap n f
        (mapsTo_iff_image_subset.mpr (image_compl_subset hf)) (vendorFamily n cX K) =
      vendorFamily n cY (K.map f f.continuous) := by
  let e := vendorIntegerRelativeHomologyIso (K.map f f.continuous : Set Y)ᶜ n
  have h := congrArg (fun g : IntegerHomology.relativeHomology (TopCat.of X)
      (K : Set X)ᶜ n ⟶ integralRelativeHomology n (K.map f f.continuous : Set Y)ᶜ =>
        g (cX.classAt K))
    (vendorIntegerRelativeHomologyIso_inv_natural n f
      (mapsTo_iff_image_subset.mpr (image_compl_subset hf)))
  change integralRelativeHomologyMap n f _ (vendorFamily n cX K) =
    e.inv (IntegerHomology.relativeHomologyMap (TopCat.ofHom f) _ n (cX.classAt K)) at h
  constructor
  · intro hm
    exact h.trans (congrArg (fun a => e.inv a) hm)
  · intro hm
    apply e.symm.toLinearEquiv.injective
    change e.inv _ = e.inv _
    exact h.symm.trans hm

/-- Coherence between two restrictions of one ambient family follows from
actual open excision.  It is not a separately assumed compatibility. -/
theorem familyMap_of_comp [T2Space Z] (n : ℕ) (f : C(X, Y)) (g : C(Y, Z))
    (hf : Function.Injective f) (hg : _root_.Topology.IsOpenEmbedding g)
    (cX : CompatibleIntegerFamily (TopCat.of X) n)
    (cY : CompatibleIntegerFamily (TopCat.of Y) n)
    (cZ : CompatibleIntegerFamily (TopCat.of Z) n)
    (hX : ∀ K : Compacts X,
      IntegerHomology.relativeHomologyMap (TopCat.ofHom (g.comp f))
        (mapsTo_iff_image_subset.mpr (image_compl_subset (hg.injective.comp hf))) n
          (cX.classAt K) = cZ.classAt (K.map (g.comp f) (g.comp f).continuous))
    (hY : ∀ L : Compacts Y,
      IntegerHomology.relativeHomologyMap (TopCat.ofHom g)
        (mapsTo_iff_image_subset.mpr (image_compl_subset hg.injective)) n
          (cY.classAt L) = cZ.classAt (L.map g g.continuous)) (K : Compacts X) :
    IntegerHomology.relativeHomologyMap (TopCat.ofHom f)
      (mapsTo_iff_image_subset.mpr (image_compl_subset hf)) n (cX.classAt K) =
        cY.classAt (K.map f f.continuous) := by
  apply (vendorFamily_map_iff n f hf cX cY K).mpr
  exact integralRelativeHomology_family_map_of_comp n f g hf hg
    (vendorFamily n cX) (vendorFamily n cY) (vendorFamily n cZ)
    (fun L => (vendorFamily_map_iff n (g.comp f) (hg.injective.comp hf) cX cZ L).mp (hX L))
    (fun L => (vendorFamily_map_iff n g hg.injective cY cZ L).mp (hY L)) K

variable [T2Space Y]

def restrictedVendorFamily (n : ℕ) (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (c : CompatibleIntegerFamily (TopCat.of Y) n) :
    ∀ K : Compacts X, integralRelativeHomology n (K : Set X)ᶜ :=
  Classical.choose (exists_unique_compact_homology_family_of_isOpenEmbedding n f hf
    (vendorFamily n c) (vendorFamily_restriction n c))

theorem restrictedVendorFamily_spec (n : ℕ) (f : C(X, Y))
    (hf : _root_.Topology.IsOpenEmbedding f) (c : CompatibleIntegerFamily (TopCat.of Y) n) :
    (∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap n (ContinuousMap.id X) (compl_subset_compl.mpr h)
        (restrictedVendorFamily n f hf c L) = restrictedVendorFamily n f hf c K) ∧
    ∀ K : Compacts X, integralRelativeHomologyMap n f
      (mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective))
        (restrictedVendorFamily n f hf c K) = vendorFamily n c (K.map f f.continuous) :=
  (Classical.choose_spec (exists_unique_compact_homology_family_of_isOpenEmbedding n f hf
    (vendorFamily n c) (vendorFamily_restriction n c))).1

def restrictFamily (n : ℕ) (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (c : CompatibleIntegerFamily (TopCat.of Y) n) : CompatibleIntegerFamily (TopCat.of X) n :=
  actualFamily n (restrictedVendorFamily n f hf c) (restrictedVendorFamily_spec n f hf c).1

theorem restrictFamily_map (n : ℕ) (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (c : CompatibleIntegerFamily (TopCat.of Y) n) (K : Compacts X) :
    IntegerHomology.relativeHomologyMap (TopCat.ofHom f)
      (mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)) n
        ((restrictFamily n f hf c).classAt K) = c.classAt (K.map f f.continuous) := by
  have h := congrArg (fun g : integralRelativeHomology n (K : Set X)ᶜ ⟶
      IntegerHomology.relativeHomology (TopCat.of Y) (K.map f f.continuous : Set Y)ᶜ n =>
        g (restrictedVendorFamily n f hf c K))
    (vendorIntegerRelativeHomologyIso_natural n f
      (mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)))
  change (vendorIntegerRelativeHomologyIso (K.map f f.continuous : Set Y)ᶜ n).hom
    (integralRelativeHomologyMap n f _ (restrictedVendorFamily n f hf c K)) = _ at h
  erw [(restrictedVendorFamily_spec n f hf c).2 K] at h
  have hi := (vendorIntegerRelativeHomologyIso (K.map f f.continuous : Set Y)ᶜ n).inv_hom_id_apply
    (c.classAt (K.map f f.continuous))
  exact h.symm.trans hi

theorem restrictFamily_localGenerator (n : ℕ) (f : C(X, Y))
    (hf : _root_.Topology.IsOpenEmbedding f) (c : CompatibleIntegerFamily (TopCat.of Y) n)
    (p : X) (hp : Function.Bijective (fun z : ℤ => z • c.classAt {f p})) :
    Function.Bijective (fun z : ℤ => z • (restrictFamily n f hf c).classAt {p}) := by
  have hv := (compact_homology_family_local_generator_iff_of_isOpenEmbedding
    n f hf p (restrictedVendorFamily n f hf c) (vendorFamily n c)
    ((restrictedVendorFamily_spec n f hf c).2 {p})).mpr
      (vendorFamily_localGenerator n c (f p) hp)
  let e := (vendorIntegerRelativeHomologyIso ({p}ᶜ : Set X) n).toLinearEquiv
  change Function.Bijective (fun z : ℤ => z • e (restrictedVendorFamily n f hf c {p}))
  simpa only [Function.comp_def, map_zsmul] using e.bijective.comp hv

def degreeCast {n m : ℕ} (h : n = m) (c : CompatibleIntegerFamily (TopCat.of X) n) :
    CompatibleIntegerFamily (TopCat.of X) m := h ▸ c

@[simp] theorem degreeCast_rfl (n : ℕ) (c : CompatibleIntegerFamily (TopCat.of X) n) :
    degreeCast rfl c = c := rfl

theorem degreeCast_classAt {n m : ℕ} (h : n = m)
    (c : CompatibleIntegerFamily (TopCat.of X) n) (K : Compacts X) :
    (degreeCast h c).classAt K =
      (eqToHom (congrArg (IntegerHomology.relativeHomology (TopCat.of X) (K : Set X)ᶜ) h))
        (c.classAt K) := by subst m; rfl

theorem degreeCast_localGenerator {n m : ℕ} (h : n = m)
    (c : CompatibleIntegerFamily (TopCat.of X) n) (p : X)
    (hp : Function.Bijective (fun z : ℤ => z • c.classAt {p})) :
    Function.Bijective (fun z : ℤ => z • (degreeCast h c).classAt {p}) := by
  subst m
  exact hp

end RauzyN4.R148QZCapOrientationTransport
