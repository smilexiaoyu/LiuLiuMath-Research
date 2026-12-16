import RauzyN4.R148QZCompactSupportOpen

/-! Functoriality of actual QZ extension by zero for nested open subsets.

All spaces are literal subspaces of one Hausdorff ambient space. At the
support level two compact sets are compared when their actual ambient
images are equal. This keeps the relative restriction maps attached to
the original inclusions and avoids replacing supports by abstract copies.
Excision proves the inverse maps; it is not supplied as a hypothesis.
-/

noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits

namespace RauzyN4.R148QZCompactSupportOpenNaturality

open R148QZRelativeCohomology R148QZCompactSupport R148QZCompactSupportOpen
open R148QZExcision

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable (X : TopCat.{0}) [T2Space X]

/-- A compact support transported by the literal inclusion of open subsets. -/
def targetSupport {U V : Set X} (hUV : U ⊆ V) (K : Compacts U) : Compacts V :=
  K.map (Set.inclusion hUV) (continuous_inclusion hUV)

theorem targetSupport_same {U V : Set X} (hUV : U ⊆ V) (K : Compacts U) :
    supportInAmbient X U K = supportInAmbient X V (targetSupport X hUV K) := by
  apply Compacts.ext
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Set.inclusion hUV u, ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩

theorem targetSupport_mono {U V : Set X} (hUV : U ⊆ V)
    {K L : Compacts U} (hKL : K ≤ L) :
    targetSupport X hUV K ≤ targetSupport X hUV L := image_mono hKL

/-- Equality of actual ambient images identifies the target support uniquely. -/
theorem targetSupport_eq_of_same {U V : Set X} (hUV : U ⊆ V)
    (K : Compacts U) (L : Compacts V)
    (hKL : supportInAmbient X U K = supportInAmbient X V L) :
    targetSupport X hUV K = L := by
  apply Compacts.map_injective (f := fun v : V => (v : X))
    continuous_subtype_val Subtype.val_injective
  exact (targetSupport_same X hUV K).symm.trans hKL

/-- The actual ambient inclusion with a separately named equal support. -/
theorem ambient_mapsTo (U : Set X) (K : Compacts U) (M : Compacts X)
    (hKM : supportInAmbient X U K = M) :
    Set.MapsTo (IntegerHomology.inclusion X U) (K : Set U)ᶜ (M : Set X)ᶜ := by
  subst M
  exact supportInclusion_mapsTo X U K

def ambientRestriction (U : Set X) (K : Compacts U) (M : Compacts X)
    (hKM : supportInAmbient X U K = M) (n : ℕ) :
    supportModule X n M ⟶ supportModule (TopCat.of U) n K :=
  qzRelativeCohomologyMap (IntegerHomology.inclusion X U) (ambient_mapsTo X U K M hKM) n

theorem ambientRestriction_isIso (U : Set X) (hU : IsOpen U)
    (K : Compacts U) (M : Compacts X) (hKM : supportInAmbient X U K = M) (n : ℕ) :
    IsIso (ambientRestriction X U K M hKM n) := by
  subst M
  exact supportRestriction_isIso X U hU n K

def ambientRestrictionIso (U : Set X) (hU : IsOpen U)
    (K : Compacts U) (M : Compacts X) (hKM : supportInAmbient X U K = M) (n : ℕ) :
    supportModule X n M ≅ supportModule (TopCat.of U) n K := by
  letI := ambientRestriction_isIso X U hU K M hKM n
  exact asIso (ambientRestriction X U K M hKM n)

@[simp] theorem ambientRestrictionIso_hom (U : Set X) (hU : IsOpen U)
    (K : Compacts U) (M : Compacts X) (hKM : supportInAmbient X U K = M) (n : ℕ) :
    (ambientRestrictionIso X U hU K M hKM n).hom = ambientRestriction X U K M hKM n := rfl

/-- The complementary pairs for two equal actual ambient supports. -/
theorem nested_mapsTo {U V : Set X} (hUV : U ⊆ V)
    (K : Compacts U) (L : Compacts V)
    (hKL : supportInAmbient X U K = supportInAmbient X V L) :
    Set.MapsTo (IntegerHomology.setInclusion hUV) (K : Set U)ᶜ (L : Set V)ᶜ := by
  intro x hx hxL
  have hmem : x.val ∈ (supportInAmbient X V L : Set X) :=
    ⟨Set.inclusion hUV x, hxL, rfl⟩
  rw [← hKL] at hmem
  exact hx ((mem_supportInAmbient X U K x).mp hmem)

def nestedRestriction {U V : Set X} (hUV : U ⊆ V)
    (K : Compacts U) (L : Compacts V)
    (hKL : supportInAmbient X U K = supportInAmbient X V L) (n : ℕ) :
    supportModule (TopCat.of V) n L ⟶ supportModule (TopCat.of U) n K :=
  qzRelativeCohomologyMap (IntegerHomology.setInclusion hUV) (nested_mapsTo X hUV K L hKL) n

theorem ambientRestriction_square {U V : Set X} (hUV : U ⊆ V)
    (K : Compacts U) (L : Compacts V)
    (hKL : supportInAmbient X U K = supportInAmbient X V L) (n : ℕ) :
    ambientRestriction X V L (supportInAmbient X U K) hKL.symm n ≫
        nestedRestriction X hUV K L hKL n =
      ambientRestriction X U K (supportInAmbient X U K) rfl n := by
  unfold ambientRestriction nestedRestriction
  rw [← qzRelativeCohomologyMap_comp
    (IntegerHomology.setInclusion hUV) (nested_mapsTo X hUV K L hKL)
    (IntegerHomology.inclusion X V)
      (ambient_mapsTo X V L (supportInAmbient X U K) hKL.symm) n]
  apply qzRelativePullback_congr
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

/-- The inverse-excision comparison for the actual nested relative restriction. -/
def nestedRestrictionIso {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (K : Compacts U) (L : Compacts V)
    (hKL : supportInAmbient X U K = supportInAmbient X V L) (n : ℕ) :
    supportModule (TopCat.of V) n L ≅ supportModule (TopCat.of U) n K :=
  (ambientRestrictionIso X V hV L (supportInAmbient X U K) hKL.symm n).symm ≪≫
    ambientRestrictionIso X U hU K (supportInAmbient X U K) rfl n

@[simp] theorem nestedRestrictionIso_hom {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (K : Compacts U) (L : Compacts V)
    (hKL : supportInAmbient X U K = supportInAmbient X V L) (n : ℕ) :
    (nestedRestrictionIso X hU hV hUV K L hKL n).hom =
      nestedRestriction X hUV K L hKL n := by
  apply (cancel_epi
    (ambientRestrictionIso X V hV L (supportInAmbient X U K) hKL.symm n).hom).1
  change (ambientRestrictionIso X V hV L (supportInAmbient X U K) hKL.symm n).hom ≫
      ((ambientRestrictionIso X V hV L (supportInAmbient X U K) hKL.symm n).inv ≫
        (ambientRestrictionIso X U hU K (supportInAmbient X U K) rfl n).hom) = _
  rw [Iso.hom_inv_id_assoc]
  exact (ambientRestriction_square X hUV K L hKL n).symm

/-- Extension between the two relative groups is inverse to that actual restriction. -/
def extendSupport {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (K : Compacts U) (L : Compacts V)
    (hKL : supportInAmbient X U K = supportInAmbient X V L) (n : ℕ) :
    supportModule (TopCat.of U) n K ⟶ supportModule (TopCat.of V) n L :=
  (nestedRestrictionIso X hU hV hUV K L hKL n).inv

theorem extendSupport_apply {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (K : Compacts U) (L : Compacts V)
    (hKL : supportInAmbient X U K = supportInAmbient X V L) (n : ℕ)
    (a : supportFamily (TopCat.of U) n K) :
    extendSupport X hU hV hUV K L hKL n a =
      ambientRestriction X V L (supportInAmbient X U K) hKL.symm n
        (extensionAtSupport X U hU n K a) := rfl

theorem nestedRestriction_id (U : Set X) (K : Compacts U) (n : ℕ) :
    nestedRestriction X (Subset.rfl : U ⊆ U) K K rfl n =
      𝟙 (supportModule (TopCat.of U) n K) := by
  have hf : IntegerHomology.setInclusion (Subset.rfl : U ⊆ U) = 𝟙 (TopCat.of U) := by
    ext x
    rfl
  unfold nestedRestriction
  exact (qzRelativePullback_congr _ (fun _ hx => hx) hf n).trans
    (qzRelativeCohomologyMap_id (TopCat.of U) (K : Set U)ᶜ n)

theorem extendSupport_id (U : Set X) (hU : IsOpen U) (K : Compacts U) (n : ℕ) :
    extendSupport X hU hU (Subset.rfl : U ⊆ U) K K rfl n =
      𝟙 (supportModule (TopCat.of U) n K) := by
  have h : nestedRestrictionIso X hU hU (Subset.rfl : U ⊆ U) K K rfl n = Iso.refl _ := by
    apply Iso.ext
    rw [nestedRestrictionIso_hom]
    exact nestedRestriction_id X U K n
  exact congrArg (fun e : supportModule (TopCat.of U) n K ≅ supportModule (TopCat.of U) n K =>
    e.inv) h

theorem nestedRestriction_comp {U V W : Set X} (hUV : U ⊆ V) (hVW : V ⊆ W)
    (K : Compacts U) (L : Compacts V) (M : Compacts W)
    (hKL : supportInAmbient X U K = supportInAmbient X V L)
    (hLM : supportInAmbient X V L = supportInAmbient X W M) (n : ℕ) :
    nestedRestriction X (hUV.trans hVW) K M (hKL.trans hLM) n =
      nestedRestriction X hVW L M hLM n ≫ nestedRestriction X hUV K L hKL n := by
  unfold nestedRestriction
  rw [← qzRelativeCohomologyMap_comp
    (IntegerHomology.setInclusion hUV) (nested_mapsTo X hUV K L hKL)
    (IntegerHomology.setInclusion hVW) (nested_mapsTo X hVW L M hLM) n]
  exact qzRelativePullback_congr _ _ (IntegerHomology.setInclusion_comp hUV hVW).symm n

theorem extendSupport_comp {U V W : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hUV : U ⊆ V) (hVW : V ⊆ W)
    (K : Compacts U) (L : Compacts V) (M : Compacts W)
    (hKL : supportInAmbient X U K = supportInAmbient X V L)
    (hLM : supportInAmbient X V L = supportInAmbient X W M) (n : ℕ) :
    extendSupport X hU hV hUV K L hKL n ≫ extendSupport X hV hW hVW L M hLM n =
      extendSupport X hU hW (hUV.trans hVW) K M (hKL.trans hLM) n := by
  have h : nestedRestrictionIso X hV hW hVW L M hLM n ≪≫
      nestedRestrictionIso X hU hV hUV K L hKL n =
        nestedRestrictionIso X hU hW (hUV.trans hVW) K M (hKL.trans hLM) n := by
    apply Iso.ext
    simp only [Iso.trans_hom, nestedRestrictionIso_hom]
    exact (nestedRestriction_comp X hUV hVW K L M hKL hLM n).symm
  exact congrArg
    (fun e : supportModule (TopCat.of W) n M ≅ supportModule (TopCat.of U) n K => e.inv) h

theorem nestedRestriction_support_naturality {U V : Set X} (hUV : U ⊆ V)
    (K K' : Compacts U) (L L' : Compacts V) (hKK : K ≤ K') (hLL : L ≤ L')
    (hKL : supportInAmbient X U K = supportInAmbient X V L)
    (hKL' : supportInAmbient X U K' = supportInAmbient X V L') (n : ℕ) :
    nestedRestriction X hUV K L hKL n ≫ ModuleCat.ofHom (supportMap (TopCat.of U) n K K' hKK) =
      ModuleCat.ofHom (supportMap (TopCat.of V) n L L' hLL) ≫
        nestedRestriction X hUV K' L' hKL' n := by
  change qzRelativeCohomologyMap (IntegerHomology.setInclusion hUV)
      (nested_mapsTo X hUV K L hKL) n ≫
    qzRelativeCohomologyMap (𝟙 (TopCat.of U)) (complement_mapsTo (TopCat.of U) K K' hKK) n =
      qzRelativeCohomologyMap (𝟙 (TopCat.of V)) (complement_mapsTo (TopCat.of V) L L' hLL) n ≫
        qzRelativeCohomologyMap (IntegerHomology.setInclusion hUV)
          (nested_mapsTo X hUV K' L' hKL') n
  rw [← qzRelativeCohomologyMap_comp
    (𝟙 (TopCat.of U)) (complement_mapsTo (TopCat.of U) K K' hKK)
    (IntegerHomology.setInclusion hUV) (nested_mapsTo X hUV K L hKL) n,
    ← qzRelativeCohomologyMap_comp
      (IntegerHomology.setInclusion hUV) (nested_mapsTo X hUV K' L' hKL')
      (𝟙 (TopCat.of V)) (complement_mapsTo (TopCat.of V) L L' hLL) n]
  exact qzRelativePullback_congr _ _ (by simp only [Category.id_comp, Category.comp_id]) n

theorem extendSupport_support_naturality {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (K K' : Compacts U) (L L' : Compacts V)
    (hKK : K ≤ K') (hLL : L ≤ L')
    (hKL : supportInAmbient X U K = supportInAmbient X V L)
    (hKL' : supportInAmbient X U K' = supportInAmbient X V L') (n : ℕ) :
    extendSupport X hU hV hUV K L hKL n ≫ ModuleCat.ofHom (supportMap (TopCat.of V) n L L' hLL) =
      ModuleCat.ofHom (supportMap (TopCat.of U) n K K' hKK) ≫
        extendSupport X hU hV hUV K' L' hKL' n := by
  apply (Iso.inv_comp_eq (nestedRestrictionIso X hU hV hUV K L hKL n)).mpr
  symm
  rw [← Category.assoc]
  apply (Iso.comp_inv_eq (nestedRestrictionIso X hU hV hUV K' L' hKL' n)).mpr
  simpa only [nestedRestrictionIso_hom] using
    nestedRestriction_support_naturality X hUV K K' L L' hKK hLL hKL hKL' n

/-- Extension by zero between the literal open subsets U and V. -/
def extensionBetween {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (n : ℕ) :
    CompactCohomology (TopCat.of U) n →ₗ[Scalars] CompactCohomology (TopCat.of V) n :=
  R148QZCompactSupport.lift (TopCat.of U) n
    (ModuleCat.of Scalars (CompactCohomology (TopCat.of V) n))
    (fun K => (ofSupport (TopCat.of V) n (targetSupport X hUV K)).comp
      (extendSupport X hU hV hUV K (targetSupport X hUV K) (targetSupport_same X hUV K) n).hom)
    (by
      intro K K' hKK a
      have h := congrArg
        (fun f : supportModule (TopCat.of U) n K ⟶
          supportModule (TopCat.of V) n (targetSupport X hUV K') => f a)
        (extendSupport_support_naturality X hU hV hUV K K'
          (targetSupport X hUV K) (targetSupport X hUV K') hKK
          (targetSupport_mono X hUV hKK) (targetSupport_same X hUV K)
          (targetSupport_same X hUV K') n)
      change supportMap (TopCat.of V) n (targetSupport X hUV K) (targetSupport X hUV K')
          (targetSupport_mono X hUV hKK)
          (extendSupport X hU hV hUV K (targetSupport X hUV K)
            (targetSupport_same X hUV K) n a) =
        extendSupport X hU hV hUV K' (targetSupport X hUV K')
          (targetSupport_same X hUV K') n (supportMap (TopCat.of U) n K K' hKK a) at h
      change ofSupport (TopCat.of V) n (targetSupport X hUV K')
          (extendSupport X hU hV hUV K' (targetSupport X hUV K')
            (targetSupport_same X hUV K') n (supportMap (TopCat.of U) n K K' hKK a)) = _
      rw [← h]
      exact ofSupport_map (TopCat.of V) n (targetSupport X hUV K) (targetSupport X hUV K')
        (targetSupport_mono X hUV hKK)
        (extendSupport X hU hV hUV K (targetSupport X hUV K) (targetSupport_same X hUV K) n a))

@[simp] theorem extensionBetween_ofSupport {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (n : ℕ)
    (K : Compacts U) (a : supportFamily (TopCat.of U) n K) :
    extensionBetween X hU hV hUV n (ofSupport (TopCat.of U) n K a) =
      ofSupport (TopCat.of V) n (targetSupport X hUV K)
        (extendSupport X hU hV hUV K (targetSupport X hUV K) (targetSupport_same X hUV K) n a) :=
  R148QZCompactSupport.lift_ofSupport _ _ _ _ _ _ _

/-- The representative formula for any target support with the same ambient image. -/
theorem extensionBetween_ofSupport_same {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (n : ℕ)
    (K : Compacts U) (L : Compacts V)
    (hKL : supportInAmbient X U K = supportInAmbient X V L)
    (a : supportFamily (TopCat.of U) n K) :
    extensionBetween X hU hV hUV n (ofSupport (TopCat.of U) n K a) =
      ofSupport (TopCat.of V) n L (extendSupport X hU hV hUV K L hKL n a) := by
  have hL := targetSupport_eq_of_same X hUV K L hKL
  subst L
  exact extensionBetween_ofSupport X hU hV hUV n K a

@[simp] theorem extensionBetween_id (U : Set X) (hU : IsOpen U) (n : ℕ) :
    extensionBetween X hU hU (Subset.rfl : U ⊆ U) n = LinearMap.id := by
  ext z
  obtain ⟨K, a, rfl⟩ := exists_support_representative (TopCat.of U) n z
  rw [extensionBetween_ofSupport_same X hU hU Subset.rfl n K K rfl a,
    extendSupport_id X U hU K n]
  rfl

theorem extensionBetween_comp {U V W : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hUV : U ⊆ V) (hVW : V ⊆ W) (n : ℕ) :
    (extensionBetween X hV hW hVW n).comp (extensionBetween X hU hV hUV n) =
      extensionBetween X hU hW (hUV.trans hVW) n := by
  ext z
  obtain ⟨K, a, rfl⟩ := exists_support_representative (TopCat.of U) n z
  let L := targetSupport X hUV K
  let M := targetSupport X hVW L
  have hKL : supportInAmbient X U K = supportInAmbient X V L := targetSupport_same X hUV K
  have hLM : supportInAmbient X V L = supportInAmbient X W M := targetSupport_same X hVW L
  change extensionBetween X hV hW hVW n
      (extensionBetween X hU hV hUV n (ofSupport (TopCat.of U) n K a)) = _
  rw [extensionBetween_ofSupport_same X hU hV hUV n K L hKL a,
    extensionBetween_ofSupport_same X hV hW hVW n L M hLM,
    extensionBetween_ofSupport_same X hU hW (hUV.trans hVW) n K M (hKL.trans hLM) a]
  exact congrArg (ofSupport (TopCat.of W) n M)
    (congrArg (fun f : supportModule (TopCat.of U) n K ⟶ supportModule (TopCat.of W) n M => f a)
      (extendSupport_comp X hU hV hW hUV hVW K L M hKL hLM n))

theorem extensionByZero_of_ambientRestriction (U : Set X) (hU : IsOpen U)
    (K : Compacts U) (M : Compacts X) (hKM : supportInAmbient X U K = M) (n : ℕ)
    (a : supportFamily X n M) :
    extensionByZero X U hU n
        (ofSupport (TopCat.of U) n K (ambientRestriction X U K M hKM n a)) =
      ofSupport X n M a := by
  subst M
  exact extensionByZero_of_restriction X U hU n K a

/-- Strict agreement with the previously accepted ambient extension-by-zero map. -/
theorem extensionByZero_nested {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (n : ℕ) :
    (extensionByZero X V hV n).comp (extensionBetween X hU hV hUV n) =
      extensionByZero X U hU n := by
  ext z
  obtain ⟨K, a, rfl⟩ := exists_support_representative (TopCat.of U) n z
  change extensionByZero X V hV n
      (extensionBetween X hU hV hUV n (ofSupport (TopCat.of U) n K a)) = _
  rw [extensionBetween_ofSupport X hU hV hUV n K a,
    extendSupport_apply X hU hV hUV K (targetSupport X hUV K) (targetSupport_same X hUV K) n a,
    extensionByZero_of_ambientRestriction X V hV (targetSupport X hUV K)
      (supportInAmbient X U K) (targetSupport_same X hUV K).symm n,
    extensionByZero_ofSupport X U hU n K a]

end RauzyN4.R148QZCompactSupportOpenNaturality
