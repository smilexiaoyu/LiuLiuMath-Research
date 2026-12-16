import RauzyN4.R148QZCompactSupport
import RauzyN4.R148QZExcision

/-! Actual extension by zero for QZ compactly supported cohomology.

For a literal open subspace U of a Hausdorff space X, every compact
K in U has a compact image in X.  The actual relative restriction
H*(X,X\K;QZ) → H*(U,U\K;QZ) is an excision isomorphism.  Its inverse
commutes with support enlargement and therefore induces a map on the
actual compact-support colimits.  No Poincare-duality hypothesis is used.
-/

noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits

namespace RauzyN4.R148QZCompactSupportOpen

open R148QZRelativeCohomology R148QZCompactSupport R148QZExcision

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable (X : TopCat.{0})

/-- The actual image of the compact support under the subspace inclusion. -/
def supportInAmbient (U : Set X) (K : Compacts U) : Compacts X :=
  K.map Subtype.val continuous_subtype_val

@[simp] theorem supportInAmbient_carrier (U : Set X) (K : Compacts U) :
    (supportInAmbient X U K : Set X) = Subtype.val '' (K : Set U) := rfl

@[simp] theorem mem_supportInAmbient (U : Set X) (K : Compacts U) (x : U) :
    x.val ∈ (supportInAmbient X U K : Set X) ↔ x ∈ K := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h : y = x := Subtype.ext hyx
    exact h ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem supportInAmbient_subset (U : Set X) (K : Compacts U) :
    (supportInAmbient X U K : Set X) ⊆ U := by
  rintro x ⟨y, _, rfl⟩
  exact y.property

theorem supportInAmbient_mono (U : Set X) {K L : Compacts U} (hKL : K ≤ L) :
    supportInAmbient X U K ≤ supportInAmbient X U L :=
  image_mono hKL

/-- The relative subspace after restriction is exactly the complement of K in U. -/
theorem restrictedSupport_complement (U : Set X) (K : Compacts U) :
    restrictedSet X (supportInAmbient X U K : Set X)ᶜ U = (K : Set U)ᶜ := by
  change Subtype.val ⁻¹' (Subtype.val '' (K : Set U))ᶜ = (K : Set U)ᶜ
  rw [preimage_compl, preimage_image_eq _ Subtype.val_injective]

theorem support_complement_cover (U : Set X) (K : Compacts U) :
    (supportInAmbient X U K : Set X)ᶜ ∪ U = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ (supportInAmbient X U K : Set X)
  · exact Or.inr (supportInAmbient_subset X U K hx)
  · exact Or.inl hx

/-- The actual inclusion is a map of the two complementary pairs. -/
def supportInclusion_mapsTo (U : Set X) (K : Compacts U) :
    Set.MapsTo (IntegerHomology.inclusion X U) (K : Set U)ᶜ
      (supportInAmbient X U K : Set X)ᶜ :=
  fun x hx h => hx ((mem_supportInAmbient X U K x).mp h)

/-- Literal relative restriction along the original subspace inclusion. -/
def supportRestriction (U : Set X) (n : ℕ) (K : Compacts U) :
    supportModule X n (supportInAmbient X U K) ⟶ supportModule (TopCat.of U) n K :=
  qzRelativeCohomologyMap (IntegerHomology.inclusion X U)
    (supportInclusion_mapsTo X U K) n

section Excision

variable [T2Space X]

theorem supportRestriction_isIso (U : Set X) (hU : IsOpen U) (n : ℕ) (K : Compacts U) :
    IsIso (supportRestriction X U n K) := by
  have h := qzOpenExcisionMap_isIso X (supportInAmbient X U K : Set X)ᶜ U
    (supportInAmbient X U K).isCompact.isClosed.isOpen_compl hU
    (support_complement_cover X U K) n
  unfold qzOpenExcisionMap at h
  have hAll : ∀ hf : Set.MapsTo (IntegerHomology.inclusion X U)
      (restrictedSet X (supportInAmbient X U K : Set X)ᶜ U)
      (supportInAmbient X U K : Set X)ᶜ,
      IsIso (qzRelativeCohomologyMap (IntegerHomology.inclusion X U) hf n) := fun _ => h
  rw [restrictedSupport_complement X U K] at hAll
  exact hAll (supportInclusion_mapsTo X U K)

/-- Excision with forward arrow exactly the actual relative restriction. -/
def supportRestrictionIso (U : Set X) (hU : IsOpen U) (n : ℕ) (K : Compacts U) :
    supportModule X n (supportInAmbient X U K) ≅ supportModule (TopCat.of U) n K := by
  letI := supportRestriction_isIso X U hU n K
  exact asIso (supportRestriction X U n K)

@[simp] theorem supportRestrictionIso_hom
    (U : Set X) (hU : IsOpen U) (n : ℕ) (K : Compacts U) :
    (supportRestrictionIso X U hU n K).hom = supportRestriction X U n K := rfl

/-- Extension at one genuine compact support is the inverse excision map. -/
def extensionAtSupport (U : Set X) (hU : IsOpen U) (n : ℕ) (K : Compacts U) :
    supportFamily (TopCat.of U) n K →ₗ[Scalars]
      supportFamily X n (supportInAmbient X U K) :=
  (supportRestrictionIso X U hU n K).inv.hom

@[simp] theorem supportRestriction_extensionAtSupport
    (U : Set X) (hU : IsOpen U) (n : ℕ) (K : Compacts U)
    (a : supportFamily (TopCat.of U) n K) :
    supportRestriction X U n K (extensionAtSupport X U hU n K a) = a :=
  congrArg (fun f : supportModule (TopCat.of U) n K ⟶ supportModule (TopCat.of U) n K => f a)
    (supportRestrictionIso X U hU n K).inv_hom_id

@[simp] theorem extensionAtSupport_supportRestriction
    (U : Set X) (hU : IsOpen U) (n : ℕ) (K : Compacts U)
    (a : supportFamily X n (supportInAmbient X U K)) :
    extensionAtSupport X U hU n K (supportRestriction X U n K a) = a :=
  congrArg
    (fun f : supportModule X n (supportInAmbient X U K) ⟶
      supportModule X n (supportInAmbient X U K) => f a)
    (supportRestrictionIso X U hU n K).hom_inv_id

end Excision

/-- The identity map of pairs for increasing compact supports. -/
def complement_mapsTo (K L : Compacts X) (hKL : K ≤ L) :
    Set.MapsTo (𝟙 X) (L : Set X)ᶜ (K : Set X)ᶜ :=
  fun _ hx hK => hx (hKL hK)

/-- Actual pair functoriality gives the restriction/support-enlargement square. -/
theorem supportRestriction_naturality (U : Set X) (n : ℕ)
    (K L : Compacts U) (hKL : K ≤ L) :
    supportRestriction X U n K ≫ ModuleCat.ofHom (supportMap (TopCat.of U) n K L hKL) =
      ModuleCat.ofHom (supportMap X n (supportInAmbient X U K) (supportInAmbient X U L)
        (supportInAmbient_mono X U hKL)) ≫ supportRestriction X U n L := by
  change qzRelativeCohomologyMap (IntegerHomology.inclusion X U)
      (supportInclusion_mapsTo X U K) n ≫
    qzRelativeCohomologyMap (𝟙 (TopCat.of U)) (complement_mapsTo (TopCat.of U) K L hKL) n =
      qzRelativeCohomologyMap (𝟙 X)
        (complement_mapsTo X (supportInAmbient X U K) (supportInAmbient X U L)
          (supportInAmbient_mono X U hKL)) n ≫
        qzRelativeCohomologyMap (IntegerHomology.inclusion X U)
          (supportInclusion_mapsTo X U L) n
  rw [← qzRelativeCohomologyMap_comp
    (𝟙 (TopCat.of U)) (complement_mapsTo (TopCat.of U) K L hKL)
    (IntegerHomology.inclusion X U) (supportInclusion_mapsTo X U K) n,
    ← qzRelativeCohomologyMap_comp
      (IntegerHomology.inclusion X U) (supportInclusion_mapsTo X U L)
      (𝟙 X) (complement_mapsTo X (supportInAmbient X U K) (supportInAmbient X U L)
        (supportInAmbient_mono X U hKL)) n]
  exact qzRelativePullback_congr _ _ (by simp only [Category.id_comp, Category.comp_id]) n

section Extension

variable [T2Space X]

/-- Inverting the actual excision square preserves support naturality. -/
theorem extensionAtSupport_naturality (U : Set X) (hU : IsOpen U) (n : ℕ)
    (K L : Compacts U) (hKL : K ≤ L) :
    ModuleCat.ofHom (extensionAtSupport X U hU n K) ≫
        ModuleCat.ofHom (supportMap X n (supportInAmbient X U K) (supportInAmbient X U L)
          (supportInAmbient_mono X U hKL)) =
      ModuleCat.ofHom (supportMap (TopCat.of U) n K L hKL) ≫
        ModuleCat.ofHom (extensionAtSupport X U hU n L) := by
  change (supportRestrictionIso X U hU n K).inv ≫ _ =
    _ ≫ (supportRestrictionIso X U hU n L).inv
  apply (Iso.inv_comp_eq (supportRestrictionIso X U hU n K)).mpr
  symm
  rw [← Category.assoc]
  apply (Iso.comp_inv_eq (supportRestrictionIso X U hU n L)).mpr
  exact supportRestriction_naturality X U n K L hKL

theorem extensionAtSupport_compatible (U : Set X) (hU : IsOpen U) (n : ℕ)
    (K L : Compacts U) (hKL : K ≤ L) (a : supportFamily (TopCat.of U) n K) :
    extensionAtSupport X U hU n L (supportMap (TopCat.of U) n K L hKL a) =
      supportMap X n (supportInAmbient X U K) (supportInAmbient X U L)
        (supportInAmbient_mono X U hKL) (extensionAtSupport X U hU n K a) := by
  exact (congrArg
    (fun f : supportModule (TopCat.of U) n K ⟶ supportModule X n (supportInAmbient X U L) => f a)
    (extensionAtSupport_naturality X U hU n K L hKL)).symm

/-- Extension by zero on the actual compact-support colimits. -/
def extensionByZero (U : Set X) (hU : IsOpen U) (n : ℕ) :
    CompactCohomology (TopCat.of U) n →ₗ[Scalars] CompactCohomology X n :=
  R148QZCompactSupport.lift (TopCat.of U) n (ModuleCat.of Scalars (CompactCohomology X n))
    (fun K => (ofSupport X n (supportInAmbient X U K)).comp (extensionAtSupport X U hU n K))
    (by
      intro K L hKL a
      change ofSupport X n (supportInAmbient X U L)
          (extensionAtSupport X U hU n L (supportMap (TopCat.of U) n K L hKL a)) =
        ofSupport X n (supportInAmbient X U K) (extensionAtSupport X U hU n K a)
      rw [extensionAtSupport_compatible X U hU n K L hKL a]
      exact ofSupport_map X n (supportInAmbient X U K) (supportInAmbient X U L)
        (supportInAmbient_mono X U hKL) (extensionAtSupport X U hU n K a))

/-- A representative is extended at its actual image support by inverse excision. -/
@[simp] theorem extensionByZero_ofSupport (U : Set X) (hU : IsOpen U) (n : ℕ)
    (K : Compacts U) (a : supportFamily (TopCat.of U) n K) :
    extensionByZero X U hU n (ofSupport (TopCat.of U) n K a) =
      ofSupport X n (supportInAmbient X U K) (extensionAtSupport X U hU n K a) :=
  R148QZCompactSupport.lift_ofSupport _ _ _ _ _ _ _

/-- A representative obtained by actual restriction extends back to its ambient class. -/
theorem extensionByZero_of_restriction (U : Set X) (hU : IsOpen U) (n : ℕ)
    (K : Compacts U) (a : supportFamily X n (supportInAmbient X U K)) :
    extensionByZero X U hU n
        (ofSupport (TopCat.of U) n K (supportRestriction X U n K a)) =
      ofSupport X n (supportInAmbient X U K) a := by
  rw [extensionByZero_ofSupport, extensionAtSupport_supportRestriction]

/-- Support enlargement before extension represents the same ambient class. -/
theorem extensionByZero_support_naturality (U : Set X) (hU : IsOpen U) (n : ℕ)
    (K L : Compacts U) (hKL : K ≤ L) (a : supportFamily (TopCat.of U) n K) :
    extensionByZero X U hU n
        (ofSupport (TopCat.of U) n L (supportMap (TopCat.of U) n K L hKL a)) =
      ofSupport X n (supportInAmbient X U K) (extensionAtSupport X U hU n K a) := by
  rw [ofSupport_map, extensionByZero_ofSupport]

/-- The actual support formula uniquely determines extension by zero. -/
theorem extensionByZero_unique (U : Set X) (hU : IsOpen U) (n : ℕ)
    (F : CompactCohomology (TopCat.of U) n →ₗ[Scalars] CompactCohomology X n)
    (hF : ∀ (K : Compacts U) (a : supportFamily (TopCat.of U) n K),
      F (ofSupport (TopCat.of U) n K a) =
        ofSupport X n (supportInAmbient X U K) (extensionAtSupport X U hU n K a)) :
    F = extensionByZero X U hU n := by
  apply R148QZCompactSupport.lift_unique (TopCat.of U) n
    (ModuleCat.of Scalars (CompactCohomology X n)) F (extensionByZero X U hU n)
  intro K a
  rw [hF K a, extensionByZero_ofSupport X U hU n K a]

end Extension

end RauzyN4.R148QZCompactSupportOpen
