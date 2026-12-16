import RauzyN4.R148QZCompactSupport
import RauzyN4.R148QZHomotopy
import RauzyN4.R148QZCompactSupportOpen

/-! Forgetting genuine Q/Z compact supports. On compact spaces the map is
bijective in degrees at least two, proved from the actual empty-pair LES.
This is the map required in the top-degree compactum comparison. -/
noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace RauzyN4.R148QZCompactSupportForget
open R148QZHomotopy R148InjectiveHomologyDual R148QZRelativeCohomology R148QZCompactSupport
open R148QZCompactSupportOpen
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

@[reassoc] theorem relativeToAbsolute_natural {X Y : TopCat.{0}}
    {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : MapsTo f A B) (n : ℕ) :
    qzRelativeCohomologyMap f hf n ≫ qzRelativeToAbsolute X A n =
      qzRelativeToAbsolute Y B n ≫ qzSingularCohomologyMap n f := by
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (qzPairSequenceMap f hf).comm₁₂
  simpa only [HomologicalComplex.homologyMap_comp, qzPairSequenceMap_τ₁,
    qzPairSequenceMap_τ₂, qzRelativeCohomologyMap, qzRelativeToAbsolute,
    qzSingularCohomologyMap] using h

theorem supportForget_compatible (X : TopCat.{0}) (n : ℕ)
    (K L : Compacts X) (hKL : K ≤ L) (x : supportFamily X n K) :
    qzRelativeToAbsolute X (L : Set X)ᶜ n (supportMap X n K L hKL x) =
      qzRelativeToAbsolute X (K : Set X)ᶜ n x := by
  have h := relativeToAbsolute_natural (𝟙 X)
    (show MapsTo (𝟙 X) (L : Set X)ᶜ (K : Set X)ᶜ from compl_subset_compl.mpr hKL) n
  rw [qzSingularCohomologyMap_id, Category.comp_id] at h
  exact ConcreteCategory.congr_hom h x

def forget (X : TopCat.{0}) (n : ℕ) :
    CompactCohomology X n →ₗ[Scalars] qzSingularCohomology X n :=
  lift X n (qzSingularCohomology X n)
    (fun K => (qzRelativeToAbsolute X (K : Set X)ᶜ n).hom)
    (supportForget_compatible X n)

@[simp] theorem forget_ofSupport (X : TopCat.{0}) (n : ℕ)
    (K : Compacts X) (x : supportFamily X n K) :
    forget X n (ofSupport X n K x) = qzRelativeToAbsolute X (K : Set X)ᶜ n x :=
  lift_ofSupport X n (qzSingularCohomology X n) _ _ K x

theorem empty_positive_cohomology_isZero (X : TopCat.{0}) [IsEmpty X]
    (n : ℕ) (hn : n ≠ 0) : IsZero (qzSingularCohomology X n) := by
  apply (qzSingularCohomology_isZero_iff X n).mpr
  exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) n IntegerHomology.coefficients X hn

theorem emptyPairToAbsolute_bijective (X : TopCat.{0}) (A : Set X) [IsEmpty A]
    (n : ℕ) (hn : n ≠ 0) : Function.Bijective (qzRelativeToAbsolute X A (n + 1)) := by
  letI : Subsingleton (qzSingularCohomology (TopCat.of A) n) :=
    ModuleCat.subsingleton_of_isZero (empty_positive_cohomology_isZero (TopCat.of A) n hn)
  letI : Subsingleton (qzSingularCohomology (TopCat.of A) (n + 1)) :=
    ModuleCat.subsingleton_of_isZero
      (empty_positive_cohomology_isZero (TopCat.of A) (n + 1) (by omega))
  have h₁ : Function.Exact (qzConnecting X A n) (qzRelativeToAbsolute X A (n + 1)) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((qzPairSequence_shortExact X A).homology_exact₁ n (n + 1) (by simp))
  have h₂ : Function.Exact (qzRelativeToAbsolute X A (n + 1))
      (qzSingularCohomologyMap (n + 1) (IntegerHomology.inclusion X A)) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((qzPairSequence_shortExact X A).homology_exact₂ (n + 1))
  constructor
  · suffices hz : ∀ x, qzRelativeToAbsolute X A (n + 1) x = 0 → x = 0 by
      intro x y hxy
      exact sub_eq_zero.mp (hz (x-y) (by rw [map_sub, hxy, sub_self]))
    intro x hx
    obtain ⟨a, rfl⟩ := (h₁ x).mp hx
    rw [Subsingleton.elim a 0, map_zero]
  · intro x
    exact (h₂ x).mp (Subsingleton.elim _ _)

theorem forget_bijective_of_compact (X : TopCat.{0}) [CompactSpace X]
    (n : ℕ) (hn : n ≠ 0) : Function.Bijective (forget X (n + 1)) := by
  let K : Compacts X := ⊤
  letI : IsEmpty ↥((K : Set X)ᶜ) :=
    ⟨fun x => x.property (show x.val ∈ (K : Set X) from mem_univ _)⟩
  have hb := emptyPairToAbsolute_bijective X (K : Set X)ᶜ n hn
  have htop (x : CompactCohomology X (n + 1)) :
      ∃ y : supportFamily X (n + 1) K, ofSupport X (n + 1) K y = x := by
    obtain ⟨L, y, rfl⟩ := exists_support_representative X (n + 1) x
    exact ⟨supportMap X (n + 1) L K le_top y, ofSupport_map X (n + 1) L K le_top y⟩
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := htop x
    obtain ⟨y, rfl⟩ := htop y
    rw [forget_ofSupport, forget_ofSupport] at hxy
    exact congrArg (ofSupport X (n + 1) K) (hb.injective hxy)
  · intro x
    obtain ⟨y, hy⟩ := hb.surjective x
    exact ⟨ofSupport X (n + 1) K y, (forget_ofSupport X (n + 1) K y).trans hy⟩

theorem forget_extensionByZero (X : TopCat.{0}) [T2Space X]
    (U : Set X) (hU : IsOpen U) (n : ℕ) (x : CompactCohomology (TopCat.of U) n) :
    qzSingularCohomologyMap n (IntegerHomology.inclusion X U)
        (forget X n (extensionByZero X U hU n x)) =
      forget (TopCat.of U) n x := by
  obtain ⟨K, x, rfl⟩ := exists_support_representative (TopCat.of U) n x
  rw [extensionByZero_ofSupport, forget_ofSupport, forget_ofSupport]
  have h := ConcreteCategory.congr_hom
    (relativeToAbsolute_natural (IntegerHomology.inclusion X U)
      (supportInclusion_mapsTo X U K) n) (extensionAtSupport X U hU n K x)
  change qzRelativeToAbsolute (TopCat.of U) (K : Set U)ᶜ n
    (supportRestriction X U n K (extensionAtSupport X U hU n K x)) = _ at h
  rw [supportRestriction_extensionAtSupport] at h
  exact h.symm

end RauzyN4.R148QZCompactSupportForget
