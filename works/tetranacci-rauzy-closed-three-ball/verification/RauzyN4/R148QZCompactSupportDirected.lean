import RauzyN4.R148QZCompactSupportOpenNaturality

/-! Actual compact-support Q/Z cohomology on a directed open cover.

Compactness puts each genuine ambient support in one member of the cover.
Excision gives the representative there. An ambient zero relation uses a
larger compact support, which also lies in a later member. Consequently the
actual extension-by-zero system has colimit the existing compact-support
cohomology of the union. No cap isomorphism or duality hypothesis is used.
-/

noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits

namespace RauzyN4.R148QZCompactSupportDirected

open R148QZRelativeCohomology R148QZCompactSupport R148QZCompactSupportOpen
open R148QZCompactSupportOpenNaturality

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable (X : TopCat.{0}) [T2Space X]

/-- An ambient compact set contained in U, regarded as a compact set of U. -/
def supportInSubspace (U : Set X) (K : Compacts X) (hKU : (K : Set X) ⊆ U) : Compacts U where
  carrier := Subtype.val ⁻¹' (K : Set X)
  isCompact' := IsInducing.subtypeVal.isCompact_preimage' K.isCompact
    (by simpa only [Subtype.range_val] using hKU)

@[simp] theorem supportInSubspace_ambient (U : Set X) (K : Compacts X)
    (hKU : (K : Set X) ⊆ U) :
    supportInAmbient X U (supportInSubspace X U K hKU) = K := by
  apply Compacts.ext
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hx
    exact ⟨⟨x, hKU hx⟩, hx, rfl⟩

/-- Naturality of the actual ambient restriction with equal named supports. -/
theorem ambientRestriction_support_square (U : Set X)
    (K L : Compacts U) (M N : Compacts X) (hKL : K ≤ L) (hMN : M ≤ N)
    (hKM : supportInAmbient X U K = M) (hLN : supportInAmbient X U L = N) (n : ℕ) :
    ambientRestriction X U K M hKM n ≫ ModuleCat.ofHom (supportMap (TopCat.of U) n K L hKL) =
      ModuleCat.ofHom (supportMap X n M N hMN) ≫ ambientRestriction X U L N hLN n := by
  subst M
  subst N
  exact supportRestriction_naturality X U n K L hKL

section DirectedCover

variable {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
variable (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hmono : Monotone U)
variable (hcover : (⋃ i, U i) = Set.univ)

include hU hmono hcover

/-- Directedness strengthens the finite-subcover conclusion to one member. -/
theorem compact_subset_member (K : Compacts X) : ∃ i, (K : Set X) ⊆ U i := by
  apply K.isCompact.elim_directed_cover U hU
  · rw [hcover]
    exact subset_univ _
  · intro i j
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, hmono hik, hmono hjk⟩

theorem compact_subset_later_member (K : Compacts X) (i : ι) :
    ∃ j, i ≤ j ∧ (K : Set X) ⊆ U j := by
  obtain ⟨k, hk⟩ := compact_subset_member X U hU hmono hcover K
  obtain ⟨j, hij, hkj⟩ := exists_ge_ge i k
  exact ⟨j, hij, hk.trans (hmono hkj)⟩

/-- Every actual ambient compact-support class extends from one member. -/
theorem exists_open_representative (n : ℕ) (z : CompactCohomology X n) :
    ∃ (i : ι) (a : CompactCohomology (TopCat.of (U i)) n),
      extensionByZero X (U i) (hU i) n a = z := by
  obtain ⟨K, b, rfl⟩ := exists_support_representative X n z
  obtain ⟨i, hKi⟩ := compact_subset_member X U hU hmono hcover K
  let L := supportInSubspace X (U i) K hKi
  have hLK : supportInAmbient X (U i) L = K := supportInSubspace_ambient X (U i) K hKi
  refine ⟨i, ofSupport (TopCat.of (U i)) n L (ambientRestriction X (U i) L K hLK n b), ?_⟩
  exact extensionByZero_of_ambientRestriction X (U i) (hU i) L K hLK n b

/-- A zero ambient extension already vanishes after actual extension to a
later open member, because its compact support relation fits there. -/
theorem extensionByZero_eventual_zero (n : ℕ) (i : ι)
    (a : CompactCohomology (TopCat.of (U i)) n)
    (ha : extensionByZero X (U i) (hU i) n a = 0) :
    ∃ (j : ι) (hij : i ≤ j),
      extensionBetween X (hU i) (hU j) (hmono hij) n a = 0 := by
  obtain ⟨K, b, rfl⟩ := exists_support_representative (TopCat.of (U i)) n a
  rw [extensionByZero_ofSupport] at ha
  obtain ⟨N, hMN, hNzero⟩ :=
    (ofSupport_eq_zero_iff X n (supportInAmbient X (U i) K)
      (extensionAtSupport X (U i) (hU i) n K b)).mp ha
  obtain ⟨j, hij, hNj⟩ := compact_subset_later_member X U hU hmono hcover N i
  let L := targetSupport X (hmono hij) K
  let P := supportInSubspace X (U j) N hNj
  have hLM : supportInAmbient X (U j) L = supportInAmbient X (U i) K :=
    (targetSupport_same X (hmono hij) K).symm
  have hPN : supportInAmbient X (U j) P = N := supportInSubspace_ambient X (U j) N hNj
  have hLP : L ≤ P := by
    intro y hy
    change y.val ∈ (N : Set X)
    apply hMN
    rw [← hLM]
    exact ⟨y, hy, rfl⟩
  have hs := congrArg
    (fun f : supportModule X n (supportInAmbient X (U i) K) ⟶
      supportModule (TopCat.of (U j)) n P => f (extensionAtSupport X (U i) (hU i) n K b))
    (ambientRestriction_support_square X (U j) L P (supportInAmbient X (U i) K) N
      hLP hMN hLM hPN n)
  change supportMap (TopCat.of (U j)) n L P hLP
      (ambientRestriction X (U j) L (supportInAmbient X (U i) K) hLM n
        (extensionAtSupport X (U i) (hU i) n K b)) =
    ambientRestriction X (U j) P N hPN n
      (supportMap X n (supportInAmbient X (U i) K) N hMN
        (extensionAtSupport X (U i) (hU i) n K b)) at hs
  rw [hNzero, map_zero] at hs
  refine ⟨j, hij, ?_⟩
  rw [extensionBetween_ofSupport, extendSupport_apply]
  change ofSupport (TopCat.of (U j)) n L
    (ambientRestriction X (U j) L (supportInAmbient X (U i) K) hLM n
      (extensionAtSupport X (U i) (hU i) n K b)) = 0
  rw [← ofSupport_map (TopCat.of (U j)) n L P hLP, hs, map_zero]

theorem extensionByZero_eq_zero_iff (n : ℕ) (i : ι)
    (a : CompactCohomology (TopCat.of (U i)) n) :
    extensionByZero X (U i) (hU i) n a = 0 ↔
      ∃ (j : ι) (hij : i ≤ j), extensionBetween X (hU i) (hU j) (hmono hij) n a = 0 := by
  constructor
  · exact extensionByZero_eventual_zero X U hU hmono hcover n i a
  · rintro ⟨j, hij, hz⟩
    have h := LinearMap.congr_fun (extensionByZero_nested X (hU i) (hU j) (hmono hij) n) a
    change extensionByZero X (U j) (hU j) n
      (extensionBetween X (hU i) (hU j) (hmono hij) n a) =
        extensionByZero X (U i) (hU i) n a at h
    rw [hz, map_zero] at h
    exact h.symm

end DirectedCover

section Colimit

variable {ι : Type} [Preorder ι]
variable (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hmono : Monotone U)

local instance indexDecidableEq : DecidableEq ι := Classical.decEq _

abbrev openFamily (n : ℕ) (i : ι) := CompactCohomology (TopCat.of (U i)) n

/-- The directed transition is the previously constructed actual extension. -/
def openMap (n : ℕ) (i j : ι) (hij : i ≤ j) :
    openFamily X U n i →ₗ[Scalars] openFamily X U n j :=
  extensionBetween X (hU i) (hU j) (hmono hij) n

instance openMap_directedSystem (n : ℕ) :
    DirectedSystem (openFamily X U n) (openMap X U hU hmono n · · ·) where
  map_self {i} a := by
    change extensionBetween X (hU i) (hU i) (hmono le_rfl) n a = a
    rw [extensionBetween_id]
    rfl
  map_map {k j i} hij hjk a := by
    exact LinearMap.congr_fun
      (extensionBetween_comp X (hU i) (hU j) (hU k) (hmono hij) (hmono hjk) n) a

abbrev OpenCoverColimit (n : ℕ) :=
  Module.DirectLimit (openFamily X U n) (openMap X U hU hmono n)

def ofOpen (n : ℕ) (i : ι) : openFamily X U n i →ₗ[Scalars] OpenCoverColimit X U hU hmono n :=
  Module.DirectLimit.of Scalars ι (openFamily X U n) (openMap X U hU hmono n) i

/-- The canonical map on the actual directed-system colimit. -/
def coverComparison (n : ℕ) : OpenCoverColimit X U hU hmono n →ₗ[Scalars] CompactCohomology X n :=
  Module.DirectLimit.lift Scalars ι (openFamily X U n) (openMap X U hU hmono n)
    (fun i => extensionByZero X (U i) (hU i) n)
    (fun i j hij a =>
      LinearMap.congr_fun (extensionByZero_nested X (hU i) (hU j) (hmono hij) n) a)

@[simp] theorem coverComparison_ofOpen (n : ℕ) (i : ι) (a : openFamily X U n i) :
    coverComparison X U hU hmono n (ofOpen X U hU hmono n i a) =
      extensionByZero X (U i) (hU i) n a := Module.DirectLimit.lift_of _ _ _

variable [IsDirectedOrder ι] [Nonempty ι]
variable (hcover : (⋃ i, U i) = Set.univ)

include hU hmono hcover

theorem coverComparison_surjective (n : ℕ) : Function.Surjective (coverComparison X U hU hmono n) := by
  intro z
  obtain ⟨i, a, ha⟩ := exists_open_representative X U hU hmono hcover n z
  exact ⟨ofOpen X U hU hmono n i a, (coverComparison_ofOpen X U hU hmono n i a).trans ha⟩

theorem coverComparison_injective (n : ℕ) : Function.Injective (coverComparison X U hU hmono n) := by
  have hzero (z : OpenCoverColimit X U hU hmono n)
      (hz : coverComparison X U hU hmono n z = 0) : z = 0 := by
    obtain ⟨i, a, rfl⟩ := Module.DirectLimit.exists_of z
    change coverComparison X U hU hmono n (ofOpen X U hU hmono n i a) = 0 at hz
    rw [coverComparison_ofOpen] at hz
    obtain ⟨j, hij, hj⟩ := extensionByZero_eventual_zero X U hU hmono hcover n i a hz
    change ofOpen X U hU hmono n i a = 0
    have hf : ofOpen X U hU hmono n j (openMap X U hU hmono n i j hij a) =
        ofOpen X U hU hmono n i a := Module.DirectLimit.of_f
    rw [← hf]
    change ofOpen X U hU hmono n j (extensionBetween X (hU i) (hU j) (hmono hij) n a) = 0
    rw [hj, map_zero]
  intro a b hab
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hab, sub_self]

/-- Directed-open continuity for actual Q/Z compact-support cohomology. -/
def coverComparisonEquiv (n : ℕ) :
    OpenCoverColimit X U hU hmono n ≃ₗ[Scalars] CompactCohomology X n :=
  LinearEquiv.ofBijective (coverComparison X U hU hmono n)
    ⟨coverComparison_injective X U hU hmono hcover n,
      coverComparison_surjective X U hU hmono hcover n⟩

@[simp] theorem coverComparisonEquiv_ofOpen (n : ℕ) (i : ι) (a : openFamily X U n i) :
    coverComparisonEquiv X U hU hmono hcover n (ofOpen X U hU hmono n i a) =
      extensionByZero X (U i) (hU i) n a := coverComparison_ofOpen X U hU hmono n i a

end Colimit

end RauzyN4.R148QZCompactSupportDirected
