import RauzyN4.R148QZCompactSupportDirected
import RauzyN4.R148QZCohomologyWithSupportMayerVietoris

/-! Actual ambient-support representatives on a literal open subspace.
These are the existing Q/Z compact-support colimits and actual excision
maps; zero detection remains a genuine larger-compact-support relation. -/

noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148QZCompactSupportRelativeSupport
open R148QZRelativeCohomology R148QZCompactSupport R148QZCompactSupportOpen
open R148QZCompactSupportOpenNaturality R148QZCompactSupportDirected
open R148QZCohomologyWithSupportMayerVietoris
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev relativeSupportMap (n : ℕ) (K L : Compacts X) (hKL : K ≤ L) :=
  supportMap (TopCat.of X) n K L hKL

/-- Composition of the actual identity maps of complementary pairs. -/
theorem relativeSupportMap_comp (n : ℕ) (K L M : Compacts X)
    (hKL : K ≤ L) (hLM : L ≤ M) :
    (relativeSupportMap n L M hLM).comp (relativeSupportMap n K L hKL) =
      relativeSupportMap n K M (hKL.trans hLM) := by
  exact (congrArg ModuleCat.Hom.hom
    (qzRelativeCohomologyMap_comp (𝟙 (TopCat.of X))
      (complement_mapsTo (TopCat.of X) L M hLM) (𝟙 (TopCat.of X))
      (complement_mapsTo (TopCat.of X) K L hKL) n)).symm

theorem relativeSupportMap_id (n : ℕ) (K : Compacts X) :
    relativeSupportMap n K K le_rfl = LinearMap.id := by
  exact congrArg ModuleCat.Hom.hom (qzRelativeCohomologyMap_id (TopCat.of X) (K : Set X)ᶜ n)

variable [T2Space X]

abbrev supportIn (U : Set X) (K : Compacts X) (hKU : (K : Set X) ⊆ U) :=
  supportInSubspace (TopCat.of X) U K hKU

/-- Restrict an actual ambient relative class and insert it into the
already defined compact-support colimit of the subspace. -/
def toCompactOn (n : ℕ) (U : Set X) (K : Compacts X) (hKU : (K : Set X) ⊆ U) :
    relativeCohomology n (K : Set X)ᶜ →ₗ[Scalars] CompactCohomology (TopCat.of U) n :=
  (ofSupport (TopCat.of U) n (supportIn U K hKU)).comp
    (ambientRestriction (TopCat.of X) U (supportIn U K hKU) K
      (supportInSubspace_ambient (TopCat.of X) U K hKU) n).hom

theorem toCompactOn_mono (n : ℕ) (U : Set X) (K L : Compacts X)
    (hKL : K ≤ L) (hKU : (K : Set X) ⊆ U) (hLU : (L : Set X) ⊆ U)
    (a : relativeCohomology n (K : Set X)ᶜ) :
    toCompactOn n U L hLU (relativeSupportMap n K L hKL a) = toCompactOn n U K hKU a := by
  let hsub : supportIn U K hKU ≤ supportIn U L hLU := fun _ hx => hKL hx
  have h := congrArg (fun f : supportModule (TopCat.of X) n K ⟶
      supportModule (TopCat.of U) n (supportIn U L hLU) => f a)
    (ambientRestriction_support_square (TopCat.of X) U
      (supportIn U K hKU) (supportIn U L hLU) K L hsub hKL
      (supportInSubspace_ambient (TopCat.of X) U K hKU)
      (supportInSubspace_ambient (TopCat.of X) U L hLU) n)
  exact (congrArg (ofSupport (TopCat.of U) n (supportIn U L hLU)) h.symm).trans
    (ofSupport_map (TopCat.of U) n (supportIn U K hKU) (supportIn U L hLU) hsub
      (ambientRestriction (TopCat.of X) U (supportIn U K hKU) K
        (supportInSubspace_ambient (TopCat.of X) U K hKU) n a))

theorem toCompactOn_extension (n : ℕ) (U : Set X) (hU : IsOpen U)
    (K : Compacts X) (hKU : (K : Set X) ⊆ U)
    (a : relativeCohomology n (K : Set X)ᶜ) :
    extensionByZero (TopCat.of X) U hU n (toCompactOn n U K hKU a) =
      ofSupport (TopCat.of X) n K a :=
  extensionByZero_of_ambientRestriction (TopCat.of X) U hU _ K
    (supportInSubspace_ambient (TopCat.of X) U K hKU) n a

theorem toCompactOn_exists_representative (n : ℕ) (U : Set X) (hU : IsOpen U)
    (a : CompactCohomology (TopCat.of U) n) :
    ∃ (K : Compacts X) (hKU : (K : Set X) ⊆ U)
      (b : relativeCohomology n (K : Set X)ᶜ), toCompactOn n U K hKU b = a := by
  obtain ⟨L, b, rfl⟩ := exists_support_representative (TopCat.of U) n a
  let K := supportInAmbient (TopCat.of X) U L
  have hKU : (K : Set X) ⊆ U := supportInAmbient_subset (TopCat.of X) U L
  have hL : supportIn U K hKU = L := by
    apply Compacts.ext
    ext x
    exact mem_supportInAmbient (TopCat.of X) U L x
  let e := ambientRestrictionIso (TopCat.of X) U hU L K rfl n
  refine ⟨K, hKU, e.inv b, ?_⟩
  have aux (N : Compacts U) (hN : N = L)
      (hNK : supportInAmbient (TopCat.of X) U N = K) :
      ofSupport (TopCat.of U) n N
          (ambientRestriction (TopCat.of X) U N K hNK n (e.inv b)) =
        ofSupport (TopCat.of U) n L b := by
    subst N
    exact congrArg (ofSupport (TopCat.of U) n L)
      (congrArg (fun f : supportModule (TopCat.of U) n L ⟶
        supportModule (TopCat.of U) n L => f b) e.inv_hom_id)
  exact aux _ hL (supportInSubspace_ambient (TopCat.of X) U K hKU)

theorem toCompactOn_eq_zero_iff (n : ℕ) (U : Set X) (hU : IsOpen U)
    (K : Compacts X) (hKU : (K : Set X) ⊆ U)
    (a : relativeCohomology n (K : Set X)ᶜ) :
    toCompactOn n U K hKU a = 0 ↔
      ∃ (L : Compacts X) (_ : (L : Set X) ⊆ U) (hKL : K ≤ L),
        relativeSupportMap n K L hKL a = 0 := by
  constructor
  · intro ha
    change ofSupport (TopCat.of U) n (supportIn U K hKU) _ = 0 at ha
    obtain ⟨N, hKN, hz⟩ := (ofSupport_eq_zero_iff (TopCat.of U) n _ _).mp ha
    let L := supportInAmbient (TopCat.of X) U N
    have hLU : (L : Set X) ⊆ U := supportInAmbient_subset (TopCat.of X) U N
    have hKL : K ≤ L := by
      intro x hx
      exact ⟨⟨x, hKU hx⟩, hKN hx, rfl⟩
    refine ⟨L, hLU, hKL, ?_⟩
    let e := ambientRestrictionIso (TopCat.of X) U hU N L rfl n
    apply ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).injective
    rw [map_zero]
    have h := congrArg (fun f : supportModule (TopCat.of X) n K ⟶
        supportModule (TopCat.of U) n N => f a)
      (ambientRestriction_support_square (TopCat.of X) U (supportIn U K hKU) N K L
        hKN hKL (supportInSubspace_ambient (TopCat.of X) U K hKU) rfl n)
    exact h.symm.trans hz
  · rintro ⟨L, hLU, hKL, ha⟩
    rw [← toCompactOn_mono n U K L hKL hKU hLU a, ha, map_zero]

theorem toCompactOn_inclusion (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (K : Compacts X) (hKU : (K : Set X) ⊆ U)
    (a : relativeCohomology n (K : Set X)ᶜ) :
    extensionBetween (TopCat.of X) hU hV hUV n (toCompactOn n U K hKU a) =
      toCompactOn n V K (hKU.trans hUV) a := by
  let KU := supportIn U K hKU
  let KV := supportIn V K (hKU.trans hUV)
  have hKU' : supportInAmbient (TopCat.of X) U KU = K :=
    supportInSubspace_ambient (TopCat.of X) U K hKU
  have hKV' : supportInAmbient (TopCat.of X) V KV = K :=
    supportInSubspace_ambient (TopCat.of X) V K (hKU.trans hUV)
  have hs := ambientRestriction_square (TopCat.of X) hUV KU KV (hKU'.trans hKV'.symm) n
  have hs' : ambientRestriction (TopCat.of X) V KV K hKV' n ≫
      nestedRestriction (TopCat.of X) hUV KU KV (hKU'.trans hKV'.symm) n =
      ambientRestriction (TopCat.of X) U KU K hKU' n := by
    unfold ambientRestriction nestedRestriction
    rw [← qzRelativeCohomologyMap_comp
      (IntegerHomology.setInclusion hUV)
      (nested_mapsTo (TopCat.of X) hUV KU KV (hKU'.trans hKV'.symm))
      (IntegerHomology.inclusion (TopCat.of X) V)
      (ambient_mapsTo (TopCat.of X) V KV K hKV') n]
    apply R148QZExcision.qzRelativePullback_congr
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  let e := nestedRestrictionIso (TopCat.of X) hU hV hUV KU KV (hKU'.trans hKV'.symm) n
  have he : ambientRestriction (TopCat.of X) U KU K hKU' n ≫ e.inv =
      ambientRestriction (TopCat.of X) V KV K hKV' n := by
    have hsE : ambientRestriction (TopCat.of X) V KV K hKV' n ≫ e.hom =
        ambientRestriction (TopCat.of X) U KU K hKU' n := by
      simpa only [e, nestedRestrictionIso_hom] using hs'
    rw [← hsE, Category.assoc, e.hom_inv_id, Category.comp_id]
  change extensionBetween (TopCat.of X) hU hV hUV n
      (ofSupport (TopCat.of U) n KU _) = ofSupport (TopCat.of V) n KV _
  rw [extensionBetween_ofSupport_same (TopCat.of X) hU hV hUV n KU KV
    (hKU'.trans hKV'.symm)]
  exact congrArg (ofSupport (TopCat.of V) n KV)
    (congrArg (fun f : supportModule (TopCat.of X) n K ⟶ supportModule (TopCat.of V) n KV => f a) he)

end RauzyN4.R148QZCompactSupportRelativeSupport
