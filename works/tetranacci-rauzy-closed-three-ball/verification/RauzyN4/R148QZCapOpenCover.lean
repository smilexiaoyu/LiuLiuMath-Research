import RauzyN4.R148QZCapHomeomorphTransfer
import RauzyN4.R148QZCapDirectedUnion
import DifferentialGeometry.Topology.OpenCoverInduction

/-! Actual orientation restrictions and directed open-cover cap gluing.
All coherence equations are proved from the common ambient family. -/
noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148QZCapOpenCover
open R148QZCompactSupportCap R148QZCompactSupport R148QZCompactSupportOpen
open R148QZCompactSupportOpenNaturality R148QZCapOrientationTransport
open R148QZCapHomeomorphTransfer R148QZCapDirectedUnion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable (X : TopCat.{0}) [T2Space X]

def restrictedOpenFamily (n : ℕ) (U : Set X) (hU : IsOpen U)
    (c : CompatibleIntegerFamily X n) : CompatibleIntegerFamily (TopCat.of U) n :=
  restrictFamily n (singularSubspaceInclusion U) hU.isOpenEmbedding_subtypeVal c

theorem restrictedOpenFamily_map (n : ℕ) (U : Set X) (hU : IsOpen U)
    (c : CompatibleIntegerFamily X n) (K : Compacts U) :
    IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion X U)
      (supportInclusion_mapsTo X U K) n ((restrictedOpenFamily X n U hU c).classAt K) =
        c.classAt (supportInAmbient X U K) :=
  restrictFamily_map n (singularSubspaceInclusion U) hU.isOpenEmbedding_subtypeVal c K

theorem restrictedOpenFamily_localGenerator (n : ℕ) (U : Set X) (hU : IsOpen U)
    (c : CompatibleIntegerFamily X n)
    (hp : ∀ p : X, Function.Bijective (fun z : ℤ => z • c.classAt {p})) (p : U) :
    Function.Bijective (fun z : ℤ => z • (restrictedOpenFamily X n U hU c).classAt {p}) :=
  restrictFamily_localGenerator n (singularSubspaceInclusion U)
    hU.isOpenEmbedding_subtypeVal c p (hp p)

theorem restrictedOpenFamily_natural (n : ℕ) (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ⊆ V) (c : CompatibleIntegerFamily X n) (K : Compacts U) :
    IntegerHomology.relativeHomologyMap (IntegerHomology.setInclusion hUV)
      (nested_mapsTo X hUV K (targetSupport X hUV K) (targetSupport_same X hUV K)) n
        ((restrictedOpenFamily X n U hU c).classAt K) =
      (restrictedOpenFamily X n V hV c).classAt (targetSupport X hUV K) := by
  exact familyMap_of_comp n (ContinuousMap.inclusion hUV) (singularSubspaceInclusion V)
    (Set.inclusion_injective hUV) hV.isOpenEmbedding_subtypeVal
    (restrictedOpenFamily X n U hU c) (restrictedOpenFamily X n V hV c) c
    (restrictedOpenFamily_map X n U hU c) (restrictedOpenFamily_map X n V hV c) K

/-- Directed-cover gluing with all orientation compatibility discharged.
The remaining local premise is the actual cap theorem on each member. -/
theorem cap_bijective_of_directed_open_cover
    {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hmono : Monotone U)
    (hcover : (⋃ i, U i) = Set.univ) (k m : ℕ)
    (hlocal : ∀ i (c : CompatibleIntegerFamily (TopCat.of (U i)) (k + m)),
      (∀ p : U i, Function.Bijective (fun z : ℤ => z • c.classAt {p})) →
        Function.Bijective (compactSupportCap (TopCat.of (U i)) k m c))
    (c : CompatibleIntegerFamily X (k + m))
    (hp : ∀ p : X, Function.Bijective (fun z : ℤ => z • c.classAt {p})) :
    Function.Bijective (compactSupportCap X k m c) := by
  exact compactSupportCap_bijective_of_directedCover X U hU hmono hcover k m c
    (fun i => restrictedOpenFamily X (k + m) (U i) (hU i) c)
    (fun i => restrictedOpenFamily_map X (k + m) (U i) (hU i) c)
    (fun i j hij => restrictedOpenFamily_natural X (k + m) (U i) (U j)
      (hU i) (hU j) (hmono hij) c)
    (fun i => hlocal i _ (restrictedOpenFamily_localGenerator X (k + m) (U i) (hU i) c hp))

/-- The actual cap property on a subspace, in all complementary degrees. -/
def CapProperty (n : ℕ) (S : Set X) : Prop :=
  ∀ k m : ℕ, k + m = n → ∀ c : CompatibleIntegerFamily (TopCat.of S) (k + m),
    (∀ p : S, Function.Bijective (fun z : ℤ => z • c.classAt {p})) →
      Function.Bijective (compactSupportCap (TopCat.of S) k m c)

theorem capProperty_preimage (n : ℕ) (S T : Set X) (hTS : T ⊆ S)
    (hT : CapProperty X n T) : CapProperty (TopCat.of S) n (Subtype.val ⁻¹' T) := by
  intro k m hkm c hp
  let e : (Subtype.val ⁻¹' T : Set S) ≃ₜ T :=
    _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (show T ⊆ range (Subtype.val : S → X) from fun x hx => ⟨⟨x, hTS hx⟩, rfl⟩)
  exact compactSupportCap_bijective_transfer e.symm k m (hT k m hkm) c hp

theorem capProperty_directed_sUnion (n : ℕ) (S : Set (Set X)) (hSne : S.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) S) (hS : ∀ U ∈ S, IsOpen U ∧ CapProperty X n U) :
    CapProperty X n (⋃₀ S) := by
  letI : Nonempty S := hSne.to_subtype
  letI : IsDirectedOrder S := hdir.isDirectedOrder
  let U : S → Set (⋃₀ S) := fun i => Subtype.val ⁻¹' (i : Set X)
  have hU (i : S) : IsOpen (U i) := (hS i i.property).1.preimage continuous_subtype_val
  have hmono : Monotone U := fun _ _ hij => preimage_mono hij
  have hcover : ⋃ i, U i = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨V, hVS, hpV⟩ := p.property
    exact mem_iUnion.mpr ⟨⟨V, hVS⟩, hpV⟩
  intro k m hkm c hp
  apply cap_bijective_of_directed_open_cover (TopCat.of (⋃₀ S)) U hU hmono hcover k m ?_ c hp
  intro i
  exact capProperty_preimage X n (⋃₀ S) i (subset_sUnion_of_mem i.property)
    (hS i i.property).2 k m hkm

end RauzyN4.R148QZCapOpenCover
