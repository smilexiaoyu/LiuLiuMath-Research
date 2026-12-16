import RauzyN4.R148QZLocalCapAllDegrees
import RauzyN4.R148QZCompactSupportCap
import RauzyN4.R148QZExcision
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanCompactHomology

/-! The actual Euclidean compact-support Q/Z cap base case.

Closed balls, rather than a singleton, provide cofinal compact supports.
The actual identity map from the closed-ball complementary pair to the
point complementary pair is a homology isomorphism by the proved radial
homotopy equivalence. Natural injective-coefficient UCT gives its actual
Q/Z cohomology pullback isomorphism. These maps prove that the singleton
representative map to the existing compact-support colimit is bijective.
The actual cap formula then transfers the proved point-local cap theorem.
-/

noncomputable section
open Set Topology TopologicalSpace Metric CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace RauzyN4.R148QZEuclideanCompactSupport

open R148QZRelativeCohomology R148QZRelativeCapHomology R148QZExcision
open R148QZCompactSupport R148QZCompactSupportOpen R148QZCompactSupportCap
open R148QZLocalCapAllDegrees

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

section StarConvex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pointPair_mapsTo {K : Set E} {p : E} (hp : p ∈ K) :
    MapsTo (𝟙 (TopCat.of E)) Kᶜ ({p}ᶜ : Set E) :=
  compl_subset_compl.mpr (singleton_subset_iff.mpr hp)

/-- The vendor's radial pair isomorphism in the unchanged actual integer
relative chain model. Its forward map is identified below. -/
def actualBoundedStarConvexLocalHomologyIso (n : ℕ) {K : Set E} {p : E}
    (hp : p ∈ K) (hs : StarConvex ℝ p K) (hb : Bornology.IsBounded K) :
    IntegerHomology.relativeHomology (TopCat.of E) Kᶜ n ≅
      IntegerHomology.relativeHomology (TopCat.of E) ({p}ᶜ : Set E) n :=
  (vendorIntegerRelativeHomologyIso Kᶜ n).symm ≪≫
    integralBoundedStarConvexLocalHomologyIso n hp hs hb ≪≫
      vendorIntegerRelativeHomologyIso ({p}ᶜ : Set E) n

@[simp] theorem actualBoundedStarConvexLocalHomologyIso_hom (n : ℕ) {K : Set E} {p : E}
    (hp : p ∈ K) (hs : StarConvex ℝ p K) (hb : Bornology.IsBounded K) :
    (actualBoundedStarConvexLocalHomologyIso n hp hs hb).hom =
      IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of E)) (pointPair_mapsTo hp) n := by
  apply (cancel_epi (vendorIntegerRelativeHomologyIso Kᶜ n).hom).1
  simp only [actualBoundedStarConvexLocalHomologyIso, Iso.trans_hom, Iso.symm_hom,
    Iso.hom_inv_id_assoc]
  exact vendorIntegerRelativeHomologyIso_natural n (ContinuousMap.id E) (pointPair_mapsTo hp)

/-- The actual Q/Z point-to-bounded-star-convex support map is an
isomorphism, by natural UCT applied to that specified integer map. -/
theorem qzPointPairMap_isIso (n : ℕ) {K : Set E} {p : E}
    (hp : p ∈ K) (hs : StarConvex ℝ p K) (hb : Bornology.IsBounded K) :
    IsIso (qzRelativeCohomologyMap (𝟙 (TopCat.of E)) (pointPair_mapsTo hp) n) := by
  letI : IsIso (IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of E)) (pointPair_mapsTo hp) n) := by
    rw [← actualBoundedStarConvexLocalHomologyIso_hom n hp hs hb]
    infer_instance
  exact qzHomologyMap_isIso_of_homologyMap_isIso
    (IntegerHomology.relativeChainsMap (𝟙 (TopCat.of E)) (pointPair_mapsTo hp)) n

theorem supportMap_singleton_bijective (n : ℕ) (p : E) (K : Compacts E)
    (hpK : ({p} : Compacts E) ≤ K) (hs : StarConvex ℝ p (K : Set E)) :
    Function.Bijective (supportMap (TopCat.of E) n {p} K hpK) := by
  letI := qzPointPairMap_isIso n (singleton_subset_iff.mp hpK) hs K.isCompact.isBounded
  exact (ConcreteCategory.isIso_iff_bijective
    (qzRelativeCohomologyMap (𝟙 (TopCat.of E))
      (pointPair_mapsTo (singleton_subset_iff.mp hpK)) n)).mp inferInstance

end StarConvex

section Euclidean

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Closed balls containing each compact support give the required
cofinal supersets; point-to-ball maps are bijective by the radial argument. -/
theorem exists_compact_superset_with_bijective_point_map
    (n : ℕ) (p : E) (K : Compacts E) :
    ∃ L : Compacts E, K ≤ L ∧ ∃ hpL : ({p} : Compacts E) ≤ L,
      Function.Bijective (supportMap (TopCat.of E) n {p} L hpL) := by
  obtain ⟨r, hr, hKr⟩ := K.isCompact.isBounded.subset_closedBall_lt 0 p
  let L : Compacts E := ⟨closedBall p r, isCompact_closedBall p r⟩
  have hp : p ∈ closedBall p r := mem_closedBall_self hr.le
  refine ⟨L, hKr, singleton_subset_iff.mpr hp, ?_⟩
  exact supportMap_singleton_bijective n p L (singleton_subset_iff.mpr hp)
    ((convex_closedBall p r).starConvex hp)

/-- The singleton representative map is bijective because every compact
support and every compact zero relation admits such a larger closed ball. -/
theorem ofSupport_singleton_bijective (n : ℕ) (p : E) :
    Function.Bijective (ofSupport (TopCat.of E) n ({p} : Compacts E)) := by
  have hzero (a : supportFamily (TopCat.of E) n ({p} : Compacts E))
      (ha : ofSupport (TopCat.of E) n {p} a = 0) : a = 0 := by
    obtain ⟨K, hpK, hK⟩ := (ofSupport_eq_zero_iff (TopCat.of E) n {p} a).mp ha
    obtain ⟨L, hKL, hpL, hL⟩ := exists_compact_superset_with_bijective_point_map E n p K
    have hcomp : supportMap (TopCat.of E) n K L hKL
        (supportMap (TopCat.of E) n {p} K hpK a) =
      supportMap (TopCat.of E) n {p} L hpL a := by
      change (qzRelativeCohomologyMap (𝟙 (TopCat.of E))
          (complement_mapsTo (TopCat.of E) {p} K hpK) n ≫
        qzRelativeCohomologyMap (𝟙 (TopCat.of E))
          (complement_mapsTo (TopCat.of E) K L hKL) n) a =
        qzRelativeCohomologyMap (𝟙 (TopCat.of E))
          (complement_mapsTo (TopCat.of E) {p} L hpL) n a
      rw [← qzRelativeCohomologyMap_comp (𝟙 (TopCat.of E))
        (complement_mapsTo (TopCat.of E) K L hKL) (𝟙 (TopCat.of E))
        (complement_mapsTo (TopCat.of E) {p} K hpK) n]
      rfl
    rw [hK, map_zero] at hcomp
    exact hL.injective (hcomp.symm.trans (map_zero _).symm)
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hab, sub_self]
  · intro z
    obtain ⟨K, b, rfl⟩ := exists_support_representative (TopCat.of E) n z
    obtain ⟨L, hKL, hpL, hL⟩ := exists_compact_superset_with_bijective_point_map E n p K
    obtain ⟨a, ha⟩ := hL.surjective (supportMap (TopCat.of E) n K L hKL b)
    refine ⟨a, ?_⟩
    rw [← ofSupport_map (TopCat.of E) n {p} L hpL a, ha]
    exact ofSupport_map (TopCat.of E) n K L hKL b

/-- Explicit comparison with the existing compact-support colimit. -/
def pointSupportEquiv (n : ℕ) (p : E) :
    qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) n ≃ₗ[Scalars]
      CompactCohomology (TopCat.of E) n :=
  LinearEquiv.ofBijective (ofSupport (TopCat.of E) n {p}) (ofSupport_singleton_bijective E n p)

@[simp] theorem pointSupportEquiv_apply (n : ℕ) (p : E)
    (a : qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) n) :
    pointSupportEquiv E n p a = ofSupport (TopCat.of E) n {p} a := rfl

/-- The actual compact-support cap is bijective, in every complementary
degree, for the given genuine compatible integer family and its generator. -/
theorem compactSupportCap_bijective_of_local_generator
    (n : ℕ) (hd : Module.finrank ℝ E = n + 2) (p : E)
    (k m : ℕ) (hkm : k + m = n + 2)
    (c : CompatibleIntegerFamily (TopCat.of E) (k + m))
    (hc : Function.Bijective (fun z : ℤ => z • c.classAt {p})) :
    Function.Bijective (compactSupportCap (TopCat.of E) k m c) := by
  have hcomp : Function.Bijective
      (fun a : qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) k =>
        compactSupportCap (TopCat.of E) k m c (ofSupport (TopCat.of E) k {p} a)) := by
    simp only [compactSupportCap_ofSupport]
    change Function.Bijective
      (fun a : qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) k =>
        qzActualRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E) k m a (c.classAt {p}))
    exact qzNormedLocalCap_bijective_of_generator E n hd p k m hkm (c.classAt {p}) hc
  exact (Function.Bijective.of_comp_iff (compactSupportCap (TopCat.of E) k m c)
    (ofSupport_singleton_bijective E k p)).mp hcomp

theorem threeDimensional_compactSupportCap_bijective
    (hd : Module.finrank ℝ E = 3) (p : E) (k m : ℕ) (hkm : k + m = 3)
    (c : CompatibleIntegerFamily (TopCat.of E) (k + m))
    (hc : Function.Bijective (fun z : ℤ => z • c.classAt {p})) :
    Function.Bijective (compactSupportCap (TopCat.of E) k m c) :=
  compactSupportCap_bijective_of_local_generator E 1 hd p k m hkm c hc

end Euclidean

end RauzyN4.R148QZEuclideanCompactSupport
