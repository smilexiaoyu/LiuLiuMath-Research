import RauzyN4.R148QZRelativeCapHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CompactSupport

/-! Pointwise vanishing of a genuine relative integer class has a genuine
neighborhood witness. The comparison maps are the accepted natural coefficient
bridges, not abstract replacements of homology groups. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148RelativeLocalSupport
open R148QZRelativeCapHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000

variable {X : Type} [TopologicalSpace X]

/-- Restriction of the actual pair to a smaller support. -/
def restrict (n : ℕ) {K L : Set X} (hLK : L ⊆ K) :
    IntegerHomology.relativeHomology (TopCat.of X) Kᶜ n ⟶
      IntegerHomology.relativeHomology (TopCat.of X) Lᶜ n :=
  IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of X))
    (compl_subset_compl.mpr hLK) n

@[reassoc] theorem restrict_comp (n : ℕ) {K L M : Set X}
    (hLK : L ⊆ K) (hML : M ⊆ L) :
    restrict n hLK ≫ restrict n hML = restrict n (hML.trans hLK) := by
  unfold restrict
  rw [← IntegerHomology.relativeHomologyMap_comp]
  rfl

/-- This identity retains the actual map of pairs on both sides. -/
theorem restrict_coefficient_bridge (n : ℕ) {K L : Set X} (hLK : L ⊆ K)
    (a : integralRelativeHomology n Kᶜ) :
    (vendorIntegerRelativeHomologyIso Lᶜ n).hom
        (integralRelativeHomologyMap n (ContinuousMap.id X)
          (compl_subset_compl.mpr hLK) a) =
      restrict n hLK ((vendorIntegerRelativeHomologyIso Kᶜ n).hom a) := by
  exact ConcreteCategory.congr_hom
    (vendorIntegerRelativeHomologyIso_natural n (ContinuousMap.id X)
      (compl_subset_compl.mpr hLK)) a

/-- No compactness or manifold assumption on the support K. The compact set L
is obtained from the actual finite chains witnessing zero at the point. -/
theorem exists_compact_restriction_zero [T2Space X] [LocallyCompactSpace X]
    (n : ℕ) (K W : Set X) (p : X) (hp : p ∈ K)
    (hW : IsOpen W) (hpW : p ∈ W)
    (a : IntegerHomology.relativeHomology (TopCat.of X) Kᶜ n)
    (ha : restrict n (singleton_subset_iff.mpr hp) a = 0) :
    ∃ L : Set X, IsCompact L ∧ p ∈ interior L ∧ L ⊆ W ∧
      restrict n (show K ∩ L ⊆ K from inter_subset_left) a = 0 := by
  let av := (vendorIntegerRelativeHomologyIso Kᶜ n).inv a
  have hav : (vendorIntegerRelativeHomologyIso Kᶜ n).hom av = a :=
    Iso.inv_hom_id_apply _ _
  have hv : integralRelativeHomologyMap n (ContinuousMap.id X)
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hp)) av = 0 := by
    apply (vendorIntegerRelativeHomologyIso ({p}ᶜ : Set X) n).toLinearEquiv.injective
    change (vendorIntegerRelativeHomologyIso ({p}ᶜ : Set X) n).hom _ =
      (vendorIntegerRelativeHomologyIso ({p}ᶜ : Set X) n).hom 0
    rw [restrict_coefficient_bridge n (singleton_subset_iff.mpr hp), hav, ha, map_zero]
  obtain ⟨L, hL, hpL, hLW, hz⟩ :=
    exists_compact_neighborhood_relative_restriction_eq_zero n K W p hp hW hpW av hv
  refine ⟨L, hL, hpL, hLW, ?_⟩
  have h := restrict_coefficient_bridge n (show K ∩ L ⊆ K from inter_subset_left) av
  rw [hav, hz, map_zero] at h
  exact h.symm

/-- The same class vanishes at every point of the smaller actual support. -/
theorem point_restriction_zero_of_restriction_zero (n : ℕ)
    {K L : Set X} (hLK : L ⊆ K)
    (a : IntegerHomology.relativeHomology (TopCat.of X) Kᶜ n)
    (ha : restrict n hLK a = 0) (p : X) (hp : p ∈ L) :
    restrict n (singleton_subset_iff.mpr (hLK hp)) a = 0 := by
  have h := ConcreteCategory.congr_hom
    (restrict_comp n hLK (singleton_subset_iff.mpr hp)) a
  change restrict n (singleton_subset_iff.mpr hp) (restrict n hLK a) = _ at h
  rw [ha, map_zero] at h
  exact h.symm

end RauzyN4.R148RelativeLocalSupport
