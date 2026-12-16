import RauzyN4.OriginalColouredParentNoCut
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ConnectedZeroHomology

/-! Actual punctured-member H0 and the actual interface inclusion maps for
the ten parent types with proved no-cut geometry. H1 of the punctured member
is deliberately not inferred. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common Coloured.Common.Cofaces
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

/-- The literal table contains 236 occurrences, 198 covered by this stage.
The remaining parent types are explicitly retained as obligations. -/
theorem noCut_member_occurrence_counts :
    (plans.flatMap Plan.ordered).length = 236 ∧
    ((plans.flatMap Plan.ordered).filter
      (fun c => decide (c.1 ∈ Parents.noCutMemberParents))).length = 198 := by
  decide +kernel

theorem member_parent_remaining_cases (D : Plan) (hD : D ∈ plans) (a : Index D) :
    (D.cell a).1 ∈ Parents.noCutMemberParents ∨
      (D.cell a).1 = 32 ∨ (D.cell a).1 = 36 ∨ (D.cell a).1 = 37 := by
  have hp := ordered_member_parents D hD a
  have hall : ∀ p ∈ memberParents, p ∈ Parents.noCutMemberParents ∨
      p = 32 ∨ p = 36 ∨ p = 37 := by decide +kernel
  exact hall _ hp

variable (D : Plan) (hD : D ∈ plans) (a : Index D)

include hD in
theorem Plan.member_puncture_connected
    (hp : (D.cell a).1 ∈ Parents.noCutMemberParents) :
    _root_.IsConnected ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))) := by
  have hc : _root_.IsConnected (placed (D.cell a) \ {D.marker}) :=
    Noncut.image_puncture_connected (Parents.original_parents_connected _)
      (Parents.ten_member_parents_no_cut _ hp)
      (vectorTranslate (proj (D.cell a).2)).continuous
      (vectorTranslate (proj (D.cell a).2)).injective.injOn D.marker
  have he : Subtype.val '' ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))) =
      placed (D.cell a) \ {D.marker} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,fun h => hz (Subtype.ext h)⟩
    · rintro ⟨hy,hne⟩
      exact ⟨⟨y,hy⟩,fun h => hne (congrArg Subtype.val h),rfl⟩
  constructor
  · obtain ⟨y,hy,hne⟩ := hc.nonempty
    exact ⟨⟨y,hy⟩,fun h => hne (congrArg Subtype.val h)⟩
  · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [he]
    exact hc.isPreconnected

include hD in
theorem Plan.member_puncture_pathConnectedSpace
    (hp : (D.cell a).1 ∈ Parents.noCutMemberParents) :
    PathConnectedSpace ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))) := by
  let := Parents.original_parents_locallyPathConnected (D.cell a).1
  let e := (vectorTranslate (proj (D.cell a).2)).image (Parents.K (D.cell a).1)
  let : LocallyPathConnectedSpace (placed (D.cell a)) :=
    e.isQuotientMap.locallyPathConnectedSpace
  have hopen : IsOpen ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))) :=
    isClosed_singleton.isOpen_compl
  exact isPathConnected_iff_pathConnectedSpace.mp
    (hopen.isConnected_iff_isPathConnected.mp (D.member_puncture_connected hD a hp))

/-- An integer-module equivalence from the actual augmentation. -/
def Plan.memberPunctureH0Integer
    (hp : (D.cell a).1 ∈ Parents.noCutMemberParents) :
    integralSingularHomology 0 ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))) ≃ₗ[ℤ] ℤ := by
  letI := D.member_puncture_pathConnectedSpace hD a hp
  exact integralSingularHomologyZeroEquiv

variable (b : Index D) (hab : a ≠ b) (ha : D.adjacent a b)

/-- The forward map is the SAME original punctured-interface inclusion. -/
def Plan.puncturedInterfaceH0InclusionEquiv
    (hp : (D.cell a).1 ∈ Parents.noCutMemberParents) :
    integralSingularHomology 0 ↥(D.interface a b \ {D.marker}) ≃ₗ[ℤ]
      integralSingularHomology 0 ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))) := by
  letI := D.member_puncture_pathConnectedSpace hD a hp
  letI := D.interface_puncture_contractible hD a b hab ha
  exact integralSingularHomologyZeroMapEquiv (D.puncturedInterfaceInclusion hD a b)

theorem Plan.puncturedInterfaceH0InclusionEquiv_map
    (hp : (D.cell a).1 ∈ Parents.noCutMemberParents) :
    (D.puncturedInterfaceH0InclusionEquiv hD a b hab ha hp).toLinearMap =
      integralSingularHomologyMap 0 (D.puncturedInterfaceInclusion hD a b) := rfl

include hab ha in
/-- This degree-one map is zero for all original ordered members because
its SOURCE is the proved actual half-open interface. The target H1 need
not be zero. -/
theorem Plan.puncturedInterfaceH1Inclusion_zero :
    integralSingularHomologyMap 1 (D.puncturedInterfaceInclusion hD a b) = 0 := by
  let := D.interface_puncture_contractible hD a b hab ha
  let := integralSingularHomology_subsingleton_of_contractible 1 (by decide)
    ↥(D.interface a b \ {D.marker})
  apply LinearMap.ext
  intro z
  have hz : z = 0 := Subsingleton.elim _ _
  simp only [hz,map_zero]

end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
