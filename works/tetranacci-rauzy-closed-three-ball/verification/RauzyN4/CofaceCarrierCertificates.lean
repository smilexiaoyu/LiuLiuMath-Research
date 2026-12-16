import RauzyN4.CofaceCarrierGeometry

/-! Checkable coface rows are interpreted as exact ORIGINAL intersections and
unions. The carrier is path connected through an actual common point. Child
completeness is an equality of complete sets, not a selected-point expansion. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.Cofaces
open Data OccurrenceData ParentData
set_option maxHeartbeats 3000000

structure Row where
  members : Cells
  common : StateId
  expanded : Cells
  nonempty : members ≠ []
  normalization : SamePlacements (fullFamily members) (config common)
  live : Data.rank common=0
  expansion : sameCells expanded (children members)

namespace Row
variable (R : Row)

theorem full_joint : joint R.members=contact R.common := joint_exact R.normalization

theorem actual_common_point : contactPoint R.common ∈ joint R.members := by
  rw [R.full_joint]
  exact contactPoint_mem R.common R.live

theorem joint_nonempty : (joint R.members).Nonempty := ⟨_,R.actual_common_point⟩

theorem every_member_contains_common (c : Cell) (hc : c ∈ R.members) :
    contactPoint R.common ∈ placed c := R.actual_common_point.2 c hc

theorem common_in_carrier : contactPoint R.common ∈ carrier R.members := by
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil R.members R.nonempty
  exact mem_iUnion₂.mpr ⟨c,hc,R.every_member_contains_common c hc⟩

theorem original_carrier_pathConnected : IsPathConnected (carrier R.members) := by
  refine ⟨contactPoint R.common,R.common_in_carrier,?_⟩
  intro x hx
  obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hx
  exact ((placed_pathConnected c).joinedIn _ (R.every_member_contains_common c hc) x hx).mono
    (fun y hy => mem_iUnion₂.mpr ⟨c,hc,hy⟩)

theorem original_carrier_compact : IsCompact (carrier R.members) := carrier_compact _

/-- Every one of the listed children is included, and their ENTIRE union is
exactly the parent carrier after the one-step linear scale change. -/
theorem original_complete_expansion : carrier R.members=H '' carrier R.expanded := by
  rw [complete_children,carrier_same R.expansion]

theorem every_child_in_original_carrier (c : Cell) (hc : c ∈ R.expanded) :
    H '' placed c ⊆ carrier R.members := by
  rintro x ⟨y,hy,hxy⟩
  rw [R.original_complete_expansion]
  exact ⟨y,mem_iUnion₂.mpr ⟨c,hc,hy⟩,hxy⟩

/-- No closure, finite point set, or compactification replaces the carrier
when a whole legal affine prefix is applied. -/
theorem prefixed_complete_expansion (F : R4 → R4) :
    F '' carrier R.members=(F ∘ H) '' carrier R.expanded := by
  rw [R.original_complete_expansion,image_image]
  rfl

end Row
end RauzyN4.Coloured.Common.Cofaces
