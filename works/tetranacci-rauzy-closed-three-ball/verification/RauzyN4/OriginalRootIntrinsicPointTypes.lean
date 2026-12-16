import RauzyN4.IntrinsicRootCircles

/-! Exact intrinsic point types of every unchanged original root.
The relative interior is defined in the already constructed full original
boundary; the relative perimeter is the actual four-arc third-tile seam. -/
noncomputable section
open Set Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

def rootIntrinsicInterior (r : Fin 12) : Set (rootContact r) :=
  {x | (rootBoundaryFaceHomeomorph r x).val ∈ interior (boundaryFace r)}

def rootIntrinsicPerimeter (r : Fin 12) : Set (rootContact r) :=
  {x | (x : R4) ∈ rootPerimeter r}

@[simp] theorem mem_rootIntrinsicPerimeter (r : Fin 12) (x : rootContact r) :
    x ∈ rootIntrinsicPerimeter r ↔ (x : R4) ∈ rootPerimeter r := Iff.rfl

theorem root_intrinsic_frontier_iff (r : Fin 12) (x : rootContact r) :
    (rootBoundaryFaceHomeomorph r x).val ∈ frontier (boundaryFace r) ↔
      x ∈ rootIntrinsicPerimeter r := by
  have h := boundaryFace_frontier_iff r (rootBoundaryFaceHomeomorph r x).val
  have he : boundaryVal (rootBoundaryFaceHomeomorph r x).val = (x : R4) := rfl
  rw [he] at h
  exact h

theorem root_intrinsic_interior_iff_not_perimeter (r : Fin 12) (x : rootContact r) :
    x ∈ rootIntrinsicInterior r ↔ x ∉ rootIntrinsicPerimeter r := by
  change (rootBoundaryFaceHomeomorph r x).val ∈ interior (boundaryFace r) ↔ _
  rw [← root_intrinsic_frontier_iff r x]
  rw [frontier,(boundaryFace_isClosed r).closure_eq]
  simp only [mem_sdiff]
  have hy : (rootBoundaryFaceHomeomorph r x).val ∈ boundaryFace r :=
    (rootBoundaryFaceHomeomorph r x).property
  tauto

theorem root_perimeter_iff_exists_third_tile (r : Fin 12) (x : rootContact r) :
    x ∈ rootIntrinsicPerimeter r ↔
      ∃ q : Z4, IsA3 q ∧ q ≠ 0 ∧ q ≠ rootAt r ∧ (x : R4) ∈ translatedTile q := by
  rw [rootIntrinsicPerimeter,← fullRootSeam_eq_perimeter]
  change (x : R4) ∈ fullRootSeam r ↔ _
  simp only [fullRootSeam,mem_setOf_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨x.property.1,x.property.2,h⟩⟩

theorem root_intrinsic_interior_iff_no_third_tile (r : Fin 12) (x : rootContact r) :
    x ∈ rootIntrinsicInterior r ↔
      ∀ q : Z4, IsA3 q → q ≠ 0 → q ≠ rootAt r → (x : R4) ∉ translatedTile q := by
  rw [root_intrinsic_interior_iff_not_perimeter,root_perimeter_iff_exists_third_tile]
  constructor
  · intro h q hq hq0 hqr hxq
    exact h ⟨q,hq,hq0,hqr,hxq⟩
  · intro h hex
    obtain ⟨q,hq,hq0,hqr,hxq⟩ := hex
    exact h q hq hq0 hqr hxq

theorem root_intrinsic_partition (r : Fin 12) :
    rootIntrinsicInterior r ∪ rootIntrinsicPerimeter r = univ := by
  ext x
  simp only [mem_union,mem_univ,iff_true]
  by_cases h : x ∈ rootIntrinsicPerimeter r
  · exact Or.inr h
  · exact Or.inl ((root_intrinsic_interior_iff_not_perimeter r x).mpr h)

theorem root_intrinsic_disjoint (r : Fin 12) :
    Disjoint (rootIntrinsicInterior r) (rootIntrinsicPerimeter r) := by
  rw [Set.disjoint_left]
  intro x hi hp
  exact (root_intrinsic_interior_iff_not_perimeter r x).mp hi hp

end RauzyN4
