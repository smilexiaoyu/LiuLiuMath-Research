import RauzyN4.CanonicalRimFoundation

/-! Literal benchmark gluing relations, without classification or pi1 assumptions. -/
noncomputable section
open Set Topology
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.CanonicalRimStandard
open CanonicalRim
set_option autoImplicit false
set_option Elab.async false

theorem orientable_boundaryOnly (p n : ℕ) : BoundaryOnly (OrientableRel p n) := by
  intro x y h
  cases h <;> constructor <;> exact Circle.norm_coe _

theorem nonorientable_boundaryOnly (p n : ℕ) : BoundaryOnly (NonOrientableRel p n) := by
  intro x y h
  cases h <;> constructor <;> exact Circle.norm_coe _

abbrev OrientableRim (p n : ℕ) := ↥(rim (OrientableRel p n) (orientable_boundaryOnly p n))
abbrev NonorientableRim (p n : ℕ) := ↥(rim (NonOrientableRel p n) (nonorientable_boundaryOnly p n))

theorem orientable_center_is_original_zero (p n : ℕ) :
    center (OrientableRel p n) = Quot.mk (OrientableRel p n) (⟨0,by simp⟩ : Disk) := rfl
theorem nonorientable_center_is_original_zero (p n : ℕ) :
    center (NonOrientableRel p n) = Quot.mk (NonOrientableRel p n) (⟨0,by simp⟩ : Disk) := rfl

end RauzyN4.CanonicalRimStandard
