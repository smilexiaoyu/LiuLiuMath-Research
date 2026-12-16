import RauzyN4.ColouredArcOccurrenceData

/-! The actual 204 original affine arc occurrences, each with its own parent
carrier. Equal physical sets with different parents are not silently merged. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Occurrences
open Data OccurrenceData
set_option maxHeartbeats 4000000

def actual (o : OccurrenceId) : Set R4 :=
  vectorTranslate (proj (shift o)) '' ArcGeometry.originalArc (arc o)

def actualAsFamily (o : OccurrenceId) : Set R4 := realize (translated (shift o) (config (ArcData.arcId (arc o))))

theorem actual_family (o : OccurrenceId) : actualAsFamily o=actual o := realize_translated _ _

theorem actual_subset_parent (o : OccurrenceId) : actual o ⊆ contact (parentId (parent o)) := by
  intro x hx
  rw [← actual_family] at hx
  refine ⟨hx.1,?_⟩
  intro p hp
  exact hx.2 p (contains_parent o p hp)

def actualHomeomorph (o : OccurrenceId) : ReversingZipper.Interval ≃ₜ actual o :=
  (ArcGeometry.originalArcHomeomorph (arc o)).trans
    ((vectorTranslate (proj (shift o))).image (ArcGeometry.originalArc (arc o)))

def endpoint (o : OccurrenceId) (k : Fin 2) : R4 :=
  Kernel.rationalPoint ((3:ℤ) • shift o+ArcData.endpoint (arc o) k)

theorem rationalPoint_translate (q p : Z4) :
    Kernel.rationalPoint ((3:ℤ) • q+p)=proj q+Kernel.rationalPoint p := by
  unfold Kernel.rationalPoint
  rw [proj_add,Kernel.proj_zsmul,smul_add,smul_smul]
  norm_num [Kernel.witnessDenominator]

theorem actualHomeomorph_endpoint (o : OccurrenceId) (k : Fin 2) :
    (actualHomeomorph o (VariableZipper.endParam k):R4)=endpoint o k := by
  change proj (shift o)+(ArcGeometry.originalArcHomeomorph (arc o) (VariableZipper.endParam k):R4)=_
  rw [ArcGeometry.originalArcHomeomorph_endpoints,endpoint,rationalPoint_translate]
  rfl

theorem endpoint_distinct (o : OccurrenceId) : endpoint o 0 ≠ endpoint o 1 := by
  intro h
  have hn := certified_rationalPoint_injective h
  have he : ArcData.endpoint (arc o) 0=ArcData.endpoint (arc o) 1 := add_left_cancel hn
  exact ArcData.end_ne_checked (arc o) he

def actualPath (o : OccurrenceId) : Path (endpoint o 0) (endpoint o 1) where
  toFun t := (actualHomeomorph o t:R4)
  continuous_toFun := continuous_subtype_val.comp (actualHomeomorph o).continuous
  source' := actualHomeomorph_endpoint o 0
  target' := actualHomeomorph_endpoint o 1

theorem actualPath_in_parent (o : OccurrenceId) (t : unitInterval) :
    actualPath o t ∈ contact (parentId (parent o)) :=
  actual_subset_parent o (actualHomeomorph o t).property

/-- Exact continuous affine transport under any further original prefix.
This statement carries its actual parent set, rather than a parent label. -/
theorem transported_arc (o : OccurrenceId) (F : R4 ≃ₜ R4) :
    Nonempty (Set.Icc (0:ℝ) 1 ≃ₜ F '' actual o) ∧
    F '' actual o ⊆ F '' contact (parentId (parent o)) :=
  ⟨⟨(actualHomeomorph o).trans (F.image (actual o))⟩,image_mono (actual_subset_parent o)⟩

end RauzyN4.Coloured.Common.Occurrences
