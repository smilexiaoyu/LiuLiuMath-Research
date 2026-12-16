import RauzyN4.ColouredArcData
import RauzyN4.VariableZipperRange

/-! The sixty-eight variable-arity curves are bound to COMPLETE original
coloured triple contacts. Finite exits are absorbed only after the endpoint
points have been independently proved to lie in those original contacts. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.ArcGeometry
open Data FiniteData
set_option maxHeartbeats 4000000
abbrev ArcId := ArcData.ArcId

def originalArc (s : ArcId) : Set R4 := contact (ArcData.arcId s)
def point (s : ArcId) (k : Fin 2) : R4 := Kernel.rationalPoint (ArcData.endpoint s k)

@[simp] theorem rationalPoint_combo (l p : Z4) :
    Kernel.rationalPoint ((3:ℤ) • l+integerM p)=branchAffine l (Kernel.rationalPoint p) :=
  rationalPoint_affine rfl

def zipperData : VariableZipper.Data ArcId where
  lastIndex := ArcData.lastIndex
  target := ArcData.target
  label := ArcData.label
  reverse := ArcData.reverse
  point := point
  point_plane := fun s k => Kernel.rationalPoint_plane _
  first s := by
    have h := rationalPoint_affine (ArcData.first_checked s)
    simpa only [point,ArcData.slotEnd,sub_zero] using h.symm
  last s := by
    have h := rationalPoint_affine (ArcData.last_checked s)
    simpa only [point,ArcData.slotEnd,sub_self] using h.symm
  seam s j := by
    have h := congrArg Kernel.rationalPoint (ArcData.seams_checked s j)
    simp only [rationalPoint_combo] at h
    simpa only [point,ArcData.slotEnd,sub_self,sub_zero] using h

def branchSet (s : ArcId) (j : Fin 3) : Set R4 :=
  branchAffine (ArcData.label s j) '' originalArc (ArcData.target s j)

theorem branchSet_as_row (s : ArcId) (j : Fin 3) :
    branchSet s j=stepMap (ArcData.arcRow s j) '' contact (rowTarget (ArcData.arcRow s j)) := by
  rw [ArcData.targets_checked]
  rfl

theorem branchSet_subset (s : ArcId) (j : Fin 3) (hj : j.val ≤ (ArcData.lastIndex s).val) :
    branchSet s j ⊆ originalArc s := by
  intro x hx
  change x ∈ contact (ArcData.arcId s)
  rw [contact_graph]
  exact mem_iUnion₂.mpr ⟨ArcData.arcRow s j,ArcData.edges_checked s j hj,(branchSet_as_row s j) ▸ hx⟩

/-- First only inclusion is proved. This avoids assuming that a finite
exit point is on an arc before that arc's range has been constructed. -/
theorem curve_mem_original (s : ArcId) (t : ReversingZipper.Interval) :
    VariableZipper.curve zipperData s t ∈ originalArc s := by
  let Step (s t : ArcId) (l : Z4) : Prop := ∃ j : Fin 3,
    j.val ≤ (ArcData.lastIndex s).val ∧ t=ArcData.target s j ∧ l=ArcData.label s j
  have hcover : ∀ s,∀ x ∈ range (VariableZipper.curve zipperData s),∃ t l,Step s t l ∧
      x ∈ branchAffine l '' range (VariableZipper.curve zipperData t) := by
    intro s x hx
    rw [VariableZipper.range_graph] at hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨ArcData.target s j,ArcData.label s j,⟨j,hj,rfl,rfl⟩,hx⟩
  have hpost : ∀ s t l,Step s t l → branchAffine l '' originalArc t ⊆ originalArc s := by
    rintro s t l ⟨j,hj,rfl,rfl⟩
    exact branchSet_subset s j hj
  have hin := graph_directed_compact_inclusion
    (fun s => range (VariableZipper.curve zipperData s)) originalArc Step
    (fun s => isCompact_range (VariableZipper.curve zipperData s).continuous)
    (fun s x hx => by obtain ⟨t,rfl⟩ := hx; exact VariableZipper.curve_plane zipperData s t)
    (fun s => (contact_compact (ArcData.arcId s)).isClosed)
    (fun s => (original_common_point_nonempty_iff _).mpr (ArcData.live_checked s))
    (fun s => contact_plane (ArcData.arcId s)) hcover hpost s
  exact hin (mem_range_self t)

theorem point_mem_original (s : ArcId) (k : Fin 2) : point s k ∈ originalArc s := by
  have h := curve_mem_original s (VariableZipper.endParam k)
  rw [VariableZipper.curve_endpoint] at h
  exact h

/-- All finite child exits are retained by exact point membership. -/
theorem originalArc_equation (s : ArcId) :
    originalArc s=⋃ j : Fin 3,⋃ (_ : j.val ≤ (ArcData.lastIndex s).val),branchSet s j := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [originalArc,contact_graph] at hx
    obtain ⟨e,he,y,hy,hxy⟩ := mem_iUnion₂.mp hx
    have hr := (original_common_point_nonempty_iff _).mp ⟨y,hy⟩
    rcases ArcData.exits_checked s e he hr with ⟨j,hj,hje⟩|⟨hfin,hexit⟩
    · apply mem_iUnion₂.mpr
      refine ⟨j,hj,?_⟩
      rw [branchSet_as_row,hje]
      exact ⟨y,hy,hxy⟩
    · obtain ⟨p,hp,hpy⟩ := (finite_contact_membership hfin y).mp hy
      obtain ⟨j,k,hj,hnum⟩ := hexit p hp
      have heq := congrArg Kernel.rationalPoint hnum
      simp only [rationalPoint_combo] at heq
      apply mem_iUnion₂.mpr
      refine ⟨j,hj,point (ArcData.target s j) k,point_mem_original _ _,?_⟩
      change branchAffine (ArcData.label s j) (Kernel.rationalPoint (ArcData.endpoint (ArcData.target s j) k))=x
      rw [← heq,hpy]
      exact hxy
  · intro x hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    exact branchSet_subset s j hj hx

def carrierData : VariableZipper.CarrierData zipperData where
  carrier := originalArc
  compact := fun s => contact_compact _
  nonempty := fun s => (original_common_point_nonempty_iff _).mpr (ArcData.live_checked s)
  plane := fun s => contact_plane _
  equation := originalArc_equation

theorem curve_range (s : ArcId) : range (VariableZipper.curve zipperData s)=originalArc s :=
  carrierData.curve_range zipperData s

end RauzyN4.Coloured.Common.ArcGeometry
