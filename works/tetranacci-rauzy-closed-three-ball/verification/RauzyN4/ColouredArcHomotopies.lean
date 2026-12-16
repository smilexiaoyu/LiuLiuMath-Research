import RauzyN4.ColouredArcOccurrences

/-! Original-value endpoint-fixed homotopies on every proved arc occurrence.
This permits replacing an arc parameterization by a finite subdivision with
the same endpoints without leaving that actual arc or its original parent. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Occurrences
open OccurrenceData
set_option maxHeartbeats 4000000

theorem actual_contractible (o : OccurrenceId) : ContractibleSpace (actual o) := by
  letI : ContractibleSpace (Set.Icc (0:ℝ) 1) :=
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  exact (actualHomeomorph o).symm.contractibleSpace

/-- Both paths are arbitrary continuous paths in the SAME complete arc. -/
theorem occurrence_paths_homotopic (o : OccurrenceId) {x y : actual o} (p q : Path x y) : p.Homotopic q := by
  letI := actual_contractible o
  exact SimplyConnectedSpace.paths_homotopic p q

def parentInclusion (o : OccurrenceId) : C(actual o,contact (parentId (parent o))) :=
  ⟨fun x => ⟨x.val,actual_subset_parent o x.property⟩,continuous_subtype_val.subtype_mk _⟩

/-- Endpoint-fixed homotopy already lives in the declared original parent.
This is not a merely ambient-R4 homotopy. -/
theorem occurrence_paths_homotopic_in_parent (o : OccurrenceId) {x y : actual o} (p q : Path x y) :
    (p.map (parentInclusion o).continuous).Homotopic (q.map (parentInclusion o).continuous) :=
  (occurrence_paths_homotopic o p q).map (parentInclusion o)

/-- The two ambient paths are returned with a genuine homotopy whose every
point is still in the exact arc and therefore the same complete parent. -/
theorem occurrence_ambient_homotopy (o : OccurrenceId) {x y : R4} (hx : x ∈ actual o) (hy : y ∈ actual o)
    (p q : Path x y) (hp : ∀ t,p t ∈ actual o) (hq : ∀ t,q t ∈ actual o) :
    ∃ H : p.Homotopy q,∀ t u,H (t,u) ∈ actual o ∧ H (t,u) ∈ contact (parentId (parent o)) := by
  let p' : Path (⟨x,hx⟩ : actual o) ⟨y,hy⟩ := {
    toFun := fun t => ⟨p t,hp t⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  let q' : Path (⟨x,hx⟩ : actual o) ⟨y,hy⟩ := {
    toFun := fun t => ⟨q t,hq t⟩
    continuous_toFun := q.continuous.subtype_mk _
    source' := Subtype.ext q.source
    target' := Subtype.ext q.target }
  obtain ⟨H⟩ := occurrence_paths_homotopic o p' q'
  let val : C(actual o,R4) := ⟨Subtype.val,continuous_subtype_val⟩
  have heP : p'.map val.continuous=p := by ext t; rfl
  have heQ : q'.map val.continuous=q := by ext t; rfl
  refine ⟨(H.map val).cast heP heQ,?_⟩
  intro t u
  exact ⟨(H (t,u)).property,actual_subset_parent o (H (t,u)).property⟩

end RauzyN4.Coloured.Common.Occurrences
