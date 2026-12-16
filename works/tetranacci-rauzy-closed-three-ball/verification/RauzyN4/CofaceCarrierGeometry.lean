import RauzyN4.OriginalContinuousGraphDisks

/-! Actual placed original parents and full positive coface carriers.
Complete joint intersections retain all coloured slots. Full child expansion
retains every original child, not just children through a selected witness. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.Cofaces
open Data OccurrenceData ParentData
set_option maxHeartbeats 3000000

abbrev Cell := ParentId × Z4
abbrev Cells := List Cell

def placed (c : Cell) : Set R4 := vectorTranslate (proj c.2) '' Parents.K c.1

def fullFamily (L : Cells) : Family := L.flatMap (fun c => translated c.2 (config (parentId c.1)))
def carrier (L : Cells) : Set R4 := ⋃ c ∈ L,placed c
def joint (L : Cells) : Set R4 := {x | x ∈ stablePlane ∧ ∀ c ∈ L,x ∈ placed c}

theorem placed_mem (c : Cell) (x : R4) : x ∈ placed c ↔ x-proj c.2 ∈ Parents.K c.1 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change proj c.2+y-proj c.2 ∈ Parents.K c.1
    simpa using hy
  · intro hx
    exact ⟨x-proj c.2,hx,by change proj c.2+(x-proj c.2)=x; abel⟩

theorem placed_as_family (c : Cell) : placed c=realize (translated c.2 (config (parentId c.1))) :=
  (realize_translated c.2 _).symm

theorem joint_eq_family (L : Cells) : joint L=realize (fullFamily L) := by
  ext x
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro q hq
    obtain ⟨c,hc,hq⟩ := List.mem_flatMap.mp hq
    have hh := h c hc
    rw [placed_as_family] at hh
    exact hh.2 q hq
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro c hc
    rw [placed_as_family]
    exact ⟨hp,fun q hq => h q (List.mem_flatMap.mpr ⟨c,hc,hq⟩)⟩

theorem joint_normalization {L : Cells} {s : StateId} {b : Z4}
    (h : SamePlacements (fullFamily L) (translated b (config s))) :
    joint L=vectorTranslate (proj b) '' contact s := by
  rw [joint_eq_family,realize_same h,realize_translated]
  rfl

theorem joint_exact {L : Cells} {s : StateId}
    (h : SamePlacements (fullFamily L) (config s)) : joint L=contact s := by
  rw [joint_eq_family,realize_same h]
  rfl

theorem placed_compact (c : Cell) : IsCompact (placed c) :=
  (Parents.K_compact c.1).image (continuous_const.add continuous_id)

theorem placed_plane (c : Cell) : placed c ⊆ stablePlane := by
  rintro x ⟨y,hy,rfl⟩
  change total (proj c.2+y)=0
  rw [total_add,proj,total_P,Parents.K_plane c.1 hy,add_zero]

theorem placed_pathConnected (c : Cell) : IsPathConnected (placed c) :=
  (Parents.original_parents_pathConnected c.1).image (continuous_const.add continuous_id)

theorem carrier_compact (L : Cells) : IsCompact (carrier L) := by
  have he : carrier L=⋃ c : {c : Cell // c ∈ L},placed c.val := by ext x; simp [carrier]
  rw [he]
  exact isCompact_iUnion (fun c => placed_compact c.val)

def sameCells (A B : Cells) : Prop := A.toFinset=B.toFinset
instance (A B : Cells) : Decidable (sameCells A B) := by unfold sameCells; infer_instance

theorem carrier_same {A B : Cells} (h : sameCells A B) : carrier A=carrier B := by
  have hm (c : Cell) : c ∈ A ↔ c ∈ B := by
    simpa only [List.mem_toFinset] using Iff.of_eq (congrArg (fun S : Finset Cell => c ∈ S) h)
  ext x
  simp only [carrier,mem_iUnion,hm]

def child (c : Cell) (j : Fin 5) : Cell :=
  (childParent c.1 j,carryNext c.2 false false+rowShift (childRow c.1 j))
def children (L : Cells) : Cells := L.flatMap (fun c => (List.finRange 5).map (child c))

theorem child_value (c : Cell) (j : Fin 5) (x : R4) :
    H (proj (child c j).2+x)=proj c.2+branchAffine (Parents.label c.1 j) x := by
  have hn : H (proj (carryNext c.2 false false))=proj c.2 := by
    simpa only [proj,Bool.false_eq_true,ite_false,sub_self,zero_smul,add_zero] using carryNext_projection c.2 false false
  change H (proj (carryNext c.2 false false+rowShift (childRow c.1 j))+x)=_
  rw [proj_add,H_add,H_add,hn]
  unfold Parents.label branchAffine
  rw [proj_integerM]
  abel

theorem placed_children (c : Cell) : placed c=⋃ j : Fin 5,H '' placed (child c j) := by
  ext x
  constructor
  · rintro ⟨y,hy,hxy⟩
    rw [Parents.K_equation] at hy
    obtain ⟨j,z,hz,hyz⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨j,proj (child c j).2+z,⟨z,hz,rfl⟩,?_⟩
    rw [child_value,hyz]
    exact hxy
  · intro hx
    obtain ⟨j,y,⟨z,hz,hzy⟩,hyx⟩ := mem_iUnion.mp hx
    refine ⟨branchAffine (Parents.label c.1 j) z,?_,?_⟩
    · rw [Parents.K_equation]
      exact mem_iUnion.mpr ⟨j,z,hz,rfl⟩
    · change proj c.2+branchAffine (Parents.label c.1 j) z=x
      change proj (child c j).2+z=y at hzy
      rw [← child_value,hzy,hyx]

/-- Exact complete carrier equality for every placed parent family. -/
theorem complete_children (L : Cells) : carrier L=H '' carrier (children L) := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hx
    rw [placed_children] at hx
    obtain ⟨j,y,hy,hxy⟩ := mem_iUnion.mp hx
    refine ⟨y,mem_iUnion₂.mpr ⟨child c j,?_,hy⟩,hxy⟩
    exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨d,hd,hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨c,hc,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    apply mem_iUnion₂.mpr
    refine ⟨c,hc,?_⟩
    rw [placed_children]
    exact mem_iUnion.mpr ⟨j,y,hy,hxy⟩

/-- A finite normalization certificate transfers the WHOLE intersection,
not just a witness, and determines exact original nonemptiness. -/
theorem joint_nonempty_iff {L : Cells} {s : StateId}
    (h : SamePlacements (fullFamily L) (config s)) : (joint L).Nonempty ↔ Data.rank s=0 := by
  rw [joint_exact h]
  exact original_common_point_nonempty_iff s

end RauzyN4.Coloured.Common.Cofaces
