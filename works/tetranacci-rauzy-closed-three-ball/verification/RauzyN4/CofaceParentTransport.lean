import RauzyN4.CofaceFaceClassifier

/-! Exact translation/parent transport for arbitrary positive subfamilies.
The induction follows entire children, not the children through one old point.
Finite closure will be supplied by independently checked classifier records. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.Faces
set_option maxHeartbeats 4000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

theorem same_mem {A B : Cells} (h : sameCells A B) (c : Cell) : c ∈ A ↔ c ∈ B := by
  simpa only [List.mem_toFinset] using Iff.of_eq (congrArg (fun s : Finset Cell => c ∈ s) h)

theorem same_shift {A B : Cells} (h : sameCells A B) (b : Z4) :
    sameCells (shiftCells b A) (shiftCells b B) := by
  apply Finset.ext
  intro c
  simp only [List.mem_toFinset,shiftCells,List.mem_map,same_mem h]

theorem shiftCells_add (a b : Z4) (L : Cells) : shiftCells a (shiftCells b L)=shiftCells (a+b) L := by
  simp only [shiftCells,List.map_map,Function.comp_def,add_assoc]

@[simp] theorem shiftCells_zero (L : Cells) : shiftCells 0 L=L := by
  simp [shiftCells]

theorem shiftCells_cancel (b : Z4) (L : Cells) : shiftCells b (shiftCells (-b) L)=L := by
  rw [shiftCells_add,add_neg_cancel,shiftCells_zero]

theorem shift_subset (b : Z4) {A B : Cells} (h : ∀ c ∈ A,c ∈ B) :
    ∀ c ∈ shiftCells b A,c ∈ shiftCells b B := by
  rintro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact List.mem_map.mpr ⟨d,h d hd,rfl⟩

def nextShift (b : Z4) : Z4 := carryNext b false false

theorem nextShift_add (a b : Z4) : nextShift (a+b)=nextShift a+nextShift b := by
  ext i
  fin_cases i <;> simp [nextShift,carryNext,mass,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem child_shift (b : Z4) (c : Cell) (j : Fin 5) :
    child (c.1,b+c.2) j=((child c j).1,nextShift b+(child c j).2) := by
  change (ParentData.childParent c.1 j,nextShift (b+c.2)+Data.rowShift (ParentData.childRow c.1 j))=_
  rw [nextShift_add,add_assoc]
  rfl

theorem children_shift (b : Z4) (L : Cells) :
    children (shiftCells b L)=shiftCells (nextShift b) (children L) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    simp only [shiftCells,List.map_cons,children,List.flatMap_cons] at ih ⊢
    rw [ih]
    simp only [List.map_append,List.map_map,Function.comp_def]
    congr 1
    exact List.map_congr_left (fun j _ => child_shift b c j)

theorem mem_children (L : Cells) (d : Cell) : d ∈ children L ↔ ∃ c ∈ L,∃ j : Fin 5,child c j=d := by
  simp [children,List.mem_flatMap,List.mem_map]

theorem same_children {A B : Cells} (h : sameCells A B) : sameCells (children A) (children B) := by
  apply Finset.ext
  intro d
  simp only [List.mem_toFinset,mem_children,same_mem h]

def parentFamily (L A : Cells) : Cells := L.filter (fun c => decide (∃ j : Fin 5,child c j ∈ A))

theorem parentFamily_subset (L A : Cells) : ∀ c ∈ parentFamily L A,c ∈ L := by
  intro c hc
  exact (List.mem_filter.mp hc).1

theorem subfamily_children_parents (L A : Cells) (hsub : ∀ c ∈ A,c ∈ children L) :
    ∀ c ∈ A,c ∈ children (parentFamily L A) := by
  intro d hd
  obtain ⟨c,hc,j,he⟩ := (mem_children L d).mp (hsub d hd)
  apply (mem_children _ _).mpr
  exact ⟨c,List.mem_filter.mpr ⟨hc,by simpa using (show ∃ j,child c j ∈ A from ⟨j,by rwa [he]⟩)⟩,j,he⟩

theorem parentFamily_nonempty (L A : Cells) (ha : A ≠ []) (hsub : ∀ c ∈ A,c ∈ children L) :
    parentFamily L A ≠ [] := by
  intro hz
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil A ha
  have hm := subfamily_children_parents L A hsub d hd
  rw [hz] at hm
  exact List.not_mem_nil hm

theorem positive_parents (L A : Cells) (hx : (joint A).Nonempty) :
    (joint (parentFamily L A)).Nonempty := by
  obtain ⟨x,hx⟩ := hx
  refine ⟨H x,H_mem_plane x,?_⟩
  intro c hc
  have hm := List.mem_filter.mp hc
  obtain ⟨j,hj⟩ := of_decide_eq_true hm.2
  rw [placed_children]
  exact mem_iUnion.mpr ⟨j,x,hx.2 _ hj,rfl⟩

def Recognized (A : Cells) : Prop := ∃ i : Fin 1220,∃ b : Z4,sameCells A (shiftCells b (Table.row i).members)

/-- One induction step with a fully checked finite child classifier. -/
theorem recognized_children
    (closed : ∀ i : Fin 1220,Classifier (Table.row i).expanded)
    (L : Cells) (hL : ∀ A : Cells,A ≠ [] → (∀ c ∈ A,c ∈ L) → (joint A).Nonempty → Recognized A)
    (A : Cells) (ha : A ≠ []) (hsub : ∀ c ∈ A,c ∈ children L) (hpos : (joint A).Nonempty) :
    Recognized A := by
  let B := parentFamily L A
  obtain ⟨i,b,hB⟩ := hL B (parentFamily_nonempty L A ha hsub) (parentFamily_subset L A) (positive_parents L A hpos)
  have he : sameCells (children B) (shiftCells (nextShift b) (Table.row i).expanded) := by
    have hh := same_children hB
    rw [children_shift] at hh
    exact hh.trans (same_shift (Table.row i).expansion.symm (nextShift b))
  have hA : ∀ c ∈ A,c ∈ shiftCells (nextShift b) (Table.row i).expanded := by
    intro c hc
    exact (same_mem he c).mp (subfamily_children_parents L A hsub c hc)
  let A' := shiftCells (-nextShift b) A
  have hA' : ∀ c ∈ A',c ∈ (Table.row i).expanded := by
    have hh := shift_subset (-nextShift b) hA
    rw [shiftCells_add,neg_add_cancel,shiftCells_zero] at hh
    exact hh
  have hn : A' ≠ [] := by
    intro hz
    have hh := congrArg (shiftCells (nextShift b)) hz
    rw [shiftCells_cancel] at hh
    exact ha hh
  have hp : (joint A').Nonempty := (shifted_joint_nonempty (-nextShift b) A).mpr hpos
  obtain ⟨j,c,hj⟩ := (closed i).subfamily_classified A' hn hA' hp
  refine ⟨j,nextShift b+c,?_⟩
  have hh := same_shift hj (nextShift b)
  change sameCells (shiftCells (nextShift b) (shiftCells (-nextShift b) A))
    (shiftCells (nextShift b) (shiftCells c (Table.row j).members)) at hh
  rwa [shiftCells_cancel,shiftCells_add] at hh

end RauzyN4.Coloured.Common.Cofaces.Faces
