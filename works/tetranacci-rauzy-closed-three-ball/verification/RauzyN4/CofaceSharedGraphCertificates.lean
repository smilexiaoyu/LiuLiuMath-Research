import RauzyN4.CofaceSharedKeyGeometry

/-! A certificate classifies the ENTIRE shared-key graph: an isolated vertex
or one complete original edge. This is not a classifier of all additional
geometric intersections between two member images. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.Cofaces.Shared
open Data OccurrenceData FillingData FillingChecks
set_option maxHeartbeats 4000000

inductive Shape where
  | point (q : Z4)
  | edge (k : Key)
  deriving DecidableEq

def Shape.vertices : Shape → Finset Z4
  | .point q => {q}
  | .edge k => {keyEnd k 0,keyEnd k 1}
def Shape.edges : Shape → Finset Key
  | .point _ => ∅
  | .edge k => {k}

def Shape.check (S : Shape) (a b : Cell) : Prop :=
  vertexKeys a ∩ vertexKeys b=S.vertices ∧ edgeKeys a ∩ edgeKeys b=S.edges
instance (S : Shape) (a b : Cell) : Decidable (S.check a b) := by unfold Shape.check; infer_instance

def Shape.space : Shape → Set R4
  | .point q => {Kernel.rationalPoint q}
  | .edge k => range (keyValue k)

theorem Shape.trace_eq {S : Shape} {a b : Cell} (h : S.check a b) : trace a b=S.space := by
  unfold trace
  rw [h.1,h.2]
  cases S with
  | point q => simp [Shape.vertices,Shape.edges,Shape.space]
  | edge k =>
    ext x
    simp only [Shape.vertices,Shape.edges,Shape.space,Finset.mem_singleton,Finset.mem_insert,
      Finset.mem_coe,mem_union,mem_image,mem_iUnion,mem_range]
    constructor
    · rintro (⟨q,(rfl|rfl),rfl⟩|⟨j,rfl,t,rfl⟩)
      · exact ⟨VariableZipper.endParam 0,keyValue_endpoint k 0⟩
      · exact ⟨VariableZipper.endParam 1,keyValue_endpoint k 1⟩
      · exact ⟨t,rfl⟩
    · rintro ⟨t,rfl⟩
      exact Or.inr ⟨k,rfl,t,rfl⟩

theorem Shape.pathConnected (S : Shape) : IsPathConnected S.space := by
  cases S with
  | point q =>
    change IsPathConnected {Kernel.rationalPoint q}
    exact isPathConnected_singleton _
  | edge k =>
    refine ⟨keyValue k 0,⟨0,rfl⟩,?_⟩
    rintro _ ⟨t,rfl⟩
    exact ⟨(LoopSubdivision.intervalPath 0 t).map (keyValue_continuous k),fun u => ⟨_,rfl⟩⟩

theorem Shape.trace_pathConnected {S : Shape} {a b : Cell} (h : S.check a b) :
    IsPathConnected (trace a b) := by rw [S.trace_eq h]; exact S.pathConnected

def move (z : Z4) (c : Cell) : Cell := (c.1,z+c.2)
def moveKey (z : Z4) (k : Key) : Key := (k.1,z+k.2)
def moveNum (z : Z4) (q : Z4) : Z4 := (3:ℤ) • z+q

theorem moveKey_injective (z : Z4) : Function.Injective (moveKey z) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  exact Prod.ext h0 (add_left_cancel h1)

theorem vertexKeys_move (z : Z4) (c : Cell) :
    vertexKeys (move z c)=(vertexKeys c).image (moveNum z) := by
  rw [vertexKeys,vertexKeys,Finset.image_image]
  congr 1
  funext v
  change (3:ℤ) • (z+c.2)+vertexNum (library c.1) v=(3:ℤ) • z+((3:ℤ) • c.2+vertexNum (library c.1) v)
  rw [smul_add,add_assoc]

theorem edgeKeys_move (z : Z4) (c : Cell) : edgeKeys (move z c)=(edgeKeys c).image (moveKey z) := by
  rw [edgeKeys,edgeKeys,Finset.image_image]
  congr 1
  funext e
  apply Prod.ext
  · rfl
  change (z+c.2)+_ =z+(c.2+_)
  exact add_assoc _ _ _

theorem trace_move (z : Z4) (a b : Cell) :
    trace (move z a) (move z b)=vectorTranslate (proj z) '' trace a b := by
  have hn : Function.Injective (moveNum z) := fun _ _ h => add_left_cancel h
  unfold trace
  rw [vertexKeys_move,vertexKeys_move,edgeKeys_move,edgeKeys_move,
    ← Finset.image_inter _ _ hn,← Finset.image_inter _ _ (moveKey_injective z)]
  ext x
  constructor
  · rintro (⟨q,hq,rfl⟩|hx)
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
      refine ⟨Kernel.rationalPoint v,Or.inl ⟨v,hv,rfl⟩,?_⟩
      exact (Occurrences.rationalPoint_translate z v).symm
    · obtain ⟨k,hk,t,rfl⟩ := mem_iUnion₂.mp hx
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hk
      refine ⟨keyValue e t,Or.inr (mem_iUnion₂.mpr ⟨e,he,t,rfl⟩),?_⟩
      change proj z+(proj e.2+FillingGeometry.arcValue e.1 t)=proj (z+e.2)+_
      simp only [proj_add,add_assoc,moveKey]
  · rintro ⟨y,(⟨v,hv,rfl⟩|hy),rfl⟩
    · left
      refine ⟨moveNum z v,Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
      exact Occurrences.rationalPoint_translate z v
    · right
      obtain ⟨e,he,t,rfl⟩ := mem_iUnion₂.mp hy
      refine mem_iUnion₂.mpr ⟨moveKey z e,Finset.mem_image.mpr ⟨e,he,rfl⟩,t,?_⟩
      change proj (z+e.2)+_=proj z+(proj e.2+_)
      simp only [proj_add,add_assoc,moveKey]

theorem trace_symm (a b : Cell) : trace a b=trace b a := by unfold trace; rw [Finset.inter_comm (vertexKeys a),Finset.inter_comm (edgeKeys a)]

structure PairCase where
  leftParent : ParentId
  rightParent : ParentId
  offset : Z4
  shape : Shape
  checked : shape.check (leftParent,0) (rightParent,offset)

def PairCase.Matches (C : PairCase) (a b : Cell) : Prop :=
  a.1=C.leftParent ∧ b.1=C.rightParent ∧ b.2-a.2=C.offset
instance (C : PairCase) (a b : Cell) : Decidable (C.Matches a b) := by unfold PairCase.Matches; infer_instance

theorem PairCase.common_trace_pathConnected (C : PairCase) (a b : Cell) (h : C.Matches a b) :
    IsPathConnected (trace a b) := by
  have he : move a.2 (C.leftParent,0)=a := by apply Prod.ext h.1.symm; simp [move]
  have hf : move a.2 (C.rightParent,C.offset)=b := by
    apply Prod.ext h.2.1.symm
    change a.2+C.offset=b.2
    rw [← h.2.2]
    abel
  rw [← he,← hf,trace_move]
  exact (Shape.trace_pathConnected C.checked).image (continuous_const.add continuous_id)

end RauzyN4.Coloured.Common.Cofaces.Shared
