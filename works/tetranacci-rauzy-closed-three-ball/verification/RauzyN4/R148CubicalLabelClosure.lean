import RauzyN4.R148CubicalContactAtlas
import Mathlib.Data.Nat.Bitwise

/-! Geometric meaning of both an open cubical code list and the union of
the closures of its individual relatively open cells. -/

noncomputable section
namespace RauzyN4.R148CubicalLabelClosure
open Set R148CubicalCellSemantics R148CubicalGridMasks R148CubicalContactAtlas
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

noncomputable def unionBits : List ℕ → ℕ
  | [] => 0
  | m::ms => m ||| unionBits ms

private theorem orTrue (a b : Bool) : ((a || b)=true) ↔ a=true ∨ b=true := by cases a <;> cases b <;> decide

theorem unionBits_spec (L : List ℕ) (n : ℕ) :
    (unionBits L).testBit n=true ↔ ∃ m∈L, m.testBit n=true := by
  induction L with
  | nil => simp [unionBits]
  | cons a L ih =>
    rw [unionBits,Nat.testBit_lor,orTrue,ih]
    constructor
    · rintro (h|⟨m,hm,h⟩)
      · exact ⟨a,by simp,h⟩
      · exact ⟨m,List.mem_cons_of_mem _ hm,h⟩
    · rintro ⟨m,hm,h⟩
      rcases List.mem_cons.mp hm with rfl|hm
      · exact Or.inl h
      · exact Or.inr ⟨m,hm,h⟩

def encodePoints (L : List Z4) : ℕ := unionBits (L.map fun d => 2^cellCode d)

private theorem pow_bit (a b : ℕ) : (2^a:ℕ).testBit b=true ↔ a=b := by
  by_cases h : a=b
  · subst b; simp
  · simp [Nat.testBit_two_pow_of_ne h,h]

private theorem code_inj {u v : Z4} (hu : GridBox u) (hv : GridBox v) (eq : cellCode u=cellCode v) : u=v := by
  let a : GridId := ⟨cellCode u,grid_code_lt _ hu⟩
  let b : GridId := ⟨cellCode v,grid_code_lt _ hv⟩
  have eb : a=b := Fin.ext eq
  exact (atom_of_code u hu).symm.trans ((congrArg gridAtom eb).trans (atom_of_code v hv))

theorem encodePoints_spec (L : List Z4) (hb : ∀ d∈L, GridBox d) (x : R4) :
    x∈modelSet (encodePoints L) ↔ atom x∈L := by
  change (GridBox (atom x) ∧ (unionBits _).testBit (cellCode (atom x))=true) ↔ _
  rw [unionBits_spec]
  constructor
  · rintro ⟨hx,m,hm,hit⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    have e := code_inj (hb u hu) hx ((pow_bit _ _).mp hit)
    rwa [←e]
  · intro h
    exact ⟨hb _ h,2^cellCode (atom x),List.mem_map.mpr ⟨_,h,rfl⟩,(pow_bit _ _).mpr rfl⟩

def axisCells (i : ℤ) : List ℤ := if i%2=0 then [i] else [i-1,i,i+1]
private theorem axis_mem (u i : ℤ) : u∈axisCells i ↔ 2*(i/2)≤u ∧ u≤2*((i+1)/2) := by
  by_cases h : i%2=0
  · simp [axisCells,h]; omega
  · simp [axisCells,h]; omega

def faces (d : Z4) : List Z4 :=
  (axisCells (d 0)).flatMap fun a => (axisCells (d 1)).flatMap fun b =>
  (axisCells (d 2)).flatMap fun c => (axisCells (d 3)).map fun e => ![a,b,c,e]

theorem faces_spec (u d : Z4) : u∈faces d ↔ subcell u d := by
  simp only [faces,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,e,he,rfl⟩
    intro k
    fin_cases k
    · exact (axis_mem _ _).mp ha
    · exact (axis_mem _ _).mp hb
    · exact (axis_mem _ _).mp hc
    · exact (axis_mem _ _).mp he
  · intro h
    refine ⟨u 0,(axis_mem _ _).mpr (h 0),u 1,(axis_mem _ _).mpr (h 1),
      u 2,(axis_mem _ _).mpr (h 2),u 3,(axis_mem _ _).mpr (h 3),?_⟩
    funext k
    fin_cases k <;> rfl

private theorem sub_box {u d : Z4} (hd : GridBox d) (h : subcell u d) : GridBox u := by
  obtain ⟨⟨a,b⟩,⟨c,e⟩,⟨f,g⟩,⟨j,k⟩⟩ := hd
  have ha := h 0
  have hb := h 1
  have hc := h 2
  have hd := h 3
  unfold GridBox
  omega

def openMask (L : List GridId) : ℕ := encodePoints (L.map gridAtom)
def closedMask (L : List GridId) : ℕ := encodePoints (L.flatMap (fun g => faces (gridAtom g)))

theorem mem_openMask (L : List GridId) (x : R4) :
    x∈modelSet (openMask L) ↔ ∃ g∈L, atom x=gridAtom g := by
  rw [openMask,encodePoints_spec]
  · constructor
    · intro h
      obtain ⟨g,hg,e⟩ := List.mem_map.mp h
      exact ⟨g,hg,e.symm⟩
    · rintro ⟨g,hg,e⟩
      exact List.mem_map.mpr ⟨g,hg,e.symm⟩
  · intro d hd
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hd
    exact gridAtom_box g

theorem mem_closedMask (L : List GridId) (x : R4) :
    x∈modelSet (closedMask L) ↔ ∃ g∈L, x∈closedCell (gridAtom g) := by
  rw [closedMask,encodePoints_spec]
  · simp only [List.mem_flatMap,faces_spec,mem_closedCell]
  · intro d hd
    obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hd
    exact sub_box (gridAtom_box g) ((faces_spec _ _).mp h)

theorem model_land (m n : ℕ) : modelSet (m &&& n)=modelSet m ∩ modelSet n := by
  ext x
  change (GridBox (atom x) ∧ (m &&& n).testBit (cellCode (atom x))=true) ↔
    (GridBox (atom x) ∧ m.testBit (cellCode (atom x))=true) ∧
    (GridBox (atom x) ∧ n.testBit (cellCode (atom x))=true)
  rw [Nat.testBit_land]
  cases hm : m.testBit (cellCode (atom x)) <;> cases hn : n.testBit (cellCode (atom x)) <;> simp

end RauzyN4.R148CubicalLabelClosure

