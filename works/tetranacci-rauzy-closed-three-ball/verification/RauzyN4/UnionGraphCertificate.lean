import RauzyN4.CofaceSharedKeyGeometry
import RauzyN4.OriginalGraphDisks

/-! Checked finite presentations of complete original union graphs.
Every edge has one actual member source; every member edge is retained.
This file supplies literal finite hypotheses, not a conclusion about LC1. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.UnionGraphs
open Cofaces Cofaces.Shared
set_option maxHeartbeats 4000000
abbrev V := Fin 26
abbrev E := Fin 58
abbrev J := Fin 35
abbrev W := List (E × Bool)

structure Relation where
  loop : FillingData.LoopId
  offset : Z4
  edgeMap : FillingData.EdgeSlot → E
  start : V

def Relation.cell (r : Relation) : Cell := (FillingData.loopParent r.loop,r.offset)
def Relation.word (r : Relation) : W := (FillingData.loopWord r.loop).map (fun a => (r.edgeMap a.1,a.2))

structure Raw where
  members : Cells
  memberMaps : List (Cell × (FillingData.EdgeSlot → E))
  num : V → Z4
  key : E → Key
  source : E → V
  target : E → V
  count : ℕ
  origin : E → Cell
  originEdge : E → FillingData.EdgeSlot
  vertexEdge : V → E
  vertexSide : V → Fin 2
  stem : V → W
  stemTarget : V → V
  label : E → ℕ
  gen : J → E
  rank : ℕ
  relations : List Relation
  steps : List Relator.Step

namespace Raw
variable (G : Raw)
def canon (e : E) : E := if e.val<G.count then e else 0
def start (a : E × Bool) : V := if a.2 then G.source a.1 else G.target a.1
def stop (a : E × Bool) : V := if a.2 then G.target a.1 else G.source a.1
def finish (G : Raw) : V → W → V
  | v,[] => v
  | _,a::w => finish G (G.stop a) w
def valid (G : Raw) : V → W → Bool
  | _,[] => true
  | v,a::w => decide (v=G.start a) && valid G (G.stop a) w
def check (v z : V) (w : W) : Bool := G.valid v w && decide (G.finish v w=z)
def edgeLoop (e : E) : W := G.stem (G.source e)++[(G.canon e,true)]++FreeGroup.invRev (G.stem (G.target e))
def wordLabel (w : W) : Relator.Word := FreeGroup.reduce
  (w.flatMap (fun a => if G.label a.1=0 then [] else [(G.label a.1,a.2)]))
def relators : List Relator.Word := G.relations.map (fun r => G.wordLabel r.word)

def Geometry : Prop :=
  (∀ e,G.origin e ∈ G.members ∧ G.key e=edgeKey (G.origin e) (G.originEdge e)) ∧
  (∀ e,G.num (G.source e)=keyEnd (G.key e) 0 ∧ G.num (G.target e)=keyEnd (G.key e) 1) ∧
  (∀ v,G.num v=keyEnd (G.key (G.vertexEdge v)) (G.vertexSide v)) ∧
  (G.memberMaps.map Prod.fst=G.members ∧
    ∀ m ∈ G.memberMaps,∀ e : FillingData.EdgeSlot,G.key (m.2 e)=edgeKey m.1 e) ∧
  (∀ e,G.key (G.canon e)=G.key e ∧ G.source (G.canon e)=G.source e ∧ G.target (G.canon e)=G.target e)

def Trees : Prop :=
  (∀ v,G.check 0 (G.stemTarget v) (G.stem v)=true ∧ G.num (G.stemTarget v)=G.num v) ∧
  G.stem 0=[] ∧
  (∀ e,G.stemTarget (G.source e)=G.source e ∧ G.stemTarget (G.target e)=G.target e ∧
    G.label e ≤ G.rank ∧
    (if G.label e=0 then FreeGroup.reduce (G.edgeLoop e)=[] else
      ∃ i : J,i.val<G.rank ∧ G.label e=i.val+1 ∧ e=G.gen i)) ∧
  G.rank ≤ 35

def Relations : Prop := ∀ r ∈ G.relations,
  r.cell ∈ G.members ∧
  (∀ e : FillingData.EdgeSlot,G.key (r.edgeMap e)=edgeKey r.cell e) ∧
  G.num r.start=nodeNum r.cell 0 ∧ G.check r.start r.start r.word=true

instance : Decidable G.Geometry := by unfold Geometry; infer_instance
instance : Decidable G.Trees := by unfold Trees; infer_instance
instance : Decidable G.Relations := by unfold Relations; infer_instance
end Raw

structure Certificate where
  raw : Raw
  geometry : raw.Geometry
  trees : raw.Trees
  relations : raw.Relations
  node_unique : ∀ v z : V,raw.num v=raw.num z → raw.stemTarget v=raw.stemTarget z
  eliminated : Relator.check raw.relators (Relator.generators raw.rank) raw.steps=true

namespace Certificate
variable (C : Certificate)
abbrev Carrier := carrier C.raw.members

theorem key_mem (e : E) (t : unitInterval) : keyValue (C.raw.key e) t ∈ C.Carrier := by
  have h := C.geometry.1 e
  rw [h.2]
  exact mem_iUnion₂.mpr ⟨C.raw.origin e,h.1,keyValue_in_member (Finset.mem_image.mpr ⟨C.raw.originEdge e,Finset.mem_univ _,rfl⟩) t⟩

theorem member_edge_exists (c : Cell) (hc : c ∈ C.raw.members) (e : FillingData.EdgeSlot) :
    ∃ a : E,C.raw.key a=edgeKey c e := by
  rw [← C.geometry.2.2.2.1.1] at hc
  obtain ⟨m,hm,hmc⟩ := List.mem_map.mp hc
  exact ⟨m.2 e,by rw [← hmc]; exact C.geometry.2.2.2.1.2 m hm e⟩

theorem num_mem (v : V) : Kernel.rationalPoint (C.raw.num v) ∈ C.Carrier := by
  have h := C.key_mem (C.raw.vertexEdge v) (VariableZipper.endParam (C.raw.vertexSide v))
  rw [keyValue_endpoint,← C.geometry.2.2.1 v] at h
  exact h

abbrev point (v : V) : C.Carrier := ⟨Kernel.rationalPoint (C.raw.num v),C.num_mem v⟩

abbrev graph : PathWords.Graph V E C.Carrier where
  point := C.point
  source := C.raw.source
  target := C.raw.target
  edge e := {
    toFun t := ⟨keyValue (C.raw.key e) t,C.key_mem e t⟩
    continuous_toFun := (keyValue_continuous _).subtype_mk _
    source' := Subtype.ext ((keyValue_endpoint _ 0).trans (congrArg Kernel.rationalPoint (C.geometry.2.1 e).1).symm)
    target' := Subtype.ext ((keyValue_endpoint _ 1).trans (congrArg Kernel.rationalPoint (C.geometry.2.1 e).2).symm) }

theorem checked_binding (v z : V) (w : W) : PathWords.checked C.graph v z w=C.raw.check v z w := by
  have hf : ∀ v w,PathWords.finish C.graph v w=C.raw.finish v w := by
    intro v w; induction w generalizing v with
    | nil => rfl
    | cons a w ih => exact ih _
  have hv : ∀ v w,PathWords.valid C.graph v w=C.raw.valid v w := by
    intro v w; induction w generalizing v with
    | nil => rfl
    | cons a w ih =>
      change (decide (v=PathWords.start C.graph a) && PathWords.valid C.graph (PathWords.stop C.graph a) w)=_
      rw [ih]; rfl
  unfold PathWords.checked Raw.check
  rw [hf,hv]

abbrev path (v z : V) (w : W) (h : C.raw.check v z w=true) : Path (C.point v) (C.point z) :=
  PathWords.path C.graph v z w (by rwa [C.checked_binding])

def stem (v : V) : Path (C.point 0) (C.point v) :=
  (C.path 0 (C.raw.stemTarget v) (C.raw.stem v) (C.trees.1 v).1).cast rfl
    (Subtype.ext (congrArg Kernel.rationalPoint (C.trees.1 v).2)).symm

end Certificate
end RauzyN4.Coloured.Common.UnionGraphs
