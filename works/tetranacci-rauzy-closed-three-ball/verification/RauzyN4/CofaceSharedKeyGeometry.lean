import RauzyN4.CofaceMemberGraphDisks
import RauzyN4.ContinuousLoopSubdivision

/-! A common key denotes the SAME complete original curve, with exactly the
same real parameter in both placed parent graphs. Extra geometric crossings
are allowed and never identified with shared abstract graph keys. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.Cofaces.Shared
open Data OccurrenceData FillingData FillingChecks
set_option maxHeartbeats 4000000

abbrev Key := ArcData.ArcId × Z4

def edgeKey (c : Cell) (e : EdgeSlot) : Key :=
  (physicalArc (edgeId (library c.1) e),c.2+physicalShift (edgeId (library c.1) e))
def nodeNum (c : Cell) (v : VertexId) : Z4 := (3:ℤ) • c.2+vertexNum (library c.1) v

def edgeKeys (c : Cell) : Finset Key := Finset.univ.image (edgeKey c)
def vertexKeys (c : Cell) : Finset Z4 := Finset.univ.image (nodeNum c)
def keyEnd (k : Key) (s : Fin 2) : Z4 := (3:ℤ) • k.2+ArcData.endpoint k.1 s

def keyValue (k : Key) (t : unitInterval) : R4 := proj k.2+FillingGeometry.arcValue k.1 t

theorem keyValue_continuous (k : Key) : Continuous (keyValue k) :=
  continuous_const.add (FillingGeometry.arcValue_continuous k.1)

theorem keyValue_endpoint (k : Key) (s : Fin 2) :
    keyValue k (VariableZipper.endParam s)=Kernel.rationalPoint (keyEnd k s) := by
  unfold keyValue keyEnd
  rw [FillingGeometry.arcValue_endpoint]
  exact (Occurrences.rationalPoint_translate _ _).symm

theorem library_unscaled : ∀ p : ParentId,∀ e : EdgeSlot,
    physicalScaled (edgeId (library p) e)=false := by decide +kernel

/-- Pointwise identity, not just equality between two images as sets. -/
theorem member_edge_values (c : Cell) (e : EdgeSlot) (t : unitInterval) :
    keyValue (edgeKey c e) t=proj c.2+(ParentGraphs.graph c.1 false).edge e t := by
  change proj (c.2+physicalShift (edgeId (library c.1) e))+
    FillingGeometry.arcValue (physicalArc (edgeId (library c.1) e)) t=
    proj c.2+FillingGeometry.physicalValue (edgeId (library c.1) e) t
  rw [proj_add]
  simp only [FillingGeometry.physicalValue,library_unscaled,Bool.false_eq_true,ite_false]
  abel

theorem keyValue_in_member {c : Cell} {k : Key} (hk : k ∈ edgeKeys c) (t : unitInterval) :
    keyValue k t ∈ placed c := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hk
  rw [member_edge_values]
  exact ⟨(ParentGraphs.graph c.1 false).edge e t,((ParentGraphs.graph c.1 false).edge e t).property,rfl⟩

theorem node_in_member (c : Cell) (v : VertexId) : Kernel.rationalPoint (nodeNum c v) ∈ placed c := by
  rw [nodeNum,Occurrences.rationalPoint_translate]
  refine ⟨ParentGraphs.point c.1 false v,(ParentGraphs.point c.1 false v).property,?_⟩
  change proj c.2+(ParentGraphs.vertexValue c.1 false v)=_
  rw [ParentGraphs.vertexValue_eq]
  rfl

theorem vertexKey_in_member {c : Cell} {q : Z4} (hq : q ∈ vertexKeys c) :
    Kernel.rationalPoint q ∈ placed c := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hq
  exact node_in_member c v

def keyPath (k : Key) : Path (Kernel.rationalPoint (keyEnd k 0)) (Kernel.rationalPoint (keyEnd k 1)) where
  toFun := keyValue k
  continuous_toFun := keyValue_continuous k
  source' := keyValue_endpoint k 0
  target' := keyValue_endpoint k 1

/-- The finite shared-key trace includes isolated graph vertices as well as
whole edge curves. It is NOT defined to equal the entire original set intersection. -/
def trace (a b : Cell) : Set R4 :=
  Kernel.rationalPoint '' (↑(vertexKeys a ∩ vertexKeys b) : Set Z4) ∪
    ⋃ k ∈ (edgeKeys a ∩ edgeKeys b),range (keyValue k)

theorem trace_subset_intersection (a b : Cell) : trace a b ⊆ placed a ∩ placed b := by
  rintro x (⟨q,hq,rfl⟩|hx)
  · have h := Finset.mem_inter.mp hq
    exact ⟨vertexKey_in_member h.1,vertexKey_in_member h.2⟩
  · obtain ⟨k,hk,t,rfl⟩ := mem_iUnion₂.mp hx
    have h := Finset.mem_inter.mp hk
    exact ⟨keyValue_in_member h.1 t,keyValue_in_member h.2 t⟩

theorem shared_key_parameter_equality (a b : Cell) (e f : EdgeSlot)
    (h : edgeKey a e=edgeKey b f) (t : unitInterval) :
    proj a.2+((ParentGraphs.graph a.1 false).edge e t:R4)=
      proj b.2+((ParentGraphs.graph b.1 false).edge f t:R4) := by
  rw [← member_edge_values,← member_edge_values,h]

end RauzyN4.Coloured.Common.Cofaces.Shared
