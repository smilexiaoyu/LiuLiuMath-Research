import RauzyN4.AbstractGraphStars
import RauzyN4.FinitePathWords

/-! A finite oriented multigraph is modeled by three elementary segments per
edge. Distinct edge occurrences retain distinct private vertices, including
parallel edges and self-loops. The ambient original edge maps do not define
the topology: crossings in those images never identify abstract points. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph
set_option maxHeartbeats 2000000
variable {V : Type*} [DecidableEq V]

theorem vertex_injective : Function.Injective (vertex : V → (V → ℝ)) := by
  intro a b h
  by_contra hn
  have he := congrFun h a
  simp [vertex,Pi.single_apply,hn] at he

theorem vertexPoint_injective (R : V → V → Prop) : Function.Injective (vertexPoint R) := by
  intro a b h
  exact vertex_injective (congrArg Subtype.val h)

theorem pointSet_compact [Fintype V] (R : V → V → Prop) : IsCompact (pointSet R) := by
  classical
  have he : pointSet R=⋃ a : V,⋃ b : V,⋃ (_ : a=b ∨ R a b),range (line a b) := by
    ext x
    simp [pointSet]
  rw [he]
  exact isCompact_iUnion (fun a => isCompact_iUnion (fun b => isCompact_iUnion
    (fun _ => isCompact_range (line_continuous a b))))


/-- A specified local path: move along the current elementary segment to
its star vertex. No arbitrary path choice is used in this definition. -/
def radialPath (R : V → V → Prop) (v : V) (x : star R v) : Path x (starCenter R v) where
  toFun t := starContraction R v (t,x)
  continuous_toFun := (starContraction R v).continuous.comp (continuous_id.prodMk continuous_const)
  source' := (starContraction R v).apply_zero x
  target' := (starContraction R v).apply_one x

@[simp] theorem radialPath_value (R : V → V → Prop) (v : V) (x : star R v) (t : I) :
    (radialPath R v x t).val.val=mix v t x.val.val := rfl

def localNormalPath (R : V → V → Prop) (v : V) (x y : star R v) : Path x y :=
  (radialPath R v x).trans (radialPath R v y).symm

/-- EVERY continuous local path can be replaced, rel both endpoints, by
the explicit two-segment path through its abstract star vertex. -/
theorem local_path_normal_form (R : V → V → Prop) (v : V)
    {x y : star R v} (p : Path x y) : p.Homotopic (localNormalPath R v x y) :=
  star_paths_homotopic R v p (localNormalPath R v x y)

namespace Incidence
variable {E X : Type*} [DecidableEq E] [TopologicalSpace X]
variable (D : PathWords.Graph V E X)
abbrev Node := V ⊕ (E × Bool)

def edgeNodes (e : E) : Fin 4 → Node (V := V) (E := E) :=
  ![Sum.inl (D.source e),Sum.inr (e,false),Sum.inr (e,true),Sum.inl (D.target e)]

def relation (a b : Node (V := V) (E := E)) : Prop :=
  ∃ e : E,∃ j : Fin 3,a=edgeNodes D e j.castSucc ∧ b=edgeNodes D e j.succ

abbrev Space := Realization (relation D)

def vertexNode (v : V) : Space D := vertexPoint (relation D) (Sum.inl v)
def edgeMarker (e : E) : Space D := vertexPoint (relation D) (Sum.inr (e,false))

theorem edgeMarker_injective : Function.Injective (edgeMarker D) := by
  intro a b h
  have he := vertexPoint_injective (relation D) h
  simpa using he

/-- Consecutive endpoints are distinct even when the ORIGINAL edge is a loop. -/
theorem successive_nodes_distinct (e : E) (j : Fin 3) :
    edgeNodes D e j.castSucc ≠ edgeNodes D e j.succ := by
  fin_cases j <;> simp [edgeNodes]

def leg (e : E) (j : Fin 3) :
    Path (vertexPoint (relation D) (edgeNodes D e j.castSucc))
      (vertexPoint (relation D) (edgeNodes D e j.succ)) where
  toFun t := ⟨line (edgeNodes D e j.castSucc) (edgeNodes D e j.succ) t,
    ⟨_,_,Or.inr ⟨e,j,rfl,rfl⟩,t,rfl⟩⟩
  continuous_toFun := (line_continuous _ _).subtype_mk _
  source' := Subtype.ext (line_zero _ _)
  target' := Subtype.ext (line_one _ _)

/-- Every named abstract edge has an actual continuous path with the
specified original combinatorial source and target. No graph word is assumed. -/
def edgePath (e : E) : Path (vertexNode D (D.source e)) (vertexNode D (D.target e)) :=
  ((leg D e 0).trans (leg D e 1)).trans (leg D e 2)

def abstractGraph : PathWords.Graph V E (Space D) where
  point := vertexNode D
  source := D.source
  target := D.target
  edge := edgePath D

/-- Finite coordinate realization is compact, even for a multigraph. -/
theorem space_compact [Fintype V] [Fintype E] : CompactSpace (Space D) :=
  isCompact_iff_compactSpace.mp (pointSet_compact (relation D))

theorem open_star_cover (x : Space D) : ∃ v : Node (V := V) (E := E),x ∈ star (relation D) v :=
  stars_cover (relation D) x

theorem open_star_isOpen (v : Node (V := V) (E := E)) : IsOpen (star (relation D) v) :=
  star_isOpen (relation D) v

theorem open_star_contractible (v : Node (V := V) (E := E)) : ContractibleSpace (star (relation D) v) :=
  star_contractible (relation D) v

/-- Local rel-endpoint replacement applies to arbitrary continuous paths in
these concrete stars, not merely to already discretized finite edge words. -/
theorem local_paths_homotopic (v : Node (V := V) (E := E))
    {x y : star (relation D) v} (p q : Path x y) : p.Homotopic q :=
  star_paths_homotopic (relation D) v p q

end Incidence
end RauzyN4.AbstractGraph
