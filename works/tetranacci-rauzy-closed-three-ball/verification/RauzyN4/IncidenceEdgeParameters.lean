import RauzyN4.IncidenceForwardRealization

/-! Exact original edge-parameter compatibility. The three elementary
incidence legs are mapped to thirds of the given edge, while binary Path.trans
sets the actual time allocation. The discrepancy is proved to be an endpoint-
fixed reparametrization, never silently treated as pointwise equality. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph.Incidence
set_option maxHeartbeats 3000000
variable {V E X : Type*} [DecidableEq V] [DecidableEq E] [TopologicalSpace X]
variable [Fintype V] [Fintype E] (D : PathWords.Graph V E X)

def thirdPath (j : Fin 3) : Path (cut j.castSucc) (cut j.succ) where
  toFun := third j
  continuous_toFun := third_continuous j
  source' := third_zero j
  target' := third_one j

def originalEdgeParameter : Path (0:I) 1 :=
  (((thirdPath 0).trans (thirdPath 1)).trans (thirdPath 2)).cast cut_zero.symm cut_three.symm

def realizedEdge (e : E) : Path (D.point (D.source e)) (D.point (D.target e)) :=
  ((edgePath D e).map (forward D).continuous).cast
    (forward_vertex D (D.source e)).symm (forward_vertex D (D.target e)).symm

/-- Exact equality at every parameter, including both concatenation seams. -/
theorem realizedEdge_eq_reparam (e : E) :
    realizedEdge D e=(D.edge e).reparam originalEdgeParameter
      originalEdgeParameter.continuous originalEdgeParameter.source originalEdgeParameter.target := by
  apply Path.ext
  funext t
  change forward D (edgePath D e t)=D.edge e (originalEdgeParameter t)
  change forward D ((((leg D e 0).trans (leg D e 1)).trans (leg D e 2)) t)=
    D.edge e ((((thirdPath 0).trans (thirdPath 1)).trans (thirdPath 2)) t)
  simp only [Path.trans_apply]
  split_ifs <;> exact forward_leg D e _ _

/-- Same original edge and endpoints, with no added topological hypothesis. -/
theorem realizedEdge_homotopic (e : E) : (realizedEdge D e).Homotopic (D.edge e) := by
  rw [realizedEdge_eq_reparam]
  exact ⟨(Path.Homotopy.reparam (D.edge e) originalEdgeParameter originalEdgeParameter.continuous
    originalEdgeParameter.source originalEdgeParameter.target).symm⟩

/-- The map preserves the parameterized original edge as a whole, modulo the
explicit common time change forced by the chosen binary concatenation. -/
theorem forward_edgePath (e : E) (t : I) :
    forward D (edgePath D e t)=D.edge e (originalEdgeParameter t) :=
  congrArg (fun p : Path (D.point (D.source e)) (D.point (D.target e)) => p t)
    (realizedEdge_eq_reparam D e)

theorem forward_unique (F : C(Space D,X))
    (hv : ∀ v : Node (V := V) (E := E),F (vertexPoint (relation D) v)=nodeValue D v)
    (he : ∀ e j t,F (leg D e j t)=D.edge e (third j t)) : F=forward D := by
  ext x
  obtain ⟨c,rfl⟩ := chartPoint_surjective D x
  rw [forward_chart]
  rcases c with ⟨v,t⟩
  cases v with
  | inl v => exact hv v
  | inr q => exact he q.1 q.2 t

end RauzyN4.AbstractGraph.Incidence
