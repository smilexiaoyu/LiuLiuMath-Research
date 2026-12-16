import RauzyN4.IncidenceWordRealization

/-! After constructing the forward map and unsplitting the original labels,
finite original-word contractions imply contractions for EVERY continuous
abstract loop, even at a nonvertex basepoint. This is not a path-lifting claim
for arbitrary loops in the geometric image. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph.Incidence
set_option maxHeartbeats 4000000
variable {V E X : Type*} [DecidableEq V] [DecidableEq E] [TopologicalSpace X]
variable [Fintype V] [Fintype E] (D : PathWords.Graph V E X)

private theorem forward_cancel {Y : Type*} [TopologicalSpace Y] {x a z : Y}
    (p : Path.Homotopic.Quotient x a) (q : Path.Homotopic.Quotient x z) :
    p.trans (p.symm.trans q)=q := by
  rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]

private theorem null_of_conjugated_null {Y : Type*} [TopologicalSpace Y] {x a : Y}
    (r : Path x a) (p : Path x x)
    (h : ((r.symm.trans p).trans r).Homotopic (Path.refl a)) : p.Homotopic (Path.refl x) := by
  have he := congrArg (fun q : Path.Homotopic.Quotient a a =>
      (Path.Homotopic.Quotient.mk r).trans (q.trans (Path.Homotopic.Quotient.mk r).symm))
    (Path.Homotopic.Quotient.eq.mpr h)
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_assoc,forward_cancel,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl] using he

theorem mapAtVertices_null {a : V} (p : Path (vertexNode D a) (vertexNode D a))
    (h : (mapAtVertices D p).Homotopic (Path.refl (D.point a))) :
    (p.map (forward D).continuous).Homotopic (Path.refl (forward D (vertexNode D a))) := by
  have hh := PathWords.homotopic_cast h (forward_vertex D a) (forward_vertex D a)
  have h0 : (mapAtVertices D p).cast (forward_vertex D a) (forward_vertex D a)=p.map (forward D).continuous := by
    apply Path.ext; funext t; rfl
  have h1 : (Path.refl (D.point a)).cast (forward_vertex D a) (forward_vertex D a)=Path.refl (forward D (vertexNode D a)) := by
    apply Path.ext; funext t; exact (forward_vertex D a).symm
  rwa [h0,h1] at hh


/-- Arbitrary continuous abstract loops, with no pre-existing finite-word
parametrization and no restriction to original graph vertices. -/
theorem all_continuous_forward_loops_null
    (hwords : ∀ a : V,∀ u : PathWords.Word E,∀ hu : PathWords.checked D a a u=true,
      (PathWords.path D a a u hu).Homotopic (Path.refl (D.point a)))
    {x : Space D} (p : Path x x) :
    (p.map (forward D).continuous).Homotopic (Path.refl (forward D x)) := by
  obtain ⟨n,hn⟩ := stars_cover (relation D) x
  let r : Path x (vertexNode D (vertexAnchor D n)) :=
    (radial (relation D) n x hn).trans (vertexSpoke D n).symm
  let q := (r.symm.trans p).trans r
  have hq := continuous_forward_vertex_loop_null D (vertexAnchor D n) (hwords _) q
  have hh := mapAtVertices_null D q hq
  have he : q.map (forward D).continuous=
      (((r.map (forward D).continuous).symm.trans (p.map (forward D).continuous)).trans
        (r.map (forward D).continuous)) := by
    change ((r.symm.trans p).trans r).map (forward D).continuous=_
    rw [Path.map_trans,Path.map_trans,Path.map_symm]
  rw [he] at hh
  exact null_of_conjugated_null (r.map (forward D).continuous) (p.map (forward D).continuous) hh

end RauzyN4.AbstractGraph.Incidence
