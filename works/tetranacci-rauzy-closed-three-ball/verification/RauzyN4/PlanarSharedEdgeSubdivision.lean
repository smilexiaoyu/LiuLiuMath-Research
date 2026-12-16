import RauzyN4.PlanarSharedCutIntervals
import RauzyN4.BingFourPointCirclePort

/-! Simultaneous subdivision of all shared sides of a finite patch at a finite
set of marked geometric points. The construction keeps all original endpoints. -/
noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarSharedEdgeSubdivision
open PlanarMesh PlanarSharedCutIntervals
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option autoImplicit false

private def hit (T : MeshPatch E) (K : Finset E) (i : T.I) : Set ℝ :=
  Icc 0 1 ∩ (T.X.arc i) ⁻¹' (↑K : Set E)

private theorem finite_hit (T : MeshPatch E) (K : Finset E) (i : T.I) : (hit T K i).Finite := by
  apply Set.Finite.of_finite_image (f := T.X.arc i)
  · exact K.finite_toSet.subset (Set.image_subset_iff.mpr (fun _ ht => ht.2))
  · exact (T.X.arc_pl i).bijOn.injOn.mono inter_subset_left

def parameters (T : MeshPatch E) (K : Finset E) (i : T.I) : Finset ℝ := by
  classical
  exact insert 0 (insert 1 (finite_hit T K i).toFinset)

theorem mem_parameters (T : MeshPatch E) (K : Finset E) (i : T.I) (t : ℝ) :
    t ∈ parameters T K i ↔ t=0 ∨ t=1 ∨ t ∈ Icc (0:ℝ) 1 ∧ T.X.arc i t ∈ K := by
  classical
  simp [parameters,hit]

private theorem bounds (T : MeshPatch E) (K : Finset E) (i : T.I) {t : ℝ}
    (h : t ∈ parameters T K i) : t ∈ Icc 0 1 := by
  rcases (mem_parameters T K i t).mp h with rfl | rfl | h
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl⟩
  · exact h.1

private theorem old_port_mark (T : MeshPatch E) (K : Finset E) (i : T.I) (b : Bool) :
    portParam b ∈ parameters T K i := by
  cases b
  · exact (mem_parameters T K i 0).mpr (Or.inl rfl)
  · exact (mem_parameters T K i 1).mpr (Or.inr (Or.inl rfl))

abbrev Piece (T : MeshPatch E) (K : Finset E) := (i : T.I) × Gap (parameters T K i)

def pieceSide (T : MeshPatch E) (K : Finset E) (w : Piece T K) : Set E :=
  T.X.arc w.1 '' Icc w.2.left w.2.right

def pieceArc (T : MeshPatch E) (K : Finset E) (w : Piece T K) (t : ℝ) : E :=
  T.X.arc w.1 (w.2.param t)

def pieceEnd (T : MeshPatch E) (K : Finset E) (w : Piece T K) (b : Bool) : E :=
  T.X.arc w.1 (if b then w.2.right else w.2.left)

private theorem piece_chart (T : MeshPatch E) (K : Finset E) (w : Piece T K) :
    IsPLHomeomorphOn (pieceArc T K w) (Icc 0 1) (pieceSide T K w) :=
  BingFourPointCirclePort.isPLHomeomorphOn_comp_mul_add_Icc (T.X.arc_pl w.1)
    (bounds T K w.1 w.2.left_mem).1 w.2.proper (bounds T K w.1 w.2.right_mem).2

private theorem piece_port (T : MeshPatch E) (K : Finset E) (w : Piece T K) (b : Bool) :
    pieceArc T K w (portParam b) = pieceEnd T K w b := by
  cases b <;> simp [pieceArc,pieceEnd,portParam,Gap.param_zero,Gap.param_one]

private theorem in_unit {T : MeshPatch E} {K : Finset E} {i : T.I} (p : Gap (parameters T K i))
    {x : ℝ} (hx : x ∈ Icc p.left p.right) : x ∈ Icc 0 1 :=
  ⟨(bounds T K i p.left_mem).1.trans hx.1,hx.2.trans (bounds T K i p.right_mem).2⟩

private theorem piece_inter (T : MeshPatch E) (K : Finset E) (v w : Piece T K)
    (hn : v ≠ w) (t : ℝ) (ht : t ∈ Icc 0 1) (u : ℝ) (hu : u ∈ Icc 0 1)
    (he : pieceArc T K v t = pieceArc T K w u) :
    (∃ b, t = portParam b) ∧ (∃ b, u = portParam b) := by
  rcases v with ⟨i,p⟩
  rcases w with ⟨j,q⟩
  have hp := p.param_mem ht
  have hq := q.param_mem hu
  by_cases eqn : i=j
  · subst j
    have heq := (T.X.arc_pl i).bijOn.injOn (in_unit p hp) (in_unit q hq) he
    have hne : p ≠ q := by rintro rfl; exact hn rfl
    have hm := p.meet_is_mark q hne hp (heq.symm ▸ hq)
    exact ⟨p.mark_is_end ht hm,q.mark_is_end hu (heq ▸ hm)⟩
  · obtain ⟨⟨a,ea⟩,⟨b,eb⟩⟩ := T.X.edge_inter i j eqn _ (in_unit p hp) _ (in_unit q hq) he
    exact ⟨p.mark_is_end ht (ea.symm ▸ old_port_mark T K i a),
      q.mark_is_end hu (eb.symm ▸ old_port_mark T K j b)⟩

/-- The original side is the union of all of its complete new sides, with
its original oriented parameter and with all incident faces using the same index. -/
theorem side_union (T : MeshPatch E) (K : Finset E) (i : T.I) :
    T.X.side i = ⋃ p : Gap (parameters T K i), pieceSide T K ⟨i,p⟩ := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,et⟩ := (T.X.arc_pl i).bijOn.surjOn hx
    obtain ⟨p,hp⟩ := Gap.cover (parameters T K i) (old_port_mark T K i false) (old_port_mark T K i true) ht
    exact mem_iUnion.mpr ⟨p,t,hp,et⟩
  · intro hx
    obtain ⟨p,t,ht,rfl⟩ := mem_iUnion.mp hx
    exact (T.X.arc_pl i).bijOn.mapsTo (in_unit p ht)

private theorem rim_union (T : MeshPatch E) (K : Finset E) (c : T.C) :
    T.X.chart c '' stdSimplexBoundary 2 =
      ⋃ w : {w : Piece T K // T.rims c w.1}, pieceSide T K w.val := by
  rw [T.X.rim c]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp ((side_union T K i.val).subset hi)
    exact mem_iUnion.mpr ⟨⟨⟨i.val,p⟩,i.property⟩,hp⟩
  · intro hx
    obtain ⟨⟨⟨i,p⟩,hc⟩,hp⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i,hc⟩,(side_union T K i).symm.subset (mem_iUnion.mpr ⟨p,hp⟩)⟩

/-- Build a genuine new `MeshPatch`. Its common side index is independent
of the incident face; no upper bound on the number of incident faces enters. -/
def refineSharedEdges (T : MeshPatch E) (K : Finset E) : MeshPatch E := by
  classical
  letI := T.fI
  let X : FaceDrawing E (pieceEnd T K) (fun (c : T.C) (w : Piece T K) => T.rims c w.1) := {
    vertex := id, vertex_inj := Function.injective_id,
    side := pieceSide T K, arc := pieceArc T K, arc_pl := piece_chart T K,
    port := piece_port T K, edge_inter := piece_inter T K,
    disk := T.X.disk, chart := T.X.chart, chart_pl := T.X.chart_pl,
    rim := rim_union T K, disk_inter := T.X.disk_inter }
  exact ⟨E,Piece T K,T.C,inferInstance,T.fC,pieceEnd T K,_,X,fun w => T.used w.1⟩

theorem refine_rim (T : MeshPatch E) (K : Finset E) (c : T.C) :
    (refineSharedEdges T K).rim c = T.rim c := rfl

theorem refine_carrier (T : MeshPatch E) (K : Finset E) :
    (refineSharedEdges T K).carrier = T.carrier := rfl

theorem refine_graph (T : MeshPatch E) (K : Finset E) :
    (refineSharedEdges T K).graph = T.graph := by
  ext x
  constructor
  · intro h
    obtain ⟨⟨i,p⟩,hp⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,(side_union T K i).symm.subset (mem_iUnion.mpr ⟨p,hp⟩)⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨p,hp⟩ := mem_iUnion.mp ((side_union T K i).subset hi)
    exact mem_iUnion.mpr ⟨⟨i,p⟩,hp⟩

private theorem marked_param_is_port (T : MeshPatch E) (K : Finset E) (i : T.I) {t : ℝ}
    (ht : t ∈ parameters T K i) : T.X.arc i t ∈ (refineSharedEdges T K).ports := by
  obtain ⟨p,hp⟩ := Gap.cover (parameters T K i) (old_port_mark T K i false)
    (old_port_mark T K i true) (bounds T K i ht)
  by_cases l : t = p.left
  · refine ⟨⟨i,p⟩,false,?_⟩
    change T.X.arc i t = T.X.arc i (p.param 0)
    rw [Gap.param_zero]
    exact congrArg (T.X.arc i) l
  · have r : t = p.right := by
      by_contra n
      exact p.property.2 t ht (lt_of_le_of_ne hp.1 (Ne.symm l)) (lt_of_le_of_ne hp.2 n)
    refine ⟨⟨i,p⟩,true,?_⟩
    change T.X.arc i t = T.X.arc i (p.param 1)
    rw [Gap.param_one]
    exact congrArg (T.X.arc i) r

/-- Exactly the old endpoints and the supplied marks lying on the common
side graph are endpoints of the newly constructed patch. -/
theorem refine_ports (T : MeshPatch E) (K : Finset E) :
    (refineSharedEdges T K).ports = T.ports ∪ ((↑K : Set E) ∩ T.graph) := by
  ext x
  constructor
  · rintro ⟨⟨i,p⟩,b,eq⟩
    let t := if b then p.right else p.left
    have he : x = T.X.arc i t := eq.trans (piece_port T K ⟨i,p⟩ b)
    have ht : t ∈ parameters T K i := by
      cases b with
      | false => exact p.left_mem
      | true => exact p.right_mem
    rcases (mem_parameters T K i t).mp ht with h | h | ⟨hu,hk⟩
    · exact Or.inl ⟨i,false,he.trans (congrArg (T.X.arc i) h)⟩
    · exact Or.inl ⟨i,true,he.trans (congrArg (T.X.arc i) h)⟩
    · rw [he]
      exact Or.inr ⟨hk,mem_iUnion.mpr ⟨i,(T.X.arc_pl i).bijOn.mapsTo hu⟩⟩
  · rintro (⟨i,b,rfl⟩ | ⟨hk,hx⟩)
    · exact marked_param_is_port T K i (old_port_mark T K i b)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨t,ht,et⟩ := (T.X.arc_pl i).bijOn.surjOn hi
      rw [← et] at hk ⊢
      exact marked_param_is_port T K i ((mem_parameters T K i t).mpr (Or.inr (Or.inr ⟨ht,hk⟩)))

end RauzyN4.PlanarSharedEdgeSubdivision
