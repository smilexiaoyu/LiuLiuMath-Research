import RauzyN4.PlanarTargetRectangle
import RauzyN4.PlanarSharedEdgeSubdivision

/-! A target cut is taken on the old stage. Its two marked points become
shared vertices in an intermediate stage. The two children and their common
seam belong to the next stage. -/
noncomputable section
open Set DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarTargetRectangleStep
open PlanarMesh PlanarSharedEdgeSubdivision PlanarTargetDiskEdit PlanarTargetRectangle
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem refine_labels (T : MeshPatch E) (K : Finset E) {B : Set E}
    (h : FromCells T B) : FromCells (refineSharedEdges T K) B := by
  classical
  obtain ⟨cs,es,vs,hv,rfl⟩ := h
  let sub : Set (Piece T K) := {w | w.1 ∈ es}
  have union : (⋃ i : es, T.X.side i.val) = ⋃ w : sub, pieceSide T K w.val := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨p,hp⟩ := mem_iUnion.mp ((side_union T K i.val).subset hi)
      exact mem_iUnion.mpr ⟨⟨⟨i.val,p⟩,i.property⟩,hp⟩
    · intro h
      obtain ⟨⟨⟨i,p⟩,hi⟩,hp⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,(side_union T K i).symm.subset (mem_iUnion.mpr ⟨p,hp⟩)⟩
  exact ⟨cs,sub,vs,hv.trans (by rw [refine_ports]; exact subset_union_left),by rw [union]; rfl⟩

/-- The finite forest can replace its one specified leaf by these two
children. Every other disk occurs with its original label and geometry. -/
structure Step (T : MeshPatch E) (c : T.C) (U V P : Set E) where
  b : TargetCut T
  parent : b.c = c
  seam : b.curve '' Icc 0 1 = P
  next : MeshPatch E
  index : next.C ≃ ({w : T.C // w ≠ c} ⊕ Bool)
  disks : ∀ v, next.X.disk v = match index v with
    | .inl u => T.X.disk u.val
    | .inr false => U
    | .inr true => V
  carrier : next.carrier = T.carrier
  graph : next.graph = T.graph ∪ b.curve '' Icc 0 1
  ports : next.ports = T.ports ∪ {b.curve 0,b.curve 1}
  labels : ∀ B, FromCells T B → FromCells next B

/-- The only side-location input names where the two unmarked endpoints
lie in the current uncut patch. No intermediate or next drawing is supplied. -/
theorem rectangle_step (T : MeshPatch E) (c : T.C) {D U V P : Set (ℝ × ℝ)}
    (e : RectangleEdit D U V P) (q : (ℝ × ℝ) → E) (hq : IsPLHomeomorphOn q D (T.X.disk c))
    (whereEnds : ∀ x y : E, {x,y} = q '' (P ∩ frontier D) →
      ∃ (i j : T.I), i ≠ j ∧ (∃ t ∈ Ioo (0:ℝ) 1, x=T.X.arc i t) ∧
        ∃ t ∈ Ioo (0:ℝ) 1, y=T.X.arc j t) :
    Nonempty (Step T c (q '' U) (q '' V) (q '' P)) := by
  classical
  obtain ⟨Y⟩ := rectangle_data e
  obtain ⟨cov,both⟩ := e.exact_sets
  have incl : P ⊆ D := by rw [←both,←cov]; exact inter_subset_left.trans subset_union_left
  have bd : frontier D ⊆ D := Y.parent.isPolyhedron.isClosed.frontier_subset
  obtain ⟨r,hr⟩ := Y.parent
  have rim : T.rim c=q '' frontier D := by
    rw [←planar_rim hr,←image_comp]
    exact (T.X.chart_pl c).image_stdSimplexBoundary_congr (hr.trans hq)
  let a := q ∘ Y.curve
  have eq : a '' Icc 0 1 = q '' P := by rw [←Y.chart.image_eq,image_comp]
  have ap : IsPLHomeomorphOn a (Icc 0 1) (a '' Icc 0 1) := eq.symm ▸
    Y.chart.trans (hq.restrict ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn Y.chart).isPolyhedron incl)
  have ends : {a 0,a 1} = q '' (P ∩ frontier D) := by rw [Y.proper,image_pair]; rfl
  obtain ⟨i,j,ne,⟨s,hs,as'⟩,u,hu,au⟩ := whereEnds _ _ ends
  let b : TargetCut T := {
    c := c, i := i, j := j, distinct := ne, curve := a, arc := ap,
    inside := eq.subset.trans ((image_mono incl).trans hq.image_eq.subset),
    boundary := by rw [eq,rim,←hq.bijOn.injOn.image_inter incl bd,←ends],
    p := s, q := u, pin := hs, qin := hu, first := as', last := au }
  let K : Finset E := {a 0,a 1}
  have kset : (↑K : Set E)={a 0,a 1} := by simp [K]
  let R := refineSharedEdges T K
  have kg : (↑K : Set E) ⊆ T.graph := by
    rw [kset]
    rintro x (z | z)
    · rw [z,as']
      exact mem_iUnion.mpr ⟨i,(T.X.arc_pl i).bijOn.mapsTo ⟨hs.1.le,hs.2.le⟩⟩
    · rw [mem_singleton_iff.mp z,au]
      exact mem_iUnion.mpr ⟨j,(T.X.arc_pl j).bijOn.mapsTo ⟨hu.1.le,hu.2.le⟩⟩
  have ep : R.ports = T.ports ∪ {a 0,a 1} := by
    rw [refine_ports,inter_eq_left.mpr kg,kset]
  obtain ⟨M,left,right,seg⟩ := physical_edit (T:=R) c e q hq
    (by rw [←ends,ep]; exact subset_union_right)
  refine ⟨⟨b,rfl,eq,afterCut M,Equiv.refl _,?_,
    (after_carrier M).trans (refine_carrier T K),?_,(after_ports M).trans ep,
    fun B h => after_labels M (refine_labels T K h)⟩⟩
  · rintro (v | k)
    · rfl
    · cases k
      · exact left
      · exact right
  · calc
      (afterCut M).graph = R.graph ∪ M.a '' Icc 0 1 :=
        @PlanarTargetDiskEdit.after_graph E _ _ _ R c M
      _ = T.graph ∪ M.a '' Icc 0 1 :=
        congrArg (fun Z : Set E => Z ∪ M.a '' Icc 0 1) (refine_graph T K)
      _ = T.graph ∪ q '' P := congrArg (fun Z : Set E => T.graph ∪ Z) seg
      _ = T.graph ∪ b.curve '' Icc 0 1 :=
        congrArg (fun Z : Set E => T.graph ∪ Z) eq.symm

end RauzyN4.PlanarTargetRectangleStep
