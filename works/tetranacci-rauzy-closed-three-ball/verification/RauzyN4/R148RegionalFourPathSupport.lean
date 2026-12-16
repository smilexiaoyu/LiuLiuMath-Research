import RauzyN4.R148RegionalGatePlacement
import RauzyN4.PlanarOriginalFourPaths

/-! The four physical boundary paths and simultaneous nine-level
support on the very same regional square, for every admissible restart. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148RegionalFourPathSupport
open PlanarMesh PlanarOriginalWallLevels PlanarOriginalRegionalSupport PlanarOriginalFixedReference
open PlanarOriginalSideGate PlanarOriginalGateSquare PlanarOriginalFourPaths PlanarSharedEdgeSectors
open R148PlanarRestartGeometry R148PlanarRestartSupport R148RegionalWallDrawing
open PlanarOriginalGlobalPatch R148RegionalGatePlacement BingPhysicalColouredTileTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def clip (embed : MeshPlane → E3) (S : Set E3) := square ∩ embed ⁻¹' S

set_option maxRecDepth 4000 in
private theorem row_in_square (d m : ℕ) (T : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (c : T.C) (embed : MeshPlane → E3) (ep : IsPLHomeomorphOn embed square (T.X.disk c))
    (a : EdgeAt d m) (sub : H '' edgeSet d m a ⊆ T.X.disk c) :
    let k := d+8+m
    let φ := placement d H embed
    ∃ s : OldEdge k φ, s.val=edgeRow d m a ∧ edge k φ s=clip embed (H '' edgeSet d m a) := by
  let k := d+8+m
  let φ := placement d H embed
  let W := edgeSet d m a
  let r := edgeRow d m a
  let inv := Function.invFunOn H (A d).carrier
  have inside : W ⊆ (A d).carrier := by
    obtain ⟨w,hw⟩ := a.property
    intro x hx
    exact (A d).faces_in m w ((whole_iff g k w.val (position d x)).mpr (fun s hs => hx s (hw hs)))
  have inc : oldSet g k r.val ⊆ φ '' square := by
    intro y hy
    obtain ⟨z,rfl⟩ := (position d).surjective y
    have hz : z∈W := hy
    obtain ⟨x,hx,ex⟩ := ep.bijOn.surjOn (sub (mem_image_of_mem H hz))
    refine ⟨x,hx,?_⟩
    change position d (inv (embed x))=position d z
    rw [ex,show inv (H z)=z from home.bijOn.invOn_invFunOn.1 (inside hz)]
  let s : OldEdge k φ := ⟨r,inc⟩
  refine ⟨s,rfl,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    have hc := car.subset (subset_iUnion T.X.disk c (ep.bijOn.mapsTo hx))
    exact ⟨hx,inv (embed x),hy,home.bijOn.invOn_invFunOn.2 hc⟩
  · rintro ⟨hx,z,hz,ez⟩
    refine ⟨hx,?_⟩
    change position d (inv (embed x)) ∈ oldSet g k r.val
    rwa [←ez,show inv (H z)=z from home.bijOn.invOn_invFunOn.1 (inside hz)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure BoundaryPaths (d N : ℕ) (T : MeshPatch E3) (b : TargetCut T) (H : E3 → E3)
    (embed : MeshPlane → E3) where
  leftRaw : EdgeAt d (N+27)
  rightRaw : EdgeAt d (N+27)
  frame : Frame (T.X.disk b.c) (T.rim b.c) (H '' edgeSet d (N+27) leftRaw) (H '' edgeSet d (N+27) rightRaw)
  corners : frame.q '' fourCorners ⊆ H '' (A d).vertices (N+27)
  left : OldEdge (d+8+(N+27)) (placement d H embed)
  right : OldEdge (d+8+(N+27)) (placement d H embed)
  left_id : left.val=edgeRow d (N+27) leftRaw
  right_id : right.val=edgeRow d (N+27) rightRaw
  left_set : edge _ _ left=clip embed (H '' edgeSet d (N+27) leftRaw)
  right_set : edge _ _ right=clip embed (H '' edgeSet d (N+27) rightRaw)
  keys : Bool → Set (OldEdge (d+8+(N+27)) (placement d H embed))
  full : ∀ u, clip embed (frame.path u) = ⋃ s : keys u, edge _ _ s.val
  separated : Disjoint (clip embed (frame.path false)) (clip embed (frame.path true))
  gates : Disjoint (edge _ _ left) (edge _ _ right)
  rim : frontier square =
    (clip embed (frame.path false) ∪ clip embed (frame.path true)) ∪ (edge _ _ left ∪ edge _ _ right)
  left_read : ∀ x ∈ edge _ _ left, ∃ t ∈ Ioo (0:ℝ) 1, embed x=T.X.arc b.i t
  right_read : ∀ x ∈ edge _ _ right, ∃ t ∈ Ioo (0:ℝ) 1, embed x=T.X.arc b.j t

/-- The chart is an input only to allow composition with the drawing
of the fine faces. No gate, path inclusion, edge IDs or support are inputs. -/
theorem paths_for_chart (d N : ℕ) (T : MeshPatch E3) (b : TargetCut T) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (pv : T.ports ⊆ H '' (A d).vertices N)
    (embed : MeshPlane → E3) (ep : IsPLHomeomorphOn embed square (T.X.disk b.c))
    (rim : embed '' frontier square = T.rim b.c) : Nonempty (BoundaryPaths d N T b H embed) := by
  classical
  let m := N+27
  let k := d+8+m
  let φ := placement d H embed
  obtain ⟨e,f,M,J,old,sep,part,le,ri,corners⟩ := actual_four_paths d N T b H home car gr pv
  have inPath (u : Bool) : M.path u ⊆ T.rim b.c := by
    intro x hx
    apply part.symm.subset
    cases u
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
  have inL : H '' edgeSet d m e ⊆ T.X.disk b.c :=
    fun _ h => T.rim_disk b.c (part.symm.subset (Or.inr (Or.inl h)))
  have inR : H '' edgeSet d m f ⊆ T.X.disk b.c :=
    fun _ h => T.rim_disk b.c (part.symm.subset (Or.inr (Or.inr h)))
  obtain ⟨L,el,ls⟩ := row_in_square d m T H home car b.c embed ep e inL
  obtain ⟨R,er,rs⟩ := row_in_square d m T H home car b.c embed ep f inR
  have indexed (u : Bool) (a : J u) :
      ∃ s : OldEdge k φ, s.val=edgeRow d m a.val ∧ edge k φ s=clip embed (H '' edgeSet d m a.val) := by
    apply row_in_square d m T H home car b.c embed ep a.val
    exact (subset_iUnion (fun i : J u => H '' edgeSet d m i.val) a).trans
      ((old u).symm.subset.trans ((inPath u).trans (T.rim_disk b.c)))
  choose id same equiv using indexed
  let keys (u : Bool) := range (id u)
  have full (u : Bool) : clip embed (M.path u) = ⋃ s : keys u, edge k φ s.val := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨a,ha⟩ := mem_iUnion.mp ((old u).subset hy)
      exact mem_iUnion.mpr ⟨⟨id u a,⟨a,rfl⟩⟩,(equiv u a).symm.subset ⟨hx,ha⟩⟩
    · intro hx
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx
      obtain ⟨a,ea⟩ := s.property
      have hit := (equiv u a).subset (ea.symm ▸ hs)
      exact ⟨hit.1,(old u).symm.subset (mem_iUnion.mpr ⟨a,hit.2⟩)⟩
  have fs : frontier square ⊆ square := square_ball.isPolyhedron.isClosed.frontier_subset
  have allRim : frontier square = clip embed (T.rim b.c) := by
    ext x
    constructor
    · intro hx
      exact ⟨fs hx,rim.subset (mem_image_of_mem embed hx)⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨z,hz,ez⟩ := rim.symm.subset hy
      exact ep.bijOn.injOn (fs hz) hx ez ▸ hz
  have away : Disjoint (H '' edgeSet d m e) (H '' edgeSet d m f) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (opposite_disjoint M.pl M.s) (M.left.subset hx) (M.right.subset hy)
  refine ⟨⟨e,f,M,corners,L,R,el,er,ls,rs,keys,full,
    disjoint_left.mpr (fun _ hx hy => disjoint_left.mp sep hx.2 hy.2),
    disjoint_left.mpr (fun _ hx hy => disjoint_left.mp away (ls.subset hx).2 (rs.subset hy).2),?_,?_,?_⟩⟩
  · refine allRim.trans ((congrArg (clip embed) part).trans ?_)
    rw [ls,rs]
    ext x
    simp only [clip,mem_inter_iff,mem_preimage,mem_union]
    tauto
  · intro x hx
    obtain ⟨t,ht,et⟩ := le (ls.subset hx).2
    exact ⟨t,ht,et.symm⟩
  · intro x hx
    obtain ⟨t,ht,et⟩ := ri (rs.subset hx).2
    exact ⟨t,ht,et.symm⟩

/-- The two complementary edge families and both gates now have actual
support in the very same plane as all fine cells, graph and ports. -/
theorem actual (d N : ℕ) (T : MeshPatch E3) (b : TargetCut T) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (pv : T.ports ⊆ H '' (A d).vertices N) :
    ∃ (embed : MeshPlane → E3) (draw : E3 → MeshPlane),
      IsPLHomeomorphOn embed square (T.X.disk b.c) ∧ embed '' frontier square=T.rim b.c ∧
      IsPLHomeomorphOn draw (regionalPatch d (N+27+9) T H b.c).carrier square ∧
      (⋃ w : Region d (N+27+9) T H b.c, draw '' body w.val.val)=square ∧
      (∀ w : Region d (N+27+9) T H b.c, IsPLBall 2 (draw '' body w.val.val) ∧
        frontier (draw '' body w.val.val)=draw '' (skel 2 ∩ body w.val.val) ∧
        Disjoint (interior (draw '' body w.val.val)) (draw '' (regionalPatch d (N+27+9) T H b.c).graph)) ∧
      embed '' (draw '' (regionalPatch d (N+27+9) T H b.c).graph)=T.X.disk b.c ∩ H '' (A d).skeleton (N+27+9) ∧
      embed '' (draw '' (regionalPatch d (N+27+9) T H b.c).ports)=T.X.disk b.c ∩ H '' (A d).vertices (N+27+9) ∧
      (∀ w : Region d (N+27+9) T H b.c, embed '' (draw '' body w.val.val)=H '' (A d).closedFace (N+27+9) w.val) ∧
      Nonempty (BoundaryPaths d N T b H embed) ∧
      ∃ support : Parent → MeshPlane → Set MeshPlane,
        (∀ w : Region d (N+27+9) T H b.c, ∃ p : Parent, draw '' body w.val.val ⊆ regionalBody g ((d+8+(N+27))+9) square (placement d H embed) p ∧
          ∃ v, ∀ x ∈ draw '' body w.val.val, v ∈ support p x) ∧
        ∀ p (s : OldEdge (d+8+(N+27)) (placement d H embed)) x, x ∈ regionalBody g ((d+8+(N+27))+9) square (placement d H embed) p → x ∈ edge (d+8+(N+27)) (placement d H embed) s → support p x ⊆ edge (d+8+(N+27)) (placement d H embed) s := by
  obtain ⟨embed,draw,ep,rim,dp,cover,faces,graph,verts,cells,_,_,_,_,support⟩ :=
    actual_cut_drawing d N T b H home car gr pv
  exact ⟨embed,draw,ep,rim,dp,cover,faces,graph,verts,cells,
    paths_for_chart d N T b H home car gr pv embed ep rim,support⟩

end RauzyN4.R148RegionalFourPathSupport
