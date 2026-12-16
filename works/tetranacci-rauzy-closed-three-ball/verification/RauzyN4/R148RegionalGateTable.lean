import RauzyN4.R148SignedRegionalCells

/-! Assemble the signed regional polygon census, its actual bottom path
and its geometric support into the original ReadCut record. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148RegionalGateTable
open Coloured PlanarMesh PlanarOriginalGlobalPatch PlanarOriginalWallLevels
open PlanarOriginalFixedReference PlanarOriginalSideGate PlanarOriginalBoundaryBalance
open PlanarOriginalRegionalSupport PlanarOriginalEndpointPlacement
open R148RegionalWallDrawing R148PlanarRestartGeometry R148PlanarRestartSupport
open R148RegionalFourPathSupport R148CoherentRegionalDrawing R148SignedRegionalCells
open BingPolygonWordsUsedVertices BingLiteralPLFrameRealization BingPhysicalColouredTileTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {d N : ℕ} {T : MeshPatch E3} {b : TargetCut T} {H : E3 → E3}

structure Bottom (D : Layout d N T b H) {F : Type} (w : PolygonWords Z4 F (patchAt d N T b H).I) where
  path : Bool
  n : ℕ
  positive : 0<n
  dart : Fin n → WordDart w.size
  injective : Function.Injective dart
  single : ∀ i, Single w (dart i)
  knot : Fin (n+1) → Z4
  tail : ∀ i, w.start (dart i)=knot i.castSucc
  head : ∀ i, w.start (wordNext w.size (dart i))=knot i.succ
  first : physical d (N+36) H (knot 0) ∈ H '' edgeSet d (N+27) D.paths.leftRaw
  last : physical d (N+36) H (knot (Fin.last n)) ∈ H '' edgeSet d (N+27) D.paths.rightRaw
  along : ∀ i, physical d (N+36) H (w.start (dart i)) ∈ D.paths.frame.path path
  rest : ∀ a, a ∉ range dart → Single w a →
    physical d (N+36) H (w.start a) ∈ D.paths.frame.path (!path) ∨
    (physical d (N+36) H (w.start a) ∈ H '' edgeSet d (N+27) D.paths.leftRaw ∧
      physical d (N+36) H (w.start (wordNext w.size a)) ∈ H '' edgeSet d (N+27) D.paths.leftRaw) ∨
    (physical d (N+36) H (w.start a) ∈ H '' edgeSet d (N+27) D.paths.rightRaw ∧
      physical d (N+36) H (w.start (wordNext w.size a)) ∈ H '' edgeSet d (N+27) D.paths.rightRaw)

private theorem knot_used {D : Layout d N T b H} {F : Type} {w : PolygonWords Z4 F (patchAt d N T b H).I}
    (B : Bottom D w) (i : Fin (B.n+1)) : B.knot i ∈ range w.start := by
  by_cases hi : i.val<B.n
  · let t : Fin B.n := ⟨i.val,hi⟩
    exact ⟨B.dart t,(B.tail t).trans (congrArg B.knot (Fin.ext rfl))⟩
  · have hn := B.positive
    let t : Fin B.n := ⟨B.n-1,by omega⟩
    have ti : t.succ=i := Fin.ext (by have := i.isLt; change B.n-1+1=i.val; omega)
    exact ⟨wordNext w.size (B.dart t),(B.head t).trans (congrArg B.knot ti)⟩

theorem of_bottom (D : Layout d N T b H) {F : Type} [Finite F]
    {idx : Region d (N+36) T H b.c ≃ F} {w : PolygonWords Z4 F (patchAt d N T b H).I}
    (U : Facts (b := b) F idx w) (B : Bottom D w) :
    Nonempty (ReadCut b H ((A d).skeleton (N+36)) ((A d).vertices (N+36))) := by
  classical
  let P := patchAt d N T b H
  let Q := D.paths
  let k := d+8+(N+27)
  let φ := placement d H D.embed
  let W := usedWords w
  let K := D.draw '' P.graph
  let cell (f : F) := D.draw '' body (idx.symm f).val.val
  let side (a : WordDart w.size) := D.draw '' P.X.side (w.edge a)
  let put : UsedVertex w → MeshPlane := place D
  let vv (i : Fin (B.n+1)) : UsedVertex w := ⟨B.knot i,knot_used B i⟩
  obtain ⟨key,tbl,ki,kj,tail,head,face,rimID,mate,fixed⟩ :=
    make_disk_darts_from_face_words W.size W.start W.edge W.two W.opposed B.dart B.injective B.single vv
      (fun i => Subtype.ext (B.tail i)) (fun i => Subtype.ext (B.head i))
  obtain ⟨p,hp⟩ := square_ball
  have qr : p '' stdSimplexBoundary 2=frontier square := hp.image_stdSimplexBoundary_eq_frontier (n := 1)
  have sidePL (a : WordDart w.size) :
      IsPLHomeomorphOn (D.draw ∘ P.X.arc (w.edge a)) (Icc (0:ℝ) 1) (side a) :=
    (P.X.arc_pl _).trans (D.dp.restrict
      ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (P.X.arc_pl _)).isPolyhedron (side_carrier P _))
  let Y : DrawnDisk MeshPlane tbl := {
    disk := square
    rim := frontier square
    skeleton := K
    chart := p
    chart_pl := hp
    chart_rim := qr
    place := put
    cell := cell
    side := fun i => side (key i)
    vertex_mem := place_skeleton D U
    skeleton_sub := image_subset_iff.mpr (fun _ hx => D.dp.bijOn.mapsTo (P.graph_carrier hx))
    side_poly := fun i => ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (sidePL (key i))).isPolyhedron
    side_conn := by
      intro i
      rw [←(sidePL (key i)).image_eq]
      exact isPreconnected_Icc.image _ (sidePL (key i)).isPiecewiseAffineOn.continuousOn
    tail_mem := by
      intro i
      rw [tail]
      exact mem_image_of_mem D.draw (raw_tail U (key i)).2
    head_mem := by
      intro i
      rw [head]
      exact mem_image_of_mem D.draw (raw_head U (key i))
    side_sub := fun i => image_mono (subset_iUnion P.X.side (w.edge (key i)))
    side_cell := by
      intro i
      rw [face]
      exact image_mono (fun x hx => (U.uses (key i)).trans hx)
    same_side := by
      intro i _
      change side (key (.inr i))=side (key (.inr (tbl.mate i)))
      rw [kj i,kj (tbl.mate i)]
      exact congrArg (fun e => D.draw '' P.X.side e) (mate i).symm
    internal_rim := by
      intro i moved y hy hr
      rw [kj] at hy
      rw [tail,head,kj]
      exact internal_rim D U i.val (fun h => moved ((fixed i).mpr h)) hy hr
  }
  have cover : (⋃ f, cell f)=square := by
    rw [←D.cover]
    ext x
    constructor
    · intro hx
      obtain ⟨f,hf⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨idx.symm f,hf⟩
    · intro hx
      obtain ⟨v,hv⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨idx v,by simpa [cell] using hv⟩
  have border : frontier square =
      (clip D.embed (Q.frame.path B.path) ∪ clip D.embed (Q.frame.path (!B.path))) ∪
        (edge k φ Q.left ∪ edge k φ Q.right) := by
    cases eq : B.path
    · exact Q.rim
    · simpa only [Bool.not_true,union_comm (clip D.embed (Q.frame.path true)) (clip D.embed (Q.frame.path false))]
        using Q.rim
  have sep : Disjoint (clip D.embed (Q.frame.path B.path)) (clip D.embed (Q.frame.path (!B.path))) := by
    cases B.path
    · exact Q.separated
    · exact Q.separated.symm
  have clipMem (v : UsedVertex w) (S : Set E3) (h : physical d (N+36) H v.val ∈ S) :
      put v∈clip D.embed S := by
    refine ⟨place_square D U v,?_⟩
    change D.embed (place D v) ∈ S
    rw [placed D U v]
    exact h
  have leftMem (v : UsedVertex w) (h : physical d (N+36) H v.val∈H '' edgeSet d (N+27) Q.leftRaw) :
      put v∈edge k φ Q.left := Q.left_set.symm.subset (clipMem v _ h)
  have rightMem (v : UsedVertex w) (h : physical d (N+36) H v.val∈H '' edgeSet d (N+27) Q.rightRaw) :
      put v∈edge k φ Q.right := Q.right_set.symm.subset (clipMem v _ h)
  let tab : GateFrame (UsedVertex w) F (OtherDart B.dart) Parent (OldEdge k φ) B.n := {
    darts := tbl
    drawing := Y
    faces := fun f => (D.cells (idx.symm f)).1
    cover := cover
    outsideOpen := fun f => (D.cells (idx.symm f)).2.2
    body := regionalBody g (k+9) square φ
    support := D.support
    parent := fun f => D.parent (idx.symm f)
    oldEdge := edge k φ
    inEdge := D.onEdge
    bottomEdges := Q.keys B.path
    topEdges := Q.keys (!B.path)
    A := clip D.embed (Q.frame.path B.path)
    B := clip D.embed (Q.frame.path (!B.path))
    Aeq := Q.full B.path
    Beq := Q.full (!B.path)
    L := edge k φ Q.left
    R := edge k φ Q.right
    separated := sep
    gates := Q.gates
    left := fun _ h => border.symm.subset (Or.inr (Or.inl h))
    right := fun _ h => border.symm.subset (Or.inr (Or.inr h))
    border := border.subset
    first := by
      change put (tbl.rim 0) ∈ edge k φ Q.left
      rw [rimID]
      exact leftMem _ B.first
    last := by
      change put (tbl.rim (Fin.last B.n)) ∈ edge k φ Q.right
      rw [rimID]
      exact rightMem _ B.last
    bottom := by
      intro i
      change put (tbl.tail (.inl i)) ∈ clip D.embed (Q.frame.path B.path)
      rw [tail,ki]
      exact clipMem _ _ (B.along i)
    boundary := by
      intro i eq
      change put (tbl.tail (.inr i)) ∈ clip D.embed (Q.frame.path (!B.path)) ∨
        (put (tbl.tail (.inr i)) ∈ edge k φ Q.left ∧ put (tbl.head (.inr i)) ∈ edge k φ Q.left) ∨
        (put (tbl.tail (.inr i)) ∈ edge k φ Q.right ∧ put (tbl.head (.inr i)) ∈ edge k φ Q.right)
      rw [tail (.inr i),head (.inr i),kj i]
      rcases B.rest i.val i.property ((fixed i).mp eq) with h|h|h
      · exact Or.inl (clipMem _ _ h)
      · exact Or.inr (Or.inl ⟨leftMem _ h.1,leftMem _ h.2⟩)
      · exact Or.inr (Or.inr ⟨rightMem _ h.1,rightMem _ h.2⟩)
  }
  exact ⟨{
    V := UsedVertex w
    F := F
    J := OtherDart B.dart
    P := Parent
    OldEdge := OldEdge k φ
    fF := inferInstance
    fJ := Fintype.ofFinite _
    n := B.n
    table := tab
    embed := D.embed
    pl := D.ep
    rim := D.rim
    skel := D.graph.subset.trans inter_subset_right
    vert := place_deep D U
    left := Q.left_read
    right := Q.right_read
  }⟩

end RauzyN4.R148RegionalGateTable
