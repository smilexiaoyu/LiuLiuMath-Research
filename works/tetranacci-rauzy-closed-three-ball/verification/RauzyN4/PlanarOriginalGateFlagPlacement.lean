import RauzyN4.PlanarOriginalSignedGateChain
import RauzyN4.R148SignedRegionalCells

/-! Pointwise knot placement and entire-side alternatives in the single
regional chart used for this particular edit. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalGateFlagPlacement
open PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels PlanarOriginalRegionalTrace
open PlanarOriginalGateSquare PlanarSharedEdgeSectors PlanarOriginalOrderedGateSides
open PlanarOriginalSignedGateChain R148RegionalFourPathSupport R148CoherentRegionalDrawing
open R148RegionalWallDrawing R148PlanarRestartGeometry R148SelectedWordEndpoints
open Coloured R148SteppedSurfaceProjection PlanarOriginalRegionalSupport
open PlanarOriginalSideGate BingPhysicalColouredTileTransport PlanarOriginalEndpointPlacement
open PlanarOriginalBoundaryBalance (Single head)
open R148PlanarRestartSupport (edge)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {d N : ℕ} {T : MeshPatch E3} {b : TargetCut T} {H : E3 → E3}
variable (D : Layout d N T b H)

def drawEdge (e : (patchAt d N T b H).I) : Set MeshPlane :=
  D.draw '' (patchAt d N T b H).X.side e

theorem knot_carrier {s : SquareSide} (O : Ordered D.paths s) (i : Fin (O.word.n+1)) :
    rawKnot D.paths O i ∈ (patchAt d N T b H).carrier := by
  let W := O.word
  have onPart (k : Fin W.n) (l : Fin (W.n+1))
      (within : W.knot l ∈ Icc (W.knot k.castSucc) (W.knot k.succ)) :
      rawKnot D.paths O l ∈ (patchAt d N T b H).carrier := by
    apply side_carrier (patchAt d N T b H) (O.index k)
    change rawKnot D.paths O l ∈ PlanarOriginalGlobalPatch.body (O.index k).val
    rw [O.row k]
    exact (W.whole k).subset ⟨W.knot l,within,rfl⟩
  have le (k : Fin W.n) : W.knot k.castSucc ≤ W.knot k.succ :=
    W.strict.monotone (show k.castSucc≤k.succ by change k.val≤k.val+1; omega)
  refine Fin.cases ?_ (fun k => onPart k k.succ ⟨le k,le_rfl⟩) i
  let k : Fin W.n := ⟨0,W.nonempty⟩
  have zero : k.castSucc=0 := Fin.ext rfl
  exact zero ▸ onPart k k.castSucc ⟨le_rfl,le k⟩

private theorem knot_param {s : SquareSide} (O : Ordered D.paths s) (i : Fin (O.word.n+1)) :
    O.word.knot i∈Icc (0:ℝ) 1 :=
  ⟨O.word.first ▸ O.word.strict.monotone (Fin.zero_le i),
    O.word.last ▸ O.word.strict.monotone (Fin.le_last i)⟩

set_option maxRecDepth 4000 in
private theorem rawKnot_eq {embed : MeshPlane → E3}
    (Q : BoundaryPaths d N T b H embed) {s : SquareSide} (O : Ordered Q s)
    (i : Fin (O.word.n+1)) :
    rawKnot Q O i = (toRaw d (N+36))
      (Function.invFunOn H (A d).carrier (arc Q s (O.word.knot i))) := by
  unfold rawKnot PlanarOriginalOrderedGateSides.raw
  rfl

private theorem map_symm_apply_apply {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : X → Z) (x : X) :
    f (e.symm (e x)) = f x := by
  exact congrArg f (e.symm_apply_apply x)

set_option maxRecDepth 4000 in
theorem physical_knot (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier)
    (car : T.carrier=(A d).carrier) {s : SquareSide} (O : Ordered D.paths s)
    (i : Fin (O.word.n+1)) :
    D.embed (D.draw (rawKnot D.paths O i))=arc D.paths s (O.word.knot i) := by
  let u := O.word.knot i
  have rim : arc D.paths s u∈T.rim b.c := D.paths.frame.boundary.symm.subset
    (mem_iUnion.mpr ⟨s,((boundaryGraph D.paths.frame.q D.paths.frame.pl).chart s).bijOn.mapsTo (knot_param D O i)⟩)
  have h := car.subset (subset_iUnion T.X.disk b.c (T.rim_disk b.c rim))
  calc
    _ = H ((toRaw d (N+36)).symm (rawKnot D.paths O i)) := pointwise_toRaw D (knot_carrier D O i)
    _ = H ((toRaw d (N+36)).symm ((toRaw d (N+36))
        (Function.invFunOn H (A d).carrier (arc D.paths s (O.word.knot i))))) :=
      congrArg (fun y : E3 => H ((toRaw d (N+36)).symm y)) (rawKnot_eq D.paths O i)
    _ = H (Function.invFunOn H (A d).carrier (arc D.paths s (O.word.knot i))) :=
      @map_symm_apply_apply E3 E3 E3 _ _ (toRaw d (N+36)) H
        (Function.invFunOn H (A d).carrier (arc D.paths s (O.word.knot i)))
    _ = arc D.paths s u := home.bijOn.invOn_invFunOn.2 h

theorem knot_side (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier)
    (car : T.carrier=(A d).carrier) {s : SquareSide} (O : Ordered D.paths s)
    (i : Fin (O.word.n+1)) :
    D.draw (rawKnot D.paths O i) ∈ clip D.embed (D.paths.frame.q '' side s) := by
  refine ⟨D.dp.bijOn.mapsTo (knot_carrier D O i),?_⟩
  change D.embed (D.draw (rawKnot D.paths O i))∈D.paths.frame.q '' side s
  rw [physical_knot D home car O i]
  exact ((boundaryGraph D.paths.frame.q D.paths.frame.pl).chart s).bijOn.mapsTo (knot_param D O i)

def endIndex (n : ℕ) : Bool → Fin (n+1)
  | false => 0
  | true => Fin.last n

private theorem param_end {s : SquareSide} (O : Ordered D.paths s) (f : Bool) :
    O.word.knot (endIndex O.word.n f)=portParam f := by
  cases f
  · exact O.word.first
  · exact O.word.last

/-- The end belonging to the left gate is whichever end the same physical
square specifies. The right end uses the opposite Boolean. -/
theorem gate_ends (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier)
    (car : T.carrier=(A d).carrier) (k : Bool) (O : Ordered D.paths (transverse D.paths.frame.s k)) :
    D.draw (rawKnot D.paths O (endIndex O.word.n D.paths.frame.s.2))∈edge _ _ D.paths.left ∧
    D.draw (rawKnot D.paths O (endIndex O.word.n (!D.paths.frame.s.2)))∈edge _ _ D.paths.right := by
  have eq (f : Bool) : D.embed (D.draw (rawKnot D.paths O (endIndex O.word.n f)))=
      arc D.paths (transverse D.paths.frame.s k) (portParam f) :=
    (physical_knot D home car O _).trans (congrArg (arc D.paths _) (param_end D O f))
  have ends := path_ends D.paths k
  rw [D.paths.left_set,D.paths.right_set]
  constructor
  · refine ⟨D.dp.bijOn.mapsTo (knot_carrier D O _),?_⟩
    change D.embed (D.draw (rawKnot D.paths O (endIndex O.word.n D.paths.frame.s.2))) ∈
      H '' edgeSet d (N+27) D.paths.leftRaw
    rw [eq D.paths.frame.s.2]
    exact ends.1
  · refine ⟨D.dp.bijOn.mapsTo (knot_carrier D O _),?_⟩
    change D.embed (D.draw (rawKnot D.paths O (endIndex O.word.n (!D.paths.frame.s.2)))) ∈
      H '' edgeSet d (N+27) D.paths.rightRaw
    rw [eq (!D.paths.frame.s.2)]
    exact ends.2

private theorem other_sides (s t : SquareSide) (ne : t≠transverse s false) :
    t=transverse s true ∨ t=s ∨ t=opposite s := by
  rcases s with ⟨u,v⟩
  rcases t with ⟨w,z⟩
  cases u <;> cases v <;> cases w <;> cases z <;> simp_all [transverse,opposite]

/-- The whole closed drawn edge, with both endpoints, lies in a *single*
one of the three other frame sides. The edge id, chart and deep level
are precisely those already used to draw the cells and support. -/
theorem other_placement (C : Census d (N+36) T H b.c) (O : ∀ t, Ordered D.paths t)
    (F : Flags C D.paths (O (transverse D.paths.frame.s false)))
    (inj : InjOn H (A d).carrier) (a : WordDart C.w.size) (one : Single C.w a)
    (outside : ∀ i, a≠F.dart i) :
    drawEdge D (C.w.edge a) ⊆ clip D.embed (D.paths.frame.path true) ∨
    drawEdge D (C.w.edge a) ⊆ edge _ _ D.paths.left ∨
    drawEdge D (C.w.edge a) ⊆ edge _ _ D.paths.right := by
  obtain ⟨t,i,ne,eq,whole⟩ := off_side C D.paths O _ F inj a one outside
  have full : D.embed '' drawEdge D (C.w.edge a) =
      H '' PlanarOriginalBoundaryFlags.wholeEdge d (N+36) (C.w.edge a).val := by
    rw [←eq]
    exact (ordered_side D t (O t) i).trans (PlanarOriginalGateKnotIncidence.image_index (O t) i)
  have placed : drawEdge D (C.w.edge a) ⊆ clip D.embed (D.paths.frame.q '' side t) := by
    intro y hy
    refine ⟨?_,whole (full.subset (mem_image_of_mem D.embed hy))⟩
    obtain ⟨x,hx,rfl⟩ := hy
    exact D.dp.bijOn.mapsTo (side_carrier (patchAt d N T b H) (C.w.edge a) hx)
  rcases other_sides D.paths.frame.s t ne with rightTop|left|right
  · refine Or.inl ?_
    change drawEdge D (C.w.edge a) ⊆
      clip D.embed (D.paths.frame.q '' side (transverse D.paths.frame.s true))
    rw [←rightTop]
    exact placed
  · refine Or.inr (Or.inl ?_)
    rw [D.paths.left_set,D.paths.frame.left]
    exact left ▸ placed
  · refine Or.inr (Or.inr ?_)
    rw [D.paths.right_set,D.paths.frame.right]
    exact right ▸ placed

/-- Endpoint form for a possibly reversed face word. Only the edge-label
equality comes from the reindexing; the geometric classification is the
whole-edge statement just proved. -/
theorem other_endpoints (C : Census d (N+36) T H b.c) (O : ∀ t, Ordered D.paths t)
    (F : Flags C D.paths (O (transverse D.paths.frame.s false)))
    (inj : InjOn H (A d).carrier) (a : WordDart C.w.size) (one : Single C.w a)
    (outside : ∀ i, a≠F.dart i) {V : Type} {idx : Region d (N+36) T H b.c ≃ V}
    {w : PolygonWords Z4 V (patchAt d N T b H).I}
    (U : R148SignedRegionalCells.Facts V idx w) (z : WordDart w.size) (same : w.edge z=C.w.edge a) :
    D.draw (drawingPoint (w.start z)) ∈ clip D.embed (D.paths.frame.path true) ∨
    (D.draw (drawingPoint (w.start z)) ∈ edge _ _ D.paths.left ∧
      D.draw (drawingPoint (head w z)) ∈ edge _ _ D.paths.left) ∨
    (D.draw (drawingPoint (w.start z)) ∈ edge _ _ D.paths.right ∧
      D.draw (drawingPoint (head w z)) ∈ edge _ _ D.paths.right) := by
  have tail : D.draw (drawingPoint (w.start z))∈drawEdge D (C.w.edge a) :=
    same ▸ mem_image_of_mem D.draw (R148SignedRegionalCells.raw_tail U z).2
  have hd : D.draw (drawingPoint (head w z))∈drawEdge D (C.w.edge a) :=
    same ▸ mem_image_of_mem D.draw (R148SignedRegionalCells.raw_head U z)
  rcases other_placement D C O F inj a one outside with h|h|h
  · exact Or.inl (h tail)
  · exact Or.inr (Or.inl ⟨h tail,h hd⟩)
  · exact Or.inr (Or.inr ⟨h tail,h hd⟩)

end RauzyN4.PlanarOriginalGateFlagPlacement
