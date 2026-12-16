import RauzyN4.R148SelectedWordEndpoints
import RauzyN4.PlanarOriginalGateKnotIncidence
import RauzyN4.PlanarConsistentBoundaryRun

/-! The actual singly occurring regional darts run coherently across an entire
side of the same physical gate square. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalSignedGateChain

open PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels PlanarOriginalSideGate
open PlanarOriginalRegionalTrace PlanarOriginalGateSquare PlanarSharedEdgeSectors
open R148RegionalFourPathSupport R148RegionalWallDrawing R148LiteralFrameRealization
open BingLiteralPLFrameRealization BingPhysicalColouredTileTransport R148ActualSphereCompactification
open PlanarOriginalGlobalPatch (skel body)
open PlanarOriginalEndpointPlacement (drawingPoint)
open PlanarOriginalBoundaryFlags (wholeEdge)
open PlanarOriginalOrderedGateSides (Ordered)
open PlanarOriginalGateKnotIncidence (image_index enumerated only_adjacent)
open PlanarOriginalBoundaryBalance (Single head)
open R148SelectedWordEndpoints (Census)

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

variable {d N : ℕ} {T : MeshPatch E3} {b : TargetCut T} {H : E3 → E3} {embed : MeshPlane → E3}

def rawKnot (Q : BoundaryPaths d N T b H embed) {s : SquareSide} (O : Ordered Q s)
    (i : Fin (O.word.n+1)) : E3 :=
  PlanarOriginalOrderedGateSides.raw Q s (O.word.knot i)

def placedWords {V F I : Type} (w : PolygonWords V F I) (p : V → E3) : PolygonWords E3 F I where
  size := w.size
  start a := p (w.start a)
  edge := w.edge
  two := w.two
  opposed := fun ne eq => ⟨congrArg p (w.opposed ne eq).1,congrArg p (w.opposed ne eq).2⟩

structure Flags (C : Census d (N+36) T H b.c) (Q : BoundaryPaths d N T b H embed)
    {s : SquareSide} (O : Ordered Q s) where
  dart : Fin O.word.n → WordDart C.w.size
  injective : Function.Injective dart
  row : ∀ i, C.w.edge (dart i)=O.index i
  single : ∀ i, Single C.w (dart i)
  direction :
    (∀ i, drawingPoint (C.w.start (dart i))=rawKnot Q O i.castSucc ∧
      drawingPoint (head C.w (dart i))=rawKnot Q O i.succ) ∨
    (∀ i, drawingPoint (C.w.start (dart i))=rawKnot Q O i.succ ∧
      drawingPoint (head C.w (dart i))=rawKnot Q O i.castSucc)

private theorem rim_point (Q : BoundaryPaths d N T b H embed) (s : SquareSide)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : PlanarOriginalOrderedGateSides.arc Q s t∈T.rim b.c :=
  Q.frame.boundary.symm.subset (mem_iUnion.mpr ⟨s,((boundaryGraph Q.frame.q Q.frame.pl).chart s).bijOn.mapsTo ht⟩)

private theorem knot_unit {Q : BoundaryPaths d N T b H embed} {s : SquareSide}
    (O : Ordered Q s) (i : Fin (O.word.n+1)) : O.word.knot i∈Icc (0:ℝ) 1 :=
  ⟨O.word.first ▸ O.word.strict.monotone (Fin.zero_le i),
    O.word.last ▸ O.word.strict.monotone (Fin.le_last i)⟩

private theorem lands (Q : BoundaryPaths d N T b H embed) (car : T.carrier=(A d).carrier)
    (s : SquareSide) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    PlanarOriginalOrderedGateSides.arc Q s t∈(A d).carrier :=
  car.subset (subset_iUnion T.X.disk b.c (T.rim_disk b.c (rim_point Q s ht)))

set_option maxRecDepth 4000 in
theorem rawKnot_injective (Q : BoundaryPaths d N T b H embed)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    {s : SquareSide} (O : Ordered Q s) : Function.Injective (rawKnot Q O) := by
  intro i k eq
  apply O.word.strict.injective
  apply ((boundaryGraph Q.frame.q Q.frame.pl).chart s).bijOn.injOn (knot_unit O i) (knot_unit O k)
  exact home.symm.bijOn.injOn (lands Q car s (knot_unit O i)) (lands Q car s (knot_unit O k))
    ((toRaw d (N+36)).injective eq)

private theorem knot_low (Q : BoundaryPaths d N T b H embed) {s : SquareSide} (O : Ordered Q s)
    (i : Fin (O.word.n+1)) : rawKnot Q O i∈skel 1 := by
  letI := PlanarOriginalWallRegions.finite_wall_faces g d (N+36)
  apply PlanarOriginalGlobalPatch.patch_ports (fun f : WallFace g d (N+36) => f.val) Subtype.val_injective
  exact (O.word.allVertices _ (knot_unit O i)).mpr ⟨i,rfl⟩

set_option maxRecDepth 4000 in
theorem knot_through (Q : BoundaryPaths d N T b H embed)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    {s : SquareSide} (O : Ordered Q s) (i : Fin (O.word.n+1)) (e : Row 1)
    (inside : rawKnot Q O i∈body e) :
    PlanarOriginalOrderedGateSides.arc Q s (O.word.knot i) ∈ H '' wholeEdge d (N+36) e := by
  let x := Function.invFunOn H (A d).carrier (PlanarOriginalOrderedGateSides.arc Q s (O.word.knot i))
  refine ⟨x,?_,home.bijOn.invOn_invFunOn.2 (lands Q car s (knot_unit O i))⟩
  have co : planeEuclideanHomeomorph.symm (toRaw d (N+36) x) =
      R148ActualStoppedHierarchy.level g (d+8+(N+36)) (position d x) :=
    planeEuclideanHomeomorph.symm_apply_apply _
  change e.val ⊆ name 3 (planeEuclideanHomeomorph.symm (toRaw d (N+36) x)) at inside
  change e.val ⊆ name 3 (R148ActualStoppedHierarchy.level g (d+8+(N+36)) (position d x))
  rwa [co] at inside

/-- The input Census and all four ordered sides are taken from one chosen
regional layout. No hypothesis about signed endpoints or adjacent flags is needed. -/
theorem actual (C : Census d (N+36) T H b.c) (Q : BoundaryPaths d N T b H embed)
    (O : ∀ t, Ordered Q t) (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier)
    (car : T.carrier=(A d).carrier) (s : SquareSide) : Nonempty (Flags C Q (O s)) := by
  classical
  let W := (O s).word
  let v := rawKnot Q (O s)
  letI := C.finiteF
  letI := Fintype.ofFinite C.F
  have vi : Function.Injective v := rawKnot_injective Q home car (O s)
  have on (i : Fin W.n) : H '' wholeEdge d (N+36) ((O s).index i).val ⊆ T.rim b.c := by
    rw [←image_index (O s) i]
    rintro _ ⟨t,ht,rfl⟩
    exact rim_point Q s ⟨(knot_unit (O s) i.castSucc).1.trans ht.1,
      ht.2.trans (knot_unit (O s) i.succ).2⟩
  have chooseDart (i : Fin W.n) :
      ∃ a : WordDart C.w.size, C.w.edge a=(O s).index i ∧ Single C.w a := by
    let e := (O s).index i
    obtain ⟨f,hf⟩ := e.property
    have rim : (regionalPatch d (N+36) T H b.c).rims (C.idx.symm (C.idx f)) e := by
      rw [Equiv.symm_apply_apply]
      exact hf
    obtain ⟨k,eq,_⟩ := (C.unique (C.idx f) e).mp rim
    exact ⟨⟨C.idx f,k⟩,eq,(C.boundary _).mpr (eq.symm ▸ on i)⟩
  choose a row single using chooseDart
  have ai : Function.Injective a := fun i k e =>
    (O s).injective ((row i).symm.trans ((congrArg C.w.edge e).trans (row k)))
  let P := placedWords C.w drawingPoint
  have ends (i : Fin W.n) :
      (P.start (a i)=v i.castSucc ∧ head P (a i)=v i.succ) ∨
      (P.start (a i)=v i.succ ∧ head P (a i)=v i.castSucc) := by
    have little : i.castSucc < i.succ := by
      change i.val < i.val + 1
      omega
    have weak := W.strict.monotone little.le
    have both (l : Fin (W.n+1)) (inI : W.knot l∈Icc (W.knot i.castSucc) (W.knot i.succ)) :
        v l ∈ ({P.start (a i),head P (a i)} : Set E3) := by
      apply (C.endpoints (a i)).1.subset
      refine ⟨knot_low Q (O s) l,?_⟩
      rw [row i,(O s).row i]
      exact (W.whole i).subset ⟨W.knot l,inI,rfl⟩
    have left := both i.castSucc ⟨le_rfl,weak⟩
    have right := both i.succ ⟨weak,le_rfl⟩
    have ne := vi.ne little.ne
    rcases left with l|l <;> rcases right with r|r
    · exact (ne (l.trans r.symm)).elim
    · exact Or.inl ⟨l.symm,r.symm⟩
    · exact Or.inr ⟨r.symm,l.symm⟩
    · exact (ne (l.trans r.symm)).elim
  have rest (i k : Fin W.n) (adj : i.val+1=k.val) (z : WordDart P.size)
      (one : Single P z) (ni : z≠a i) (nk : z≠a k) :
      P.start z≠v i.succ ∧ head P z≠v i.succ := by
    have no : v i.succ ∉ body (C.w.edge z).val := by
      intro hit
      have pick := only_adjacent Q O home.bijOn.injOn s i k adj (C.w.edge z)
        ((C.boundary z).mp one) (knot_through Q home car (O s) i.succ _ hit)
      exact pick.elim (fun e => ni (single i z (e.trans (row i).symm)))
        (fun e => nk (single k z (e.trans (row k).symm)))
    have point (y : E3) (hy : y∈({P.start z,head P z} : Set E3)) : y∈body (C.w.edge z).val :=
      ((C.endpoints z).1.symm.subset hy).2
    exact ⟨fun h => no (h ▸ point (P.start z) (by simp)),fun h => no (h ▸ point (head P z) (by simp))⟩
  exact ⟨⟨a,ai,row,single,PlanarConsistentBoundaryRun.uniform_direction P W.nonempty
    v vi a ai single ends rest⟩⟩

/-- Every remaining single flag lies on a different entire side of the same
physical square. This is the input for the top, left and right alternatives. -/
theorem off_side (C : Census d (N+36) T H b.c) (Q : BoundaryPaths d N T b H embed)
    (O : ∀ t, Ordered Q t) (s : SquareSide) (F : Flags C Q (O s))
    (inj : InjOn H (A d).carrier) (a : WordDart C.w.size) (one : Single C.w a)
    (outside : ∀ i, a≠F.dart i) :
    ∃ (t : SquareSide) (i : Fin (O t).word.n), t≠s ∧ (O t).index i=C.w.edge a ∧
      H '' wholeEdge d (N+36) (C.w.edge a).val ⊆ Q.frame.q '' side t := by
  obtain ⟨t,i,eq⟩ := enumerated Q O inj (C.w.edge a) ((C.boundary a).mp one)
  have ne : t≠s := by
    rintro rfl
    exact outside i (F.single i a (eq.symm.trans (F.row i).symm))
  refine ⟨t,i,ne,eq,?_⟩
  rw [←eq,←image_index (O t) i]
  rintro _ ⟨u,hu,rfl⟩
  exact ((boundaryGraph Q.frame.q Q.frame.pl).chart t).bijOn.mapsTo
    ⟨(knot_unit (O t) i.castSucc).1.trans hu.1,hu.2.trans (knot_unit (O t) i.succ).2⟩

end RauzyN4.PlanarOriginalSignedGateChain
