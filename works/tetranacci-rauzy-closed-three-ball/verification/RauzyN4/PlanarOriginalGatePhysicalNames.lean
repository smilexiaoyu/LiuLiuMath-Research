import RauzyN4.PlanarOriginalGateFlagPlacement

/-! Boundary flags in the original physical coordinates of
R148RegionalGateTable.Bottom. -/
noncomputable section
open Set DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalGatePhysicalNames
open Coloured PlanarMesh R148SteppedSurfaceProjection PlanarOriginalFixedReference
open PlanarOriginalRegionalTrace PlanarOriginalWallLevels PlanarOriginalGateSquare
open PlanarOriginalSideGate PlanarSharedEdgeSectors PlanarOriginalOrderedGateSides
open R148RegionalFourPathSupport R148CoherentRegionalDrawing R148SelectedWordEndpoints
open R148RegionalWallDrawing PlanarOriginalEndpointPlacement
open PlanarOriginalSignedGateChain PlanarOriginalGateFlagPlacement
open R148SignedRegionalCells BingPhysicalColouredTileTransport
open PlanarOriginalBoundaryBalance (Single head)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {d N : ℕ} {T : MeshPatch E3} {b : TargetCut T} {H : E3 → E3}
variable (D : Layout d N T b H)

theorem named_knot (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier)
    (car : T.carrier=(A d).carrier) {s : SquareSide} (O : Ordered D.paths s)
    (i : Fin (O.word.n+1)) (z : Z4) (hz : drawingPoint z=rawKnot D.paths O i) :
    physical d (N+36) H z = arc D.paths s (O.word.knot i) := by
  calc
    _ = H ((toRaw d (N+36)).symm (rawKnot D.paths O i)) :=
      congrArg (fun x => H ((toRaw d (N+36)).symm x)) hz
    _ = D.embed (D.draw (rawKnot D.paths O i)) := (pointwise_toRaw D (knot_carrier D O i)).symm
    _ = _ := physical_knot D home car O i

theorem other_named_endpoints (C : Census d (N+36) T H b.c) (O : ∀ t, Ordered D.paths t)
    (F : Flags C D.paths (O (transverse D.paths.frame.s false)))
    (inj : InjOn H (A d).carrier) (a : WordDart C.w.size) (one : Single C.w a)
    (outside : ∀ i, a≠F.dart i) {V : Type} {idx : Region d (N+36) T H b.c ≃ V}
    {w : PolygonWords Z4 V (patchAt d N T b H).I} (U : Facts V idx w)
    (z : WordDart w.size) (same : w.edge z=C.w.edge a) :
    physical d (N+36) H (w.start z) ∈ D.paths.frame.path true ∨
    (physical d (N+36) H (w.start z) ∈ H '' edgeSet d (N+27) D.paths.leftRaw ∧
      physical d (N+36) H (head w z) ∈ H '' edgeSet d (N+27) D.paths.leftRaw) ∨
    (physical d (N+36) H (w.start z) ∈ H '' edgeSet d (N+27) D.paths.rightRaw ∧
      physical d (N+36) H (head w z) ∈ H '' edgeSet d (N+27) D.paths.rightRaw) := by
  have tail : D.embed (D.draw (drawingPoint (w.start z)))=physical d (N+36) H (w.start z) :=
    pointwise_toRaw D (side_carrier (patchAt d N T b H) (w.edge z) (raw_tail U z).2)
  have hd : D.embed (D.draw (drawingPoint (head w z)))=physical d (N+36) H (head w z) :=
    pointwise_toRaw D (side_carrier (patchAt d N T b H) (w.edge z) (raw_head U z))
  rcases other_endpoints D C O F inj a one outside U z same with h|h|h
  · exact Or.inl (tail ▸ h.2)
  · exact Or.inr (Or.inl ⟨tail ▸ (D.paths.left_set.subset h.1).2,hd ▸ (D.paths.left_set.subset h.2).2⟩)
  · exact Or.inr (Or.inr ⟨tail ▸ (D.paths.right_set.subset h.1).2,hd ▸ (D.paths.right_set.subset h.2).2⟩)

end RauzyN4.PlanarOriginalGatePhysicalNames
