import RauzyN4.R148SignedRegionalCells

/-! Recover intrinsic lattice labels at directed physical knots without
an inverse projection on arbitrary ambient points. -/
noncomputable section
open Set
namespace RauzyN4.R148LiftSignedKnots
open Coloured PlanarMesh R148CoherentRegionalDrawing R148RegionalWallDrawing
open R148SignedRegionalCells R148SteppedSurfaceProjection
open PlanarOriginalEndpointPlacement BingPhysicalColouredTileTransport
set_option autoImplicit false

theorem lift_knots {d N : ℕ} {T : MeshPatch E3} {b : TargetCut T} {H : E3 → E3}
    {F : Type} {idx : Region d (N+36) T H b.c ≃ F} {w : PolygonWords Z4 F (patchAt d N T b H).I}
    (U : Facts (b := b) F idx w) {n : ℕ} (pos : 0<n) (dart : Fin n → WordDart w.size)
    (x : Fin (n+1) → E3)
    (first : ∀ i, drawingPoint (w.start (dart i))=x i.castSucc)
    (last : ∀ i, drawingPoint (w.start (wordNext w.size (dart i)))=x i.succ) :
    ∃ v : Fin (n+1) → Z4, (∀ t, drawingPoint (v t)=x t) ∧
      (∀ i, w.start (dart i)=v i.castSucc) ∧
      ∀ i, w.start (wordNext w.size (dart i))=v i.succ := by
  classical
  have covered (t : Fin (n+1)) : ∃ a : WordDart w.size, drawingPoint (w.start a)=x t := by
    by_cases h : t.val<n
    · let i : Fin n := ⟨t.val,h⟩
      exact ⟨dart i,(first i).trans (congrArg x (Fin.ext rfl))⟩
    · let i : Fin n := ⟨n-1,by omega⟩
      have eq : i.succ=t := Fin.ext (by have := t.isLt; change n-1+1=t.val; omega)
      exact ⟨wordNext _ (dart i),(last i).trans (congrArg x eq)⟩
  choose a ea using covered
  exact ⟨fun t => w.start (a t),ea,
    fun i => physical_inj (U.stepped _) (U.stepped _) ((first i).trans (ea _).symm),
    fun i => physical_inj (U.stepped _) (U.stepped _) ((last i).trans (ea _).symm)⟩

end RauzyN4.R148LiftSignedKnots
