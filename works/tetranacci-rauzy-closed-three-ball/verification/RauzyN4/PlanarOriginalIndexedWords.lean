import RauzyN4.PlanarOriginalRegionalRim
import RauzyN4.PlanarOriginalFlagRows

/-! The edge index in the actual regional polygon words is the finite
edge index of the actual drawing, including at an edge shared across roots. -/
noncomputable section
open Set DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalIndexedWords
open Coloured PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels
open R148RegionalWallDrawing (Region regionalPatch)
open PlanarOriginalRegionalFaces (inside orient_row regional_words)
open R148ActualSphereCompactification BingLiteralPLFrameRealization BingPhysicalColouredTileTransport
open R148LiteralFrameRealization R148SteppedSurfaceProjection
set_option autoImplicit false

/-- A point of the actual regional edge index has one flag at precisely
those regional faces incident to this full edge. -/
theorem incidence (d j : ℕ) (P : MeshPatch E3) (H : E3 → E3) (c : P.C) (old : WallFace g d 0)
    (home : IsPLHomeomorphOn H (A d).carrier P.carrier) (hold : ∀ B∈kept d,H '' B=B)
    (within : P.X.disk c⊆(A d).closedFace 0 old) :
    ∃ (s : Addr) (J : Set (PlanarOriginalGlobalFlags.Face (inside s j)))
      (idx : Region d j P H c ≃ J)
      (w : PolygonWords Z4 J (regionalPatch d j P H c).I),
      ∃ same : w.size=((PlanarOriginalGlobalFlags.words false (inside s j)).select J).size,
      (∀ a, w.start a = (((PlanarOriginalGlobalFlags.words false (inside s j)).select J).start
        ⟨a.1,Fin.cast (congrFun same a.1) a.2⟩)) ∧
      (∀ a, (w.edge a).val.val = (((PlanarOriginalGlobalFlags.words false (inside s j)).select J).edge
        ⟨a.1,Fin.cast (congrFun same a.1) a.2⟩)) ∧
      (∀ a, (regionalPatch d j P H c).rims (idx.symm a.1) (w.edge a)) ∧
      (∀ f : J, ∀ e : (regionalPatch d j P H c).I,
        (regionalPatch d j P H c).rims (idx.symm f) e ↔ ∃! k : Fin (w.size f), w.edge ⟨f,k⟩=e) := by
  obtain ⟨s,_,J,idx,hn,_⟩ := PlanarOriginalRegionalRim.actual_words d j P H home hold c old within
  let orig := (PlanarOriginalGlobalFlags.words false (inside s j)).select J
  let P' := regionalPatch d j P H c
  let row (a : WordDart orig.size) := (PlanarOriginalFlagRows.dart_row a.1.val a.2).choose
  have desc (a : WordDart orig.size) : (row a).val=orig.edge a :=
    (PlanarOriginalFlagRows.dart_row a.1.val a.2).choose_spec.1
  have pair (f : J) : {f.val.val.1,f.val.val.2}=(idx.symm f).val.val.val := by
    have eq := hn (idx.symm f)
    rwa [idx.apply_symm_apply] at eq
  let ed (a : WordDart orig.size) : P'.I :=
    ⟨row a,⟨idx.symm a.1,(pair a.1).symm.subset.trans (PlanarOriginalFlagRows.dart_row a.1.val a.2).choose_spec.2⟩⟩
  have absEq {a b : WordDart orig.size} (eq : ed a=ed b) : orig.edge a=orig.edge b :=
    (desc a).symm.trans ((congrArg (fun i : P'.I => i.val.val) eq).trans (desc b))
  let w : PolygonWords Z4 J P'.I := {
    size := orig.size, start := orig.start, edge := ed,
    two := fun ba ca eb ec => orig.two ba ca (absEq eb) (absEq ec),
    opposed := fun ba eb => orig.opposed ba (absEq eb) }
  refine ⟨s,J,idx,w,rfl,fun _ => rfl,?_,?_,?_⟩
  · intro a
    exact desc a
  · intro a
    exact (pair a.1).symm.subset.trans (PlanarOriginalFlagRows.dart_row a.1.val a.2).choose_spec.2
  · intro f e
    have seen := PlanarOriginalFlagRows.flag_iff f.val e.val
    rw [pair f] at seen
    have equiv (k : Fin (orig.size f)) : orig.edge ⟨f,k⟩=e.val.val ↔ ed ⟨f,k⟩=e := by
      constructor
      · intro eq
        exact Subtype.ext (Subtype.ext ((desc ⟨f,k⟩).trans eq))
      · intro eq
        exact (desc ⟨f,k⟩).symm.trans (congrArg (fun i : P'.I => i.val.val) eq)
    exact seen.trans (existsUnique_congr equiv)

theorem census (d j : ℕ) (P : MeshPatch E3) (H : E3 → E3) (c : P.C) (old : WallFace g d 0)
    (home : IsPLHomeomorphOn H (A d).carrier P.carrier) (hold : ∀ B∈kept d,H '' B=B)
    (within : P.X.disk c⊆(A d).closedFace 0 old) :
    ∃ (s : Addr) (J : Set (PlanarOriginalGlobalFlags.Face (inside s j)))
      (idx : Region d j P H c ≃ J)
      (w : PolygonWords Z4 J (regionalPatch d j P H c).I),
      ∃ same : w.size=((PlanarOriginalGlobalFlags.words false (inside s j)).select J).size,
      (∀ a, w.start a = (((PlanarOriginalGlobalFlags.words false (inside s j)).select J).start
        ⟨a.1,Fin.cast (congrFun same a.1) a.2⟩)) ∧
      (∀ a, (w.edge a).val.val = (((PlanarOriginalGlobalFlags.words false (inside s j)).select J).edge
        ⟨a.1,Fin.cast (congrFun same a.1) a.2⟩)) ∧
      (∀ f : J, ∀ e : (regionalPatch d j P H c).I,
        (regionalPatch d j P H c).rims (idx.symm f) e ↔ ∃! k : Fin (w.size f), w.edge ⟨f,k⟩=e) := by
  obtain ⟨s,J,idx,w,hs,a,b,_,f⟩ := incidence d j P H c old home hold within
  exact ⟨s,J,idx,w,hs,a,b,f⟩

end RauzyN4.PlanarOriginalIndexedWords
