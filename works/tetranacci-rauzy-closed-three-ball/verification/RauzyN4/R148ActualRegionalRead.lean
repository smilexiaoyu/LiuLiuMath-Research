import RauzyN4.R148ActualScheduledRegions
import RauzyN4.R148LiftSignedKnots
import RauzyN4.R148RegionalGateTable
import RauzyN4.PlanarNormalizeSignedRun
import RauzyN4.PlanarOriginalGatePhysicalNames

/-! The actual bottom from left to right and the full original scheduled
reader. The global dart equivalence also transports every other flag. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148ActualRegionalRead
open Coloured PlanarMesh PlanarOriginalFixedReference PlanarSharedEdgeSectors
open PlanarOriginalGateSquare PlanarOriginalOrderedGateSides PlanarOriginalSignedGateChain
open PlanarOriginalGateFlagPlacement PlanarOriginalEndpointPlacement PlanarNormalizeSignedRun
open PlanarOriginalBoundaryBalance PlanarOriginalSideGate PlanarOriginalRegionalTrace
open R148PlanarRestartSupport R148RegionalFourPathSupport R148CoherentRegionalDrawing
open R148SelectedWordEndpoints R148SignedRegionalCells R148RegionalGateTable
open R148ActualScheduledRegions BingPhysicalColouredTileTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {d N : ℕ} {T : MeshPatch E3} {b : TargetCut T} {H : E3 → E3}

private theorem facts (C : Census d (N+36) T H b.c) (r : Bool) :
    Facts (b := b) C.F C.idx (orientedWords C.w r) := by
  cases r
  · exact signed_facts C false
  · exact signed_facts C true

theorem actual_bottom (S : Current d N T b H)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier) :
    ∃ r : Bool, Nonempty (Bottom S.layout (orientedWords S.census.w r)) := by
  classical
  let D := S.layout
  let C := S.census
  let Q := D.paths
  let s := transverse Q.frame.s false
  let O := S.order s
  let F := S.flags s
  let n := O.word.n
  let reverse := Q.frame.s.2
  let x := rawKnot Q O
  obtain ⟨back,inj,single,norm,_⟩ := normalize_signed_run C.w drawingPoint x F.dart
    F.injective F.single F.direction reverse
  let r := flipNeeded back reverse
  let W := orientedWords C.w r
  let dart := normalizedDarts C.w back reverse F.dart
  let U : Facts (b := b) C.F C.idx W := facts C r
  obtain ⟨v,pv,tail,hd⟩ := R148LiftSignedKnots.lift_knots U O.word.nonempty dart
    (fun i => x (order reverse i)) (fun i => (norm i).1) (fun i => (norm i).2)
  have value (i : Fin (n+1)) :
      D.embed (D.draw (x (order reverse i)))=physical d (N+36) H (v i) := by
    change _=H ((toRaw d (N+36)).symm (drawingPoint (v i)))
    rw [pv i]
    exact pointwise_toRaw D (knot_carrier D O _)
  have firstIndex : order reverse (0 : Fin (n+1))=endIndex n reverse := by
    rw [order_zero]
    cases reverse <;> rfl
  have lastIndex : order reverse (Fin.last n)=endIndex n (!reverse) := by
    rw [order_last]
    cases reverse <;> rfl
  have atGates := gate_ends D home car false O
  have first : physical d (N+36) H (v 0) ∈ H '' edgeSet d (N+27) Q.leftRaw := by
    rw [←value,firstIndex]
    exact (Q.left_set.subset atGates.1).2
  have last : physical d (N+36) H (v (Fin.last n)) ∈ H '' edgeSet d (N+27) Q.rightRaw := by
    rw [←value,lastIndex]
    exact (Q.right_set.subset atGates.2).2
  have along (i : Fin n) : physical d (N+36) H (W.start (dart i)) ∈ Q.frame.path false := by
    rw [tail i,←value]
    exact (knot_side D home car O (order reverse i.castSucc)).2
  refine ⟨r, ⟨{
    path := false
    n := n
    positive := O.word.nonempty
    dart := dart
    injective := inj
    single := single
    knot := v
    tail := tail
    head := hd
    first := first
    last := last
    along := along
    rest := ?_
  }⟩⟩
  intro a off one
  obtain ⟨z,za⟩ := (orientDart C.w r).surjective a
  have oz : Single C.w z := (oriented_single_iff C.w r z).mp (za.symm ▸ one)
  have outside (i : Fin n) : z≠F.dart i := by
    intro eq
    apply off
    refine ⟨(order reverse).symm i,?_⟩
    change orientDart C.w r (F.dart (order reverse ((order reverse).symm i)))=a
    rw [Equiv.apply_symm_apply,←eq]
    exact za
  have row : W.edge a=C.w.edge z := by rw [←za]; exact oriented_edge C.w r z
  exact PlanarOriginalGatePhysicalNames.other_named_endpoints D C S.order F home.bijOn.injOn
    z oz outside U a row

theorem read (d m : ℕ) (hm : 2≤ m) :
    let P := ((schedule d).target m hm).plan
    ∀ k (hk : k<P.steps) (H : E3 → E3),
      IsPLHomeomorphOn H (A d).carrier (A d).carrier → (∀ L∈kept d,H '' L=L) →
      (P.stage k).graph⊆H '' (A d).skeleton (27+36*k) →
      (P.stage k).ports⊆H '' (A d).vertices (27+36*k) →
      Nonempty (ReadCut (P.cut k hk) H ((A d).skeleton (27+36*(k+1))) ((A d).vertices (27+36*(k+1)))) := by
  let P := ((schedule d).target m hm).plan
  intro P' k hk H home hold graph ports
  obtain ⟨S⟩ := current d m hm k hk H home hold graph ports
  obtain ⟨r,⟨B⟩⟩ := actual_bottom S home (P.carrier k)
  letI : Finite S.census.F := S.census.finiteF
  have Z := of_bottom S.layout (facts S.census r) B
  simpa only [Nat.mul_succ,Nat.add_assoc] using Z

end RauzyN4.R148ActualRegionalRead
