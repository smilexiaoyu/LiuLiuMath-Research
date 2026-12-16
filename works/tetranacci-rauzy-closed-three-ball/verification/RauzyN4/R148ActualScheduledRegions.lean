import RauzyN4.PlanarOriginalChartGridTarget
import RauzyN4.R148ScheduledInitialFace
import RauzyN4.R148CoherentRegionalDrawing
import RauzyN4.PlanarOriginalSignedGateChain

/-! The one fixed chart family and the concrete oriented side censuses
available at each of its actual scheduled edits. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148ActualScheduledRegions
open PlanarMesh PlanarOriginalFixedReference PlanarOriginalOrderedGateSides
open PlanarSharedEdgeSectors R148CoherentRegionalDrawing R148SelectedWordEndpoints
open PlanarOriginalSignedGateChain BingPhysicalColouredTileTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Schedule (d : ℕ) where
  charts : ℕ
  square : Fin charts → (ℝ×ℝ) → E3
  continuous : ∀ i, ContinuousOn ((position d) ∘ square i) squareDomain
  target : ∀ m : ℕ, 2≤ m → ChartGridTarget (A d) square (kept d) m
  initial : ∀ m hm, ((target m hm).plan.stage 0)=PlanarOriginalInitialFourMarks.markedPatch d
  start : ∀ m hm, ((target m hm).plan.stage 0).graph⊆(A d).skeleton 27 ∧
    ((target m hm).plan.stage 0).ports⊆(A d).vertices 27

theorem has_schedule (d : ℕ) : Nonempty (Schedule d) := by
  obtain ⟨n,q,c,f,p,s⟩ := PlanarOriginalChartGridTarget.original_targets d
  exact ⟨⟨n,q,c,f,p,s⟩⟩

def schedule (d : ℕ) : Schedule d := Classical.choice (has_schedule d)

structure Current (d N : ℕ) (T : MeshPatch E3) (b : TargetCut T) (H : E3 → E3) where
  layout : Layout d N T b H
  census : Census d (N+36) T H b.c
  order : ∀ s : SquareSide, Ordered layout.paths s
  flags : ∀ s, Flags census layout.paths (order s)

/-- Quantification over the previous map follows the choice of m, its
actual target and k. All four flag runs belong to the same frame and census. -/
theorem current (d m : ℕ) (hm : 2≤ m) :
    let P := ((schedule d).target m hm).plan
    ∀ k (hk : k<P.steps) (H : E3 → E3),
      IsPLHomeomorphOn H (A d).carrier (A d).carrier → (∀ L∈kept d,H '' L=L) →
      (P.stage k).graph⊆H '' (A d).skeleton (27+36*k) →
      (P.stage k).ports⊆H '' (A d).vertices (27+36*k) →
      Nonempty (Current d (27+36*k) (P.stage k) (P.cut k hk) H) := by
  let B := (schedule d).target m hm
  intro P k hk H home hold graph ports
  obtain ⟨o,sub⟩ := R148ScheduledInitialFace.cut_within d B k hk
  let N := 27+36*k
  obtain ⟨D⟩ := R148CoherentRegionalDrawing.actual d N (B.plan.stage k)
    (B.plan.cut k hk) H home (B.plan.carrier k) graph ports
  have placed : IsPLHomeomorphOn H (A d).carrier (B.plan.stage k).carrier := by
    rw [B.plan.carrier k]
    exact home
  obtain ⟨C⟩ := R148SelectedWordEndpoints.actual d (N+36) N (by omega)
    (B.plan.stage k) H placed hold graph (B.plan.cut k hk).c o sub
  let O := fun s => Classical.choice (ordered D.paths home (B.plan.carrier k) graph s)
  exact ⟨⟨D,C,O,fun s => Classical.choice
    (PlanarOriginalSignedGateChain.actual C D.paths O home (B.plan.carrier k) s)⟩⟩

end RauzyN4.R148ActualScheduledRegions
