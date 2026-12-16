import RauzyN4.PlanarMeshGlobalSchedule
import RauzyN4.R148AdaptiveRootPartition

/-! One finite reference drawing in the current source metric. The PL
structure lives on the reference patch; its physical chart need only be
continuous on each closed square. -/

noncomputable section
open Set Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.R148AdaptivePlanarRead

open PlanarMesh BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Reference where
  A : SurfaceLevels E3
  charts : ℕ
  square : Fin charts → (ℝ × ℝ) → E3
  placement : E3 → E3
  continuous : ∀ i, ContinuousOn (placement ∘ square i) squareDomain
  labels : Set (Set E3)
  startLevel : ℕ
  target : ∀ m : ℕ, 2 ≤ m → ChartGridTarget A square labels m
  start : ∀ m (hm : 2 ≤ m), ((target m hm).plan.stage 0).graph ⊆ A.skeleton startLevel ∧
    ((target m hm).plan.stage 0).ports ⊆ A.vertices startLevel
  read : ∀ m (hm : 2 ≤ m), let P := (target m hm).plan;
    ∀ k (hk : k < P.steps) (h : E3 → E3), IsPLHomeomorphOn h A.carrier A.carrier →
      (∀ L ∈ labels, h '' L = L) → (P.stage k).graph ⊆ h '' A.skeleton (startLevel+36*k) →
      (P.stage k).ports ⊆ h '' A.vertices (startLevel+36*k) →
      Nonempty (ReadCut (P.cut k hk) h (A.skeleton (startLevel+36*(k+1)))
        (A.vertices (startLevel+36*(k+1))))

def Whole (p : Reference) (h : E3 → E3) (j : ℕ) (f : p.A.face j) : Set E3 :=
  (p.placement ∘ h) '' p.A.closedFace j f

/-- Keep the grid region witnessing the diameter inequality. This proves
the pointwise distance statement directly even for a pseudometric. -/
theorem draw (p : Reference) {ε : ℝ} (pos : 0 < ε) :
    ∃ (h : E3 → E3) (N : ℕ), IsPLHomeomorphOn h p.A.carrier p.A.carrier ∧
      (∀ L ∈ p.labels, h '' L = L) ∧ ∀ j ≥ N, ∀ f : p.A.face j,
      ∀ x ∈ Whole p h j f, ∀ y ∈ Whole p h j f, dist x y ≤ ε := by
  obtain ⟨m,hm,bound⟩ := choose_order_for_all_grid_boxes (fun i => p.placement ∘ p.square i)
    p.continuous pos
  let B := p.target m hm
  have metric (c : (B.plan.stage B.plan.steps).C) (x : E3)
      (hx : x ∈ (B.plan.stage B.plan.steps).X.disk c) (y : E3)
      (hy : y ∈ (B.plan.stage B.plan.steps).X.disk c) : dist (p.placement x) (p.placement y) ≤ ε/2 := by
    obtain ⟨i,k,l,box⟩ := B.box c
    obtain ⟨v,hv,rfl⟩ := box.subset hx
    obtain ⟨w,hw,rfl⟩ := box.subset hy
    exact (bound (B.grid i) k l i v w hv hw).le
  obtain ⟨h,hh,keep,late⟩ := mesh_of_finite_cut_plan p.A B.plan p.startLevel p.placement pos
    (p.start m hm).1 (p.start m hm).2
    (fun k hk g hg hold graph ports => p.read m hm k hk g hg
      (fun L hL => hold L (B.labels.symm.subset hL)) graph ports) metric
  refine ⟨h,p.startLevel+36*B.plan.steps,hh,fun L hL => keep L (B.labels.symm.subset hL),?_⟩
  intro j hj f
  obtain ⟨c,hc⟩ := (late j hj f).1
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (metric c (h x) (hc ⟨x,hx,rfl⟩) (h y) (hc ⟨y,hy,rfl⟩)).trans (by linarith)

end RauzyN4.R148AdaptivePlanarRead
