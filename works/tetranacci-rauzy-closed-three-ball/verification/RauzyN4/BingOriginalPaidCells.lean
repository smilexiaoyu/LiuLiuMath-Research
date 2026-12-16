import RauzyN4.BingPaidCrossingCells
import RauzyN4.BingPaidOuterWindow
import RauzyN4.BingInheritedInverseReserve

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingOriginalPaidCells

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (Chart terminal)
open BingTransversePrismPair (Space)
open BingShortAffineSlices (Height)
open BingPaidCrossingCells (Paid)
open BingCrossBoundaryFirstStep (First)
open BingSharedFaceCandidates (firstBudget)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3300000

/-- A prescribed first and remaining budget must cover the original
radial discrepancy at each boundary point, for every proposed first map. -/
theorem two_budget_necessary (H J : E ≃ₜ E) {first tail : ℝ}
    (step : ∀ p ∈ fixedWordBoundary, dist (J.symm p) (H.symm p) < first)
    (spent : ∀ p ∈ fixedWordBoundary, |‖J.symm p‖ - 1| < tail) :
    ∀ p ∈ fixedWordBoundary, |‖H.symm p‖ - 1| < first + tail := by
  intro p hp
  have normDiff : |‖H.symm p‖ - ‖J.symm p‖| ≤ dist (H.symm p) (J.symm p) := by
    simpa only [dist_zero_right] using abs_dist_sub_le (H.symm p) (J.symm p) 0
  calc
    |‖H.symm p‖-1| ≤ |‖H.symm p‖-‖J.symm p‖| + |‖J.symm p‖-1| := abs_sub_le _ _ _
    _ < first+tail := add_lt_add (normDiff.trans_lt ((dist_comm _ _).trans_lt (step p hp))) (spent p hp)

/-- The actual history, the initial chart and an exterior PL working ball are
fixed first. The total tail allowance and the finite first budget are inputs.
A stage past the cutoff works for any requested local boundary mark. Its
first transition pays all boundary radii at once and calibrates the whole
physical straight chord for two actual three-cells. -/
theorem original_prepaid_crossing (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (o : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame o)
      (s : ∀ n, BingLateCrossingMotion.Step o W b n (F n) (F (n+1))),
      o ∈ euclideanInside ∧ (∀ z, W (1,z) = boundaryEmbedding z) ∧
      let T := terminal s
      let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
      ∃ (B : Set E) (D : ℕ → Set E), IsPLBall 3 B ∧ euclideanTile ⊆ interior B ∧
        diam B < firstBudget H₀.map ∧ diam (H₀.map.symm '' B) < firstBudget H₀.map ∧
        (∀ i, IsPLBall 3 (D i)) ∧ (∀ i, frontier (D i) = T i) ∧
        (∀ i, D i ⊆ euclideanInside) ∧ (∀ i j, i < j → D i ⊆ interior (D j)) ∧
        ∀ tail > (0:ℝ), ∀ first ≥ firstBudget H₀.map, ∀ ε > (0:ℝ), ∀ cutoff : ℕ,
        ∃ k > cutoff, (∀ j ≥ k, b j < ε/16) ∧ ∀ p ∈ fixedWordBoundary, ∀ v ∈ A,
        ∃ (x y : E) (g : E ≃ₜ E) (Q : Space ≃ᵃ[ℝ] E) (a c : Height) (U : Set E) (w : ℝ),
          let H₁ := H₀.map.trans g
          x ∈ T k ∧ y ∈ T (k+1) ∧ x ≠ y ∧ H₁ v = x ∧ H₁ '' A = T k ∧
          First (D 0) (D k) B H₀.map g first (tail/2) ∧
          (∀ q ∈ fixedWordBoundary, |‖H₁.symm q‖-1| < tail/2 ∧
            H₁.symm q ≠ H₀.map.symm q ∧ ∃ u ∈ A, dist (H₁ u) q < ε/16) ∧
          IsPLBall 1 (segment ℝ x y) ∧ segment ℝ x y ⊆ ball p (ε/16) ∩ D (k+1) ∧
          openSegment ℝ x y ⊆ interior (D (k+1)) \ D k ∧
          Paid (T k) (T (k+1)) H₁ x y ε Q a c U w := by
  classical
  obtain ⟨o,W,F,s,ho,last,_⟩ := BingPrepaidRayHistory.exists_inside_prepaid_ray_history b hb
  let T := terminal s
  let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
  obtain ⟨B,work,inB,mesh,invMesh⟩ := BingPaidOuterWindow.exists_paid_outer_window H₀.map
  obtain ⟨D,balls,fr,inside,nested,select⟩ := BingShortPhysicalCrossing.actual_regular_short_crossing ho s
  refine ⟨o,W,F,s,ho,last,B,D,work,inB,mesh,invMesh,balls,fr,inside,nested,?_⟩
  intro tail ht first hfirst ε hε cutoff
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hs.tendsto_atTop_zero.eventually_lt_const (show 0 < ε/16 by positivity))
  let k := max (cutoff+1) M
  have hk : cutoff < k := (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have paidTime (j : ℕ) (hj : k ≤ j) := hM j ((le_max_right _ _).trans hj)
  refine ⟨k,hk,paidTime,?_⟩
  intro p hp v hv
  obtain ⟨x,hx,y,hy,ne,arc,seg,mid,_,f₁,f₂⟩ := select p hp k (k+1) (Nat.lt_succ_self _) _ (paidTime k le_rfl).le
  obtain ⟨g,Q,a,c,U,w,firstStep,oldPoint,cuts⟩ := BingPaidCrossingCells.cross_with_two_paid_cells
    (balls 0) (balls k) (inside 0) (inside (k+1)) (nested _ _ (Nat.lt_succ_self _))
    work inB H₀.map (H₀.image.trans (fr 0).symm) (mesh.trans_le hfirst) (invMesh.trans_le hfirst)
    (half_pos ht) hε hv ((fr k).symm.subset hx) ((fr (k+1)).symm.subset hy) ne seg mid f₁ f₂
  let H₁ := H₀.map.trans g
  have image : H₁ '' A = T k := (firstStep.chart (H₀.image.trans (fr 0).symm)).trans (fr k)
  refine ⟨x,y,g,Q,a,c,U,w,hx,hy,ne,oldPoint,image,firstStep,?_,arc,seg,mid,?_⟩
  · intro q hq
    obtain ⟨radius,moved⟩ := firstStep.on_boundary (inside k) q hq
    obtain ⟨u,hu,near⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s k H₁ image q hq
    exact ⟨radius,moved,u,hu,near.trans (paidTime k le_rfl)⟩
  · rwa [fr k,fr (k+1)] at cuts

end RauzyN4.BingOriginalPaidCells
