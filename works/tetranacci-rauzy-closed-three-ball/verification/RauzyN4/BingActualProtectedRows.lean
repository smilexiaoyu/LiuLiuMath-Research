import RauzyN4.BingCofinalMarkedTravel

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingActualProtectedRows

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (Chart terminal)
open BingTransversePrismPair (Space)
open BingShortAffineSlices (Height)
open BingPaidCrossingCells (Paid physical)
open BingSharedFaceCandidates (firstBudget)
open BingOriginalDenseMarks (mark sphereParameter)
open BingOriginalDenseCrossingBatch (Realized localAllowance)
open BingCofinalDenseCrossings (Row accuracy)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

/-- A cofinal row retaining the payment witnesses from the finite batch that
constructs its two actual updates. -/
structure ProtectedRow (T D : ℕ → Set E) (B : Set E) (H₀ : E ≃ₜ E)
    (tail : ℝ) (n : ℕ) extends Row T D B H₀ tail n where
  Q : Fin prefixSize → Space ≃ᵃ[ℝ] E
  a : Fin prefixSize → Height
  b : Fin prefixSize → Height
  paidWidth : ℝ
  width_lt : width < paidWidth
  apart : Pairwise (fun i j => Disjoint (U i) (U j))
  physical_chart : ∀ i, G i = physical (Q i) (a i) (b i)
  paid : ∀ i, Paid (T stage) (T (stage+1)) (H₀.trans g) (x i) (y i)
    (localAllowance (accuracy tail n) (accuracy tail n)) (Q i) (a i) (b i) (U i) paidWidth

variable {T D : ℕ → Set E} {B : Set E} {H₀ : E ≃ₜ E} {tail : ℝ} {n : ℕ}

theorem ProtectedRow.inverse_source_radius (row : ProtectedRow T D B H₀ tail n)
    (i : Fin row.prefixSize) :
    row.toRow.incoming.symm '' row.U i ⊆ ball (sphereParameter i.val : E) (1/4 : ℝ) := by
  have source : row.toRow.incoming.symm (row.x i) = (sphereParameter i.val : E) :=
    row.toRow.incoming.symm_apply_eq.mpr (row.incoming_hit i).symm
  have hx : row.x i ∈ row.U i := (row.paid i).segment_in (left_mem_segment ℝ _ _)
  have center : (sphereParameter i.val : E) ∈ row.toRow.incoming.symm '' row.U i :=
    ⟨row.x i, hx, source⟩
  have hε : localAllowance (accuracy tail n) (accuracy tail n) ≤ 1 :=
    min_le_right _ _
  intro z hz
  apply mem_ball.mpr
  exact ((dist_le_diam_of_mem (row.paid i).inverse_bounded hz center).trans_lt
    (row.paid i).inverse_cost).trans_le (by linarith)

theorem ProtectedRow.windows_in_work_ball (row : ProtectedRow T D B H₀ tail n)
    (enclose : euclideanTile ⊆ interior B) (i : Fin row.prefixSize) :
    row.U i ⊆ interior B :=
  (row.paid i).inside.trans (BingCrossBoundaryFirstStep.inside_in_tile.trans enclose)

def baseBudget (n : ℕ) : ℝ := (1/2 : ℝ)^n

/-- The original finite producer supplies both the realized row and its paid
windows in one choice. The travel and Hausdorff conclusions apply to those
same realized rows of the original history. -/
theorem original_protected_marked_travel (tail : ℝ) (htail : 0 < tail) :
    ∃ (o : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame o)
      (s : ∀ n, BingLateCrossingMotion.Step o W baseBudget n (F n) (F (n+1))),
      o ∈ euclideanInside ∧ (∀ z, W (1,z) = boundaryEmbedding z) ∧
      let T := terminal s
      let H₀ : Chart (T 0) := ⟨(F 1).chart, (s 0).sphere_image⟩
      ∃ (B : Set E) (D : ℕ → Set E), IsPLBall 3 B ∧ IsCompact B ∧
        euclideanTile ⊆ interior B ∧ diam B < firstBudget H₀.map ∧
        diam (H₀.map.symm '' B) < firstBudget H₀.map ∧
        (∀ i, IsPLBall 3 (D i)) ∧ (∀ i, frontier (D i) = T i) ∧
        (∀ i, D i ⊆ euclideanInside) ∧ (∀ i j, i < j → D i ⊆ interior (D j)) ∧
        ∃ rows : (n : ℕ) → ProtectedRow T D B H₀.map tail n,
          let J : ℕ → E ≃ₜ E := fun n => (rows n).toRow.final
          StrictMono (fun n => (rows n).stage) ∧ Tendsto (fun n => (rows n).stage) atTop atTop ∧
          StrictMono (fun n => (rows n).prefixSize) ∧
          (∀ i, Tendsto (fun n => J n (sphereParameter i : E)) atTop (𝓝 (mark i : E))) ∧
          (∀ n p, p ∈ fixedWordBoundary → |‖(J n).symm p‖ - 1| < accuracy tail n / 2) ∧
          (∀ n, hausdorffDist (J n '' A) fixedWordBoundary ≤ accuracy tail n) ∧
          (Summable (fun n => hausdorffDist (J n '' A) fixedWordBoundary) ∧
            (∑' n, hausdorffDist (J n '' A) fixedWordBoundary) ≤ tail/2) ∧
          let bill := BingCofinalMarkedTravel.cost (fun n => (rows n).toRow)
          Summable bill ∧ (∑' n, bill n) < tail := by
  classical
  have hb (n : ℕ) : 0 < baseBudget n := by unfold baseBudget; positivity
  have hs : Summable baseBudget := by
    unfold baseBudget
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have history := BingOriginalDenseCrossingBatch.original_dense_crossing_batch baseBudget hb hs
  rcases history with ⟨o,W,F,s,ho,last,B,D,work,enclose,workCost,invWorkCost,balls,fr,inside,nested,build⟩
  let T := terminal s
  let H₀ : Chart (T 0) := ⟨(F 1).chart, (s 0).sphere_image⟩
  refine ⟨o,W,F,s,ho,last,B,D,work,work.isPolyhedron.isCompact,enclose,workCost,
    invWorkCost,balls,fr,inside,nested,?_⟩
  have accuracyPos (n : ℕ) : 0 < accuracy tail n := by
    unfold accuracy
    positivity
  have step (n cutoff previousSize : ℕ) : ∃ row : ProtectedRow T D B H₀.map tail n,
      cutoff < row.stage ∧ previousSize < row.prefixSize := by
    obtain ⟨N,hN,k,hk,time,g,src,x,y,U,Q,a,b,w,d,first,image,_,apart,_,srcEq,entry,_,hd,dw,finish⟩ :=
      build (accuracy tail n) (accuracyPos n) (firstBudget H₀.map) le_rfl
        (accuracy tail n) (accuracyPos n) cutoff (max n previousSize)
    let r := d / 2
    have hr : r ∈ Ioo (0 : ℝ) d := ⟨half_pos hd, half_lt_self hd⟩
    obtain ⟨h,j,realized⟩ := finish r hr
    have source : src = fun i : Fin N => (sphereParameter i.val : E) := funext srcEq
    have actual : Realized (T k) (T (k+1)) (H₀.map.trans g) h j
        (fun i : Fin N => (sphereParameter i.val : E)) x y U
        (fun i => physical (Q i) (a i) (b i)) r (accuracy tail n) (accuracy tail n) := by
      rw [← source]
      exact realized
    have allowance : localAllowance (accuracy tail n) (accuracy tail n) ≤ accuracy tail n :=
      (min_le_left _ _).trans (min_le_left _ _)
    have fits : localAllowance (accuracy tail n) (accuracy tail n)/16 ≤ accuracy tail n := by
      linarith [accuracyPos n]
    have windows (i : Fin N) : U i ⊆ ball (mark i.val : E) (accuracy tail n) := by
      obtain ⟨_,_,_,_,_,_,_,_,near,_⟩ := entry i
      exact near.trans (ball_subset_ball fits)
    have terminalNear : T k ⊆ thickening (accuracy tail n) fixedWordBoundary := by
      rw [fixedWordBoundary_eq_embedding_range]
      exact ((BingPrepaidRayHistory.ordered_inside_prepaid_sets ho s).thin k).trans
        (thickening_mono ((time k le_rfl).le.trans fits) _)
    have marked (i : Fin N) :
        (H₀.map.trans g) (sphereParameter i.val : E) = x i ∧
        dist (x i) (mark i.val : E) < accuracy tail n ∧
        dist (y i) (mark i.val : E) < accuracy tail n := by
      obtain ⟨_,old,_,_,_,_,_,_,_,paid⟩ := entry i
      have near {z : E} (hz : z ∈ U i) :
          dist z (mark i.val : E) < accuracy tail n := mem_ball.mp (windows i hz)
      exact ⟨(congrArg (H₀.map.trans g) (srcEq i).symm).trans old,
        near (paid.segment_in (left_mem_segment ℝ _ _)),
        near (paid.segment_in (right_mem_segment ℝ _ _))⟩
    let base : Row T D B H₀.map tail n := {
      stage := k
      prefixSize := N
      prefix_gt := (le_max_left n previousSize).trans_lt hN
      g := g
      h := h
      j := j
      x := x
      y := y
      U := U
      G := fun i => physical (Q i) (a i) (b i)
      width := r
      positive_width := hr.1
      first := first
      source_image := image
      incoming_hit := fun i => (marked i).1
      source_near := fun i => (marked i).2.1
      target_near := fun i => (marked i).2.2
      windows_near := windows
      terminal_near := terminalNear
      realized := actual }
    refine ⟨{
      toRow := base
      Q := Q
      a := a
      b := b
      paidWidth := w
      width_lt := hr.2.trans_le dw
      apart := apart
      physical_chart := fun _ => rfl
      paid := ?_ }, hk, (le_max_right n previousSize).trans_lt hN⟩
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,paid⟩ := entry i
    exact paid
  choose pick above using step
  let rows : (n : ℕ) → ProtectedRow T D B H₀.map tail n :=
    Nat.rec (motive := fun n => ProtectedRow T D B H₀.map tail n) (pick 0 0 0)
      (fun n prev => pick (n+1) prev.stage prev.prefixSize)
  have increasing : StrictMono (fun n => (rows n).stage) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (above (n+1) (rows n).stage (rows n).prefixSize).1
  have growing : StrictMono (fun n => (rows n).prefixSize) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (above (n+1) (rows n).stage (rows n).prefixSize).2
  refine ⟨rows,increasing,increasing.tendsto_atTop,growing,?_,
    (fun n p hp => ((rows n).realized.boundary_inverse p hp).2),
    (fun n => BingCofinalSphereImages.sphere_image_hausdorff_le (rows n).toRow),
    BingCofinalSphereImages.sphere_image_hausdorff_series (fun n => (rows n).toRow),
    BingCofinalMarkedTravel.total_on_growing_prefix (fun n => (rows n).toRow)⟩
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop i,
    (BingCofinalDenseCrossings.summable_accuracy tail).tendsto_atTop_zero.eventually_lt_const hε]
    with n hin hδ
  exact ((rows n).toRow.marked_distance (hin.trans_lt (rows n).prefix_gt)).trans hδ

end RauzyN4.BingActualProtectedRows
