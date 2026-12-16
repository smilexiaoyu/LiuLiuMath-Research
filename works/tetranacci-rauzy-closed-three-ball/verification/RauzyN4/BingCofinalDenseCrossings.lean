import RauzyN4.BingOriginalDenseCrossingBatch
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCofinalDenseCrossings

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (Chart terminal)
open BingTransversePrismPair (Space)
open BingPaidCrossingCells (physical)
open BingCrossBoundaryFirstStep (First)
open BingSharedFaceCandidates (firstBudget)
open BingOriginalDenseMarks (mark sphereParameter)
open BingOriginalDenseCrossingBatch (Realized localAllowance totalDrift)
open BingTwoLocalUpdates (drift)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

def accuracy (tail : ℝ) (n : ℕ) : ℝ := (tail/4) * (1/2 : ℝ)^n

private theorem accuracy_pos {tail : ℝ} (htail : 0 < tail) (n : ℕ) : 0 < accuracy tail n :=
  mul_pos (by positivity) (pow_pos (by norm_num) n)

private theorem accuracy_le {tail : ℝ} (htail : 0 < tail) (n : ℕ) : accuracy tail n ≤ tail/4 :=
  mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem summable_accuracy (tail : ℝ) : Summable (accuracy tail) := by
  have geometric : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
    summable_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs])
  exact geometric.mul_left (tail/4)

theorem tsum_accuracy (tail : ℝ) : ∑' n, accuracy tail n = tail/2 := by
  unfold accuracy
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < 1)]
  norm_num; ring

theorem totalDrift_nonneg (H h j : E ≃ₜ E) : 0 ≤ totalDrift H h j := by
  have nonneg (F G : E ≃ₜ E) : 0 ≤ drift F G := Real.iSup_nonneg fun _ => dist_nonneg
  unfold totalDrift
  exact add_nonneg (add_nonneg (add_nonneg (nonneg H (H.trans h)) (nonneg H.symm (H.trans h).symm))
    (nonneg (H.trans h) ((H.trans h).trans j)))
    (nonneg (H.trans h).symm ((H.trans h).trans j).symm)

/-- Data and certificates for one row on the fixed original history.
The source list is the restriction of the one original dense sequence. -/
structure Row (T D : ℕ → Set E) (B : Set E) (H₀ : E ≃ₜ E) (tail : ℝ) (n : ℕ) where
  stage : ℕ
  prefixSize : ℕ
  prefix_gt : n < prefixSize
  g : E ≃ₜ E
  h : E ≃ₜ E
  j : E ≃ₜ E
  x : Fin prefixSize → E
  y : Fin prefixSize → E
  U : Fin prefixSize → Set E
  G : Fin prefixSize → Space ≃ₜ E
  width : ℝ
  positive_width : 0 < width
  first : First (D 0) (D stage) B H₀ g (firstBudget H₀) (accuracy tail n / 2)
  source_image : (H₀.trans g) '' A = T stage
  incoming_hit : ∀ i : Fin prefixSize, (H₀.trans g) (sphereParameter i.val : E) = x i
  source_near : ∀ i : Fin prefixSize, dist (x i) (mark i.val : E) < accuracy tail n
  target_near : ∀ i : Fin prefixSize, dist (y i) (mark i.val : E) < accuracy tail n
  windows_near : ∀ i : Fin prefixSize, U i ⊆ ball (mark i.val : E) (accuracy tail n)
  terminal_near : T stage ⊆ thickening (accuracy tail n) fixedWordBoundary
  realized : Realized (T stage) (T (stage+1)) (H₀.trans g) h j
    (fun i : Fin prefixSize => (sphereParameter i.val : E)) x y U G width (accuracy tail n) (accuracy tail n)

variable {T D : ℕ → Set E} {B : Set E} {H₀ : E ≃ₜ E} {tail : ℝ} {n : ℕ}

def Row.incoming (row : Row T D B H₀ tail n) : E ≃ₜ E :=
  H₀.trans row.g

def Row.final (row : Row T D B H₀ tail n) : E ≃ₜ E :=
  (row.incoming.trans row.h).trans row.j

theorem Row.marked_distance (row : Row T D B H₀ tail n) {i : ℕ} (hi : i < row.prefixSize) :
    dist (row.final (sphereParameter i : E)) (mark i : E) < accuracy tail n := by
  let q : Fin row.prefixSize := ⟨i, hi⟩
  have hit : row.final (sphereParameter i : E) = row.y q := (row.realized.moved_marks q).1
  rw [hit]
  exact row.target_near q

theorem Row.incoming_marked_distance (row : Row T D B H₀ tail n)
    {i : ℕ} (hi : i < row.prefixSize) :
    dist (row.incoming (sphereParameter i : E)) (mark i : E) < accuracy tail n := by
  let q : Fin row.prefixSize := ⟨i, hi⟩
  have hit : row.incoming (sphereParameter i : E) = row.x q := row.incoming_hit q
  rw [hit]
  exact row.source_near q

/-- The actual finite batches supply a cofinal sequence of real final charts.
Each named mark converges along that same sequence. The summable expense is
the sum of the four whole-space displacements within each row. -/
theorem original_cofinal_dense_crossings (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (hs : Summable budget) :
    ∃ (o : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame o)
      (s : ∀ n, BingLateCrossingMotion.Step o W budget n (F n) (F (n+1))),
      o ∈ euclideanInside ∧ (∀ z, W (1,z) = boundaryEmbedding z) ∧
      let T := terminal s
      let H₀ : Chart (T 0) := ⟨(F 1).chart, (s 0).sphere_image⟩
      ∃ (B : Set E) (D : ℕ → Set E), IsPLBall 3 B ∧ euclideanTile ⊆ interior B ∧
        (∀ i, IsPLBall 3 (D i)) ∧ (∀ i, frontier (D i) = T i) ∧
        (∀ i, D i ⊆ euclideanInside) ∧ (∀ i j, i < j → D i ⊆ interior (D j)) ∧
        ∀ tail > (0 : ℝ), ∃ rows : (n : ℕ) → Row T D B H₀.map tail n,
          let J : ℕ → E ≃ₜ E := fun n => (rows n).final
          StrictMono (fun n => (rows n).stage) ∧ Tendsto (fun n => (rows n).stage) atTop atTop ∧
          StrictMono (fun n => (rows n).prefixSize) ∧
          (∀ i, Tendsto (fun n => J n (sphereParameter i : E)) atTop (𝓝 (mark i : E))) ∧
          (∀ n p, p ∈ fixedWordBoundary → |‖(J n).symm p‖ - 1| < accuracy tail n / 2) ∧
          (∀ n p, p ∈ fixedWordBoundary → |‖(J n).symm p‖ - 1| < tail) ∧
          Summable (fun n => totalDrift (rows n).incoming (rows n).h (rows n).j) ∧
          (∑' n, totalDrift (rows n).incoming (rows n).h (rows n).j) < tail := by
  classical
  obtain ⟨o,W,F,s,ho,last,B,D,work,enclose,_,_,balls,fr,inside,nested,build⟩ :=
    BingOriginalDenseCrossingBatch.original_dense_crossing_batch budget hb hs
  let T := terminal s
  let H₀ : Chart (T 0) := ⟨(F 1).chart, (s 0).sphere_image⟩
  refine ⟨o,W,F,s,ho,last,B,D,work,enclose,balls,fr,inside,nested,?_⟩
  intro tail htail
  have step (n cutoff previousSize : ℕ) : ∃ row : Row T D B H₀.map tail n,
      cutoff < row.stage ∧ previousSize < row.prefixSize := by
    obtain ⟨N,hN,k,hk,time,g,src,x,y,U,Q,a,b,w,d,first,image,_,_,_,srcEq,entry,_,hd,_,finish⟩ :=
      build (accuracy tail n) (accuracy_pos htail n) (firstBudget H₀.map) le_rfl
        (accuracy tail n) (accuracy_pos htail n) cutoff (max n previousSize)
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
      linarith [accuracy_pos htail n]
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
    exact ⟨{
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
      realized := actual }, hk,(le_max_right n previousSize).trans_lt hN⟩
  choose pick above using step
  let rows : (n : ℕ) → Row T D B H₀.map tail n :=
    Nat.rec (motive := fun n => Row T D B H₀.map tail n) (pick 0 0 0)
      (fun n prev => pick (n+1) prev.stage prev.prefixSize)
  have increasing : StrictMono (fun n => (rows n).stage) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (above (n+1) (rows n).stage (rows n).prefixSize).1
  have growing : StrictMono (fun n => (rows n).prefixSize) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (above (n+1) (rows n).stage (rows n).prefixSize).2
  let costs : ℕ → ℝ := fun n => totalDrift (rows n).incoming (rows n).h (rows n).j
  have costs_le : ∀ n, costs n ≤ accuracy tail n := fun n => (rows n).realized.total_cost.1.le
  have summableCosts : Summable costs := Summable.of_nonneg_of_le
    (fun n => totalDrift_nonneg (rows n).incoming (rows n).h (rows n).j)
    costs_le (summable_accuracy tail)
  refine ⟨rows,increasing,increasing.tendsto_atTop,growing,?_,?_,?_,summableCosts,?_⟩
  · intro i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop i, (summable_accuracy tail).tendsto_atTop_zero.eventually_lt_const hε]
      with n hin hδ
    exact ((rows n).marked_distance (hin.trans_lt (rows n).prefix_gt)).trans hδ
  · intro n p hp
    exact ((rows n).realized.boundary_inverse p hp).2
  · intro n p hp
    have hr := ((rows n).realized.boundary_inverse p hp).2
    exact hr.trans (by linarith [accuracy_le htail n])
  · have total := summableCosts.tsum_le_tsum costs_le (summable_accuracy tail)
    rw [tsum_accuracy] at total
    exact total.trans_lt (half_lt_self htail)

end RauzyN4.BingCofinalDenseCrossings
