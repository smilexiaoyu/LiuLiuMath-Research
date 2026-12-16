import RauzyN4.BingCofinalSphereImages

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap
namespace RauzyN4.BingCofinalMarkedTravel

open BingRadialSuccessor (E A)
open BingOriginalDenseMarks (mark sphereParameter)
open BingOriginalDenseCrossingBatch (totalDrift)
open BingCofinalDenseCrossings (Row accuracy)
open BingActualFixedWordThreeColor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000

/-- Supremum on the actual first n+1 parameters of the fixed source sequence. -/
def prefixDrift (n : ℕ) (F G : E ≃ₜ E) : ℝ :=
  ⨆ i : Fin (n+1), dist (G (sphereParameter i.val : E)) (F (sphereParameter i.val : E))

private theorem prefix_nonneg (n : ℕ) (F G : E ≃ₜ E) : 0 ≤ prefixDrift n F G :=
  Real.iSup_nonneg fun _ => dist_nonneg

/-- Pay both whole-space changes within each row and the larger of the two
forward comparisons on the growing prefix between consecutive rows. -/
def cost {T D : ℕ → Set E} {B : Set E} {H₀ : E ≃ₜ E} {tail : ℝ}
    (rows : (n : ℕ) → Row T D B H₀ tail n) (n : ℕ) : ℝ :=
  totalDrift (rows n).incoming (rows n).h (rows n).j +
    max (prefixDrift n (rows n).final (rows (n+1)).incoming)
        (prefixDrift n (rows n).final (rows (n+1)).final)

theorem total_on_growing_prefix {T D : ℕ → Set E} {B : Set E} {H₀ : E ≃ₜ E} {tail : ℝ}
    (rows : (n : ℕ) → Row T D B H₀ tail n) :
    Summable (cost rows) ∧ (∑' n, cost rows n) < tail := by
  have nonneg (n : ℕ) : 0 ≤ cost rows n := add_nonneg
    (BingCofinalDenseCrossings.totalDrift_nonneg _ _ _)
    ((prefix_nonneg _ _ _).trans (le_max_left _ _))
  have point (n : ℕ) (i : Fin (n+1)) :
      dist ((rows (n+1)).incoming (sphereParameter i.val : E)) ((rows n).final (sphereParameter i.val : E)) <
        accuracy tail (n+1) + accuracy tail n ∧
      dist ((rows (n+1)).final (sphereParameter i.val : E)) ((rows n).final (sphereParameter i.val : E)) <
        accuracy tail (n+1) + accuracy tail n := by
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have old := (rows n).marked_distance (hi.trans_lt (rows n).prefix_gt)
    have hl : i.val < (rows (n+1)).prefixSize := i.isLt.trans (rows (n+1)).prefix_gt
    rw [dist_comm] at old
    exact ⟨(dist_triangle _ (mark i.val : E) _).trans_lt
      (add_lt_add ((rows (n+1)).incoming_marked_distance hl) old),
      (dist_triangle _ (mark i.val : E) _).trans_lt (add_lt_add ((rows (n+1)).marked_distance hl) old)⟩
  have bound (n : ℕ) : cost rows n < 2*accuracy tail n := by
    have first : prefixDrift n (rows n).final (rows (n+1)).incoming ≤ accuracy tail (n+1)+accuracy tail n :=
      ciSup_le fun i => (point n i).1.le
    have last : prefixDrift n (rows n).final (rows (n+1)).final ≤ accuracy tail (n+1)+accuracy tail n :=
      ciSup_le fun i => (point n i).2.le
    have half : accuracy tail (n+1) = accuracy tail n/2 := by unfold accuracy; rw [pow_succ]; ring
    have both := max_le first last
    rw [half] at both
    unfold cost
    have localCost : totalDrift (rows n).incoming (rows n).h (rows n).j < accuracy tail n/2 :=
      (rows n).realized.total_cost.2
    linarith only [localCost,both]
  have series : Summable (fun n => 2*accuracy tail n) := (BingCofinalDenseCrossings.summable_accuracy tail).mul_left 2
  have summ := Summable.of_nonneg_of_le nonneg (fun n => (bound n).le) series
  refine ⟨summ,?_⟩
  have total := Summable.tsum_lt_tsum (fun n => (bound n).le) (bound 0) summ series
  rw [tsum_mul_left,BingCofinalDenseCrossings.tsum_accuracy] at total
  linarith

/-- With only a positive total allowance, obtain actual charts indexed once
for all prescribed dense marks. The inter-row component of the proved bill
is the forward drift on the growing finite source prefix. -/
theorem original_marked_travel (tail : ℝ) (htail : 0 < tail) :
    ∃ I J h j : ℕ → E ≃ₜ E,
      (∀ n, J n = ((I n).trans (h n)).trans (j n)) ∧
      (∀ i, Tendsto (fun n => J n (sphereParameter i : E)) atTop (𝓝 (mark i : E))) ∧
      (∀ n q, q ∈ fixedWordBoundary → |‖(J n).symm q‖-1| < accuracy tail n/2) ∧
      (∀ n, hausdorffDist (J n '' A) fixedWordBoundary ≤ accuracy tail n) ∧
      (Summable (fun n => hausdorffDist (J n '' A) fixedWordBoundary) ∧
        (∑' n, hausdorffDist (J n '' A) fixedWordBoundary) ≤ tail/2) ∧
      let bill := fun n => totalDrift (I n) (h n) (j n) +
        max (prefixDrift n (J n) (I (n+1))) (prefixDrift n (J n) (J (n+1)))
      Summable bill ∧ (∑' n, bill n) < tail := by
  let b := fun n : ℕ => (1/2:ℝ)^n
  have pos (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have sum : Summable b := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,family⟩ :=
    BingCofinalDenseCrossings.original_cofinal_dense_crossings b pos sum
  obtain ⟨rows,_,_,_,hit,radial,_⟩ := family tail htail
  exact ⟨fun n => (rows n).incoming,fun n => (rows n).final,
    fun n => (rows n).h,fun n => (rows n).j,fun _ => rfl,hit,radial,
    fun n => BingCofinalSphereImages.sphere_image_hausdorff_le (rows n),
    BingCofinalSphereImages.sphere_image_hausdorff_series rows,total_on_growing_prefix rows⟩

end RauzyN4.BingCofinalMarkedTravel
