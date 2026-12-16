import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-! Selection of separated compact sets approaching a compact set in a metric space. -/

open Set Filter
open scoped Topology

namespace RauzyN4.BingAmbientShellSelection

/-- Each selected set misses a positive thickening of `B` which contains every
later selected set. The selection also meets any prescribed positive error budgets. -/
theorem exists_separated_subsequence_of_thickening
    {X : Type*} [MetricSpace X] {B : Set X} {T : ℕ → Set X} {η s : ℕ → ℝ}
    (hB : IsCompact B) (hT : ∀ n, IsCompact (T n))
    (hdis : ∀ n, Disjoint (T n) B)
    (hnear : ∀ n, T n ⊆ Metric.thickening (η n) B)
    (hη : Tendsto η atTop (𝓝 0)) (hs : ∀ n, 0 < s n) :
    ∃ (k : ℕ → ℕ) (r : ℕ → ℝ),
      StrictMono k ∧ (∀ n, η (k n) ≤ s n) ∧ (∀ i, 0 < r i) ∧
      (∀ i, Disjoint (Metric.thickening (r i) B) (T (k i))) ∧
      (∀ i j : ℕ, i < j → T (k j) ⊆ Metric.thickening (r i) B) ∧
      Pairwise (fun i j : ℕ => Disjoint (T (k i)) (T (k j))) := by
  classical
  have hgap (i : ℕ) :
      ∃ δ : ℝ, 0 < δ ∧ Disjoint (Metric.thickening δ B) (T i) := by
    obtain ⟨δ, hδ, hsub⟩ := hB.exists_thickening_subset_open
      (hT i).isClosed.isOpen_compl (hdis i).subset_compl_left
    exact ⟨δ, hδ, Set.disjoint_left.mpr fun _ hx => hsub hx⟩
  choose gap hgap_pos hgap_dis using hgap
  have cutoff (a : ℝ) (ha : 0 < a) : ∃ N : ℕ, ∀ n ≥ N, η n < a :=
    Filter.eventually_atTop.1 (hη.eventually_lt_const ha)
  choose budgetIndex hbudgetIndex using fun n => cutoff (s n) (hs n)
  choose gapIndex hgapIndex using fun n => cutoff (gap n) (hgap_pos n)
  let k : ℕ → ℕ := fun n => Nat.recOn n (budgetIndex 0)
    (fun i prev => max (prev + 1) (max (budgetIndex (i + 1)) (gapIndex prev)))
  have hstep (i : ℕ) :
      k (i + 1) = max (k i + 1) (max (budgetIndex (i + 1)) (gapIndex (k i))) := rfl
  have hmono : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [hstep i]
    exact (Nat.lt_succ_self (k i)).trans_le (le_max_left _ _)
  have hbudget (i : ℕ) : budgetIndex i ≤ k i := by
    cases i with
    | zero => exact le_rfl
    | succ i =>
        rw [hstep i]
        exact (le_max_left _ _).trans (le_max_right _ _)
  have hnext (i : ℕ) : gapIndex (k i) ≤ k (i + 1) := by
    rw [hstep i]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hinside (i j : ℕ) (hij : i < j) :
      T (k j) ⊆ Metric.thickening (gap (k i)) B := by
    have hindex : gapIndex (k i) ≤ k j :=
      (hnext i).trans (hmono.monotone (Nat.succ_le_of_lt hij))
    exact (hnear (k j)).trans
      (Metric.thickening_mono (hgapIndex (k i) (k j) hindex).le B)
  refine ⟨k, fun i => gap (k i), hmono, fun i => (hbudgetIndex i (k i) (hbudget i)).le,
    fun i => hgap_pos (k i), fun i => hgap_dis (k i), hinside, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact ((hgap_dis (k i)).mono_left (hinside i j hij)).symm
  · exact (hgap_dis (k j)).mono_left (hinside j i hji)

end RauzyN4.BingAmbientShellSelection
