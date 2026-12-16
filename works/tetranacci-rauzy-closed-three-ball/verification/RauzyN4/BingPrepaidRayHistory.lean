import RauzyN4.BingFirstRayLimit
import RauzyN4.BingLateCrossingMotion

/-! The same inside history that supplies the prepaid crossing windows also
supplies whole-chart ray crossings and the ordered first contacts. -/

noncomputable section

open Set Metric Filter Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingPrepaidRayHistory

open BingTerminalHistory BingTerminalCollarSelection BingFirstRayLimit
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

local notation "B" => range boundaryEmbedding

/-- The actual chart recursion and its auxiliary model have the same
physical protection core at the end of each step. -/
theorem ordered_inside_prepaid_sets {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1))) :
    OrderedInsideRaySets
      (fun n => (s n).selected.chosen.stage.terminal)
      (fun n => (s n).selected.chosen.stage.protection) b := by
  let T (n : ℕ) := (s n).selected.chosen.stage.terminal
  let P (n : ℕ) := (s n).selected.chosen.stage.protection
  have hprotected (n : ℕ) : (F n).core ⊆ P n := by
    intro x hx
    exact (s n).selected.chosen.stage.protection_contains (Or.inl hx)
  have haccum (n : ℕ) : P n ∪ T n ⊆ (F (n+1)).core := by
    rw [(s n).next_core]
    exact (s n).selected.accumulated
  have hmono : Monotone (fun n => (F n).core) :=
    monotone_nat_of_le_succ fun n =>
      (hprotected n).trans (subset_union_left.trans (haccum n))
  refine {
    inside := ?_
    closed := fun n => (s n).selected.chosen.stage.isPLSphere.isPolyhedron.isCompact.isClosed
    connected := fun n => (s n).selected.chosen.stage.isPLSphere.isConnected
    chartable := fun n => ⟨(F (n+1)).chart,(s n).sphere_image⟩
    separates := fun n => (s n).selected.chosen.stage.separates_protection
    earlier_in_protection := ?_
    thin := ?_ }
  · intro n x hx
    have h := ((s n).selected.chosen.stage.terminal_subset hx).1
    rwa [boundaryEmbedding_range,connectedComponentIn_eq_inside ha] at h
  · intro n m hnm x hx
    exact hprotected m (hmono (Nat.succ_le_of_lt hnm) (haccum n (Or.inr hx)))
  · intro n x hx
    exact thickening_mono (min_le_left _ _) B ((s n).selected.chosen.stage.terminal_subset hx).2

/-- Fix an actual earlier chart from the prepaid recursion. All directions
hit every later actual terminal, with a shared finite exterior endpoint. -/
theorem exists_uniform_prepaid_ray_crossings {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1))) (k : ℕ) :
    let G := (F (k+1)).chart
    ∃ R : ℝ, 1 < R ∧ (∀ q : S2, G (R • (q : E)) ∈ euclideanOutside) ∧
      ∀ m, k < m → ∀ q : S2, ∃ t ∈ Ioo (1 : ℝ) R,
        G (t • (q : E)) ∈ (s m).selected.chosen.stage.terminal :=
  exists_ordered_inside_ray_crossings (ordered_inside_prepaid_sets ha s)
    k (F (k+1)).chart (s k).sphere_image

/-- Along that same prepaid history, exterior first contacts increase to
the first contact of the original boundary in each chart direction. -/
theorem exists_prepaid_first_ray_limit {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1)))
    (hb : Tendsto b atTop (𝓝 0)) (k : ℕ) :
    let G := (F (k+1)).chart
    let T (n : ℕ) := (s n).selected.chosen.stage.terminal
    ∃ (R : ℝ) (r : ℕ → S2 → ℝ) (rB : S2 → ℝ),
      1 < R ∧
      (∀ q : S2, G (R • (q : E)) ∈ euclideanOutside) ∧
      (∀ n q, IsLeast (contactRadii G R (T (k+1+n)) q) (r n q)) ∧
      (∀ q, IsLeast (contactRadii G R B q) (rB q)) ∧
      (∀ n q, r n q ∈ Ioo (1 : ℝ) R) ∧
      (∀ q, rB q ∈ Ioo (1 : ℝ) R) ∧
      (∀ q, StrictMono (fun n => r n q)) ∧
      (∀ n q, r n q < rB q) ∧
      (∀ q, Tendsto (fun n => r n q) atTop (𝓝 (rB q))) ∧
      (∀ n, LowerSemicontinuous (r n)) ∧ LowerSemicontinuous rB ∧
      ∀ K : Set (S2 × ℝ), IsCompact K →
        (∀ z ∈ K, 1 ≤ z.2 ∧ z.2 < rB z.1) →
        ∀ᶠ n in atTop, ∀ z ∈ K, G (z.2 • (z.1 : E)) ∉ T (k+1+n) :=
  exists_first_ray_limit_of_ordered_inside (ordered_inside_prepaid_sets ha s)
    hb k (F (k+1)).chart (s k).sphere_image

/-- There is an actual inside recursion with the original prepaid windows
and the ordered physical hypotheses for every chart. -/
theorem exists_inside_prepaid_ray_history (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ (a : E) (C : C(unitInterval × S2,E)) (F : ℕ → Frame a)
      (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1))),
      a ∈ euclideanInside ∧ (∀ q, C (1,q) = boundaryEmbedding q) ∧
      OrderedInsideRaySets
        (fun n => (s n).selected.chosen.stage.terminal)
        (fun n => (s n).selected.chosen.stage.protection) b := by
  obtain ⟨a,ha⟩ := euclideanInside_isConnected.nonempty
  have haB : a ∈ fixedWordBoundaryᶜ := by
    rw [fixedWordBoundary_eq_embedding_range,boundaryEmbedding_range,← euclideanInside_union_outside]
    exact Or.inl ha
  obtain ⟨C,F,hEnd,⟨s⟩⟩ := BingLateCrossingMotion.exists_history a haB b hb
  exact ⟨a,C,F,s,ha,hEnd,ordered_inside_prepaid_sets ha s⟩

end RauzyN4.BingPrepaidRayHistory
