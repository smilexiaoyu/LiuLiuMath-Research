import RauzyN4.BingInheritedChart

/-! A finite menu supplies concrete relative cell data for the current
chart. Each successful entry advances that chart, along with its labelled
points. The fixed-word conclusion consumes paths in this very menu. -/
noncomputable section

open Set Metric Filter Topology
open scoped ContinuousMap

namespace RauzyN4.BingInheritedChart

open BingRadialSuccessor (E A S2)
open BingClosedCellSuccessor (BoundaryMatching)
open BingFiniteGeometricHistory (reachesDepth exists_run_of_finite_depths meets_every_boundary_point)
open BingTerminalHistory (Frame)
open BingOriginalDenseMarks BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- Labels can include the individual points of every model seam. -/
structure Node (T : ℕ → Set E) (κ : Type*) where
  index : ℕ
  chart : Chart (T index)
  label : κ → E
  on_terminal : ∀ j, label j ∈ T index

/-- The boundary maps are supplied on physical cells. Inverse budgets are
tested against the exact map stored at the current node. -/
structure Candidate {T : ℕ → Set E} {κ : Type*}
    (u : Node T κ) (budget : ℝ) (buffer : Set E) where
  nextIndex : ℕ
  later : u.index < nextIndex
  count : ℕ
  cell : Fin count → Set E
  matching : BoundaryMatching cell (T u.index) (T nextIndex)
  mesh : ∀ i, diam (cell i) < budget
  inverseMesh : ∀ i, diam (u.chart.map.symm '' cell i) < budget
  buffer_clear : buffer ⊆ (interior (⋃ i, cell i))ᶜ
  labelCell : κ → Fin count
  label_frontier : ∀ j, u.label j ∈ frontier (cell (labelCell j))

def Candidate.next {T : ℕ → Set E} {κ : Type*} {u : Node T κ}
    {budget : ℝ} {buffer : Set E} (c : Candidate u budget buffer) : Node T κ where
  index := c.nextIndex
  chart := u.chart.advance (cellMotion c.matching)
  label j := c.matching.boundary (c.labelCell j) (u.label j)
  on_terminal j := by
    rw [← (cellMotion c.matching).skeleton _ (c.label_frontier j)]
    exact (cellMotion c.matching).target.subset (mem_image_of_mem _ (u.on_terminal j))

theorem Candidate.next_spec {T : ℕ → Set E} {κ : Type*} {u : Node T κ}
    {budget : ℝ} {buffer : Set E} (c : Candidate u budget buffer) (hb : 0 < budget) :
    u.index < c.next.index ∧
    (∀ x, dist (c.next.chart.map x) (u.chart.map x) < budget) ∧
    (∀ x, dist (c.next.chart.map.symm x) (u.chart.map.symm x) < budget) ∧
    (∀ j, c.next.chart.map.symm (c.next.label j) = u.chart.map.symm (u.label j)) ∧
    EqOn c.next.chart.map.symm u.chart.map.symm buffer := by
  have h := u.chart.advance_budget (cellMotion c.matching) hb hb c.mesh c.inverseMesh
  exact ⟨c.later,h.1,h.2,
    fun j => u.chart.advance_skeleton_pullback (cellMotion c.matching) (c.label_frontier j),
    (u.chart.advance_buffer (cellMotion c.matching) c.buffer_clear).2⟩

/-- The finite list may depend on the generated chart and its labels. Its
entries give the local construction data, allowing multiple geometric
candidates even for a single later terminal. -/
def attempt {T : ℕ → Set E} {κ : Type*} {b : ℕ → ℝ} {size : ℕ → ℕ} {B : Set E}
    (menu : (n : ℕ) → (u : Node T κ) → Fin (size n) → Option (Candidate u (b n) B))
    (n : ℕ) (u : Node T κ) (i : Fin (size n)) : Option (Node T κ) :=
  (menu n u i).map Candidate.next

theorem attempt_spec {T : ℕ → Set E} {κ : Type*} {b : ℕ → ℝ} {size : ℕ → ℕ} {B : Set E}
    {menu : (n : ℕ) → (u : Node T κ) → Fin (size n) → Option (Candidate u (b n) B)}
    {n : ℕ} {u v : Node T κ} {i : Fin (size n)} (hb : 0 < b n)
    (he : attempt menu n u i = some v) :
    u.index < v.index ∧ (∀ x, dist (v.chart.map x) (u.chart.map x) < b n) ∧
    (∀ x, dist (v.chart.map.symm x) (u.chart.map.symm x) < b n) ∧
    (∀ j, v.chart.map.symm (v.label j) = u.chart.map.symm (u.label j)) ∧
    EqOn v.chart.map.symm u.chart.map.symm B := by
  cases hm : menu n u i with
  | none => simp [attempt,hm] at he
  | some c =>
    simp [attempt,hm] at he
    subst v
    exact c.next_spec hb

theorem run_of_retained_depths {T : ℕ → Set E} {κ : Type*} {b : ℕ → ℝ}
    {size : ℕ → ℕ} {B : Set E}
    (menu : (n : ℕ) → (u : Node T κ) → Fin (size n) → Option (Candidate u (b n) B))
    (u₀ : Node T κ) (hdepth : ∀ l, reachesDepth (attempt menu) l 0 u₀)
    (hb : ∀ n, 0 < b n) :
    ∃ u : ℕ → Node T κ, u 0 = u₀ ∧ StrictMono (fun n => (u n).index) ∧
      (∀ n x, dist ((u n).chart.map x) ((u (n+1)).chart.map x) ≤ b n) ∧
      (∀ n x, dist ((u n).chart.map.symm x) ((u (n+1)).chart.map.symm x) ≤ b n) ∧
      (∀ n j, (u n).chart.map.symm ((u n).label j) = u₀.chart.map.symm (u₀.label j)) ∧
      ∀ n, EqOn (u n).chart.map.symm u₀.chart.map.symm B := by
  obtain ⟨u,hzero,hrun⟩ := exists_run_of_finite_depths (attempt menu) u₀ hdepth
  have step (n : ℕ) := attempt_spec (hb n) (hrun n).choose_spec
  refine ⟨u,hzero,strictMono_nat_of_lt_succ fun n => (step n).1,
    fun n x => (dist_comm _ _).trans_le (((step n).2.1 x).le),
    fun n x => (dist_comm _ _).trans_le (((step n).2.2.1 x).le),?_,?_⟩
  · intro n j
    induction n with
    | zero => rw [hzero]
    | succ n ih => exact ((step n).2.2.2.1 j).trans ih
  · intro n
    induction n with
    | zero =>
      rw [hzero]
      exact Set.eqOn_refl _ _
    | succ n ih => exact (step n).2.2.2.2.trans ih

/-- The explicit-menu fallback supplies one ambient straightening for the
closure of the literal prefix range, its boundary, and both open sides. -/
theorem fixed_word_ball_of_retained_depths {a : E} {C : C(unitInterval × S2,E)}
    {b budget : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1)))
    (ht : Tendsto b atTop (𝓝 0)) (hb : ∀ n, 0 < budget n) (hs : Summable budget)
    {κ : Type*} {size : ℕ → ℕ} {B : Set E}
    {u₀ : Node (fun k => (s k).selected.chosen.stage.terminal) κ}
    (menu : (n : ℕ) → (u : Node (fun k => (s k).selected.chosen.stage.terminal) κ) →
      Fin (size n) → Option (Candidate u (budget n) B))
    (hdepth : ∀ l, reachesDepth (attempt menu) l 0 u₀) :
    ∃ h : stablePlane ≃ₜ E,
      h '' closure (range TetranacciFixedWord.projectedPrefix) = closedBall (0:E) 1 ∧
      h '' frontier (closure (range TetranacciFixedWord.projectedPrefix)) = A ∧
      h '' interior (closure (range TetranacciFixedWord.projectedPrefix)) = ball (0:E) 1 ∧
      h '' (closure (range TetranacciFixedWord.projectedPrefix))ᶜ = (closedBall (0:E) 1)ᶜ := by
  obtain ⟨u,_,hi,hf,hv,_,_⟩ := run_of_retained_depths menu u₀ hdepth hb
  apply (TetranacciFixedWord.projected_prefix_pair_iff_dense_mark_hits fixedWordBoundary
    (Subset.rfl) subset_closure).2
  refine ⟨fun n => (u n).chart.map,budget,hs,hf,hv,?_⟩
  intro p hp ε hε
  apply Filter.Eventually.frequently
  filter_upwards [(ht.comp hi.tendsto_atTop).eventually_lt_const hε] with n hn
  obtain ⟨x,hx,hd⟩ := meets_every_boundary_point s (u n).index (u n).chart.map
    (u n).chart.image p hp
  exact ⟨x,hx,hd.trans hn⟩

end RauzyN4.BingInheritedChart
