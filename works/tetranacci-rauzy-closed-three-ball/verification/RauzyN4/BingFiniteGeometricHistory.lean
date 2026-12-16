import RauzyN4.BingClosedCellSuccessor
import RauzyN4.BingRadialSuccessor
import RauzyN4.BingLateCrossingMotion
import RauzyN4.TetranacciDenseMarkBallReduction

/-! Finite attempts on one physical history. Only candidate terminal indices
are listed. The chart that passes a local test is used at the next node.
Finite branching lets arbitrary attainable depths pay a single infinite run. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContinuousMap
namespace RauzyN4.BingFiniteGeometricHistory
open BingRadialSuccessor (E A S2 RayTest)
open BingClosedCellSuccessor (BoundaryMatching)
open BingTerminalHistory (Frame)
open BingOriginalDenseMarks BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1900000

section FiniteSearch
variable {X : Type*} {size : ℕ → ℕ}

/-- Finite search with a fixed choice function. A failed test has no successor. -/
def reachesDepth (f : (n : ℕ) → X → Fin (size n) → Option X) (l : ℕ) : ℕ → X → Prop :=
  Nat.rec (motive := fun _ => ℕ → X → Prop) (fun _ _ => True)
    (fun _ prev n x => ∃ i y, f n x i = some y ∧ prev (n+1) y) l

theorem reachesDepth_mono {f : (n : ℕ) → X → Fin (size n) → Option X}
    {l L : ℕ} (hle : l ≤ L) {n : ℕ} {x : X} (h : reachesDepth f L n x) :
    reachesDepth f l n x := by
  induction l generalizing n x L with
  | zero => trivial
  | succ l ih =>
    cases L with
    | zero => omega
    | succ L =>
      obtain ⟨i,y,hs,ht⟩ := h
      exact ⟨i,y,hs,ih (Nat.le_of_succ_le_succ hle) ht⟩

theorem exists_deep_child {f : (n : ℕ) → X → Fin (size n) → Option X} {n : ℕ} {x : X}
    (h : ∀ l, reachesDepth f l n x) :
    ∃ i y, f n x i = some y ∧ ∀ l, reachesDepth f l (n+1) y := by
  classical
  by_contra hbad
  have bound (i : Fin (size n)) : ∃ l, ∀ y, f n x i = some y → ¬ reachesDepth f l (n+1) y := by
    cases hi : f n x i with
    | none => exact ⟨0,by simp⟩
    | some y =>
      have hstuck : ¬ ∀ l, reachesDepth f l (n+1) y := fun hh => hbad ⟨i,y,hi,hh⟩
      obtain ⟨l,hl⟩ := not_forall.mp hstuck
      exact ⟨l,by simpa using hl⟩
  choose limit bad using bound
  let L := Finset.univ.sup limit
  obtain ⟨i,y,hy,hl⟩ := h (L+1)
  exact bad i y hy (reachesDepth_mono (Finset.le_sup (f := limit) (Finset.mem_univ i)) hl)

/-- The starts of arbitrarily deep finite attempts agree. At each node
only finitely many labelled one-step choices exist. -/
theorem exists_run_of_finite_depths (f : (n : ℕ) → X → Fin (size n) → Option X)
    (start : X) (hh : ∀ l, reachesDepth f l 0 start) :
    ∃ u : ℕ → X, u 0 = start ∧ ∀ n, ∃ i, f n (u n) i = some (u (n+1)) := by
  classical
  let Deep (n : ℕ) := {x : X // ∀ l, reachesDepth f l n x}
  have advance (n : ℕ) (x : Deep n) : ∃ y : Deep (n+1), ∃ i, f n x.val i = some y.val := by
    obtain ⟨i,y,hi,hy⟩ := exists_deep_child x.property
    exact ⟨⟨y,hy⟩,i,hi⟩
  let u (n : ℕ) : Deep n := Nat.rec (motive := Deep) ⟨start,hh⟩
    (fun j x => (advance j x).choose) n
  exact ⟨fun n => (u n).val,rfl,fun n => (advance n (u n)).choose_spec⟩

end FiniteSearch

/-- Both prepayments depend only on the predecessor chart, fixed compact
work region, and the requested budget. Neither depends on the competing
target surfaces or their triangulations. -/
def rayWidth (H : E ≃ₜ E) {ε : ℝ} (hε : 0 < ε) : ℝ :=
  (BingRadialSuccessor.exists_prepaid_radial_successor H hε).choose

def cellWidth (H : E ≃ₜ E) {Q : Set E} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) : ℝ :=
  (BingClosedCellSuccessor.exists_mesh_threshold H hQ hε hε).choose

def localTest (H : E ≃ₜ E) (T : Set E) {Q : Set E} (hQ : IsCompact Q)
    {ε : ℝ} (hε : 0 < ε) : Prop :=
  RayTest H T (rayWidth H hε) ∨
    ∃ (N : ℕ) (cell : Fin N → Set E), Nonempty (BoundaryMatching cell (H '' A) T) ∧
      ∀ i, cell i ⊆ Q ∧ diam (cell i) < cellWidth H hQ hε

theorem localTest_payoff {H : E ≃ₜ E} {T Q : Set E} (hT : IsClosed T) (hQ : IsCompact Q)
    {ε : ℝ} (hε : 0 < ε) (pay : localTest H T hQ hε) :
    ∃ G : E ≃ₜ E, G '' A = T ∧ (∀ x, dist (G x) (H x) < ε) ∧
      (∀ x, dist (G.symm x) (H.symm x) < ε) := by
  rcases pay with ray | ⟨N,cell,⟨c⟩,bound⟩
  · obtain ⟨G,hg,hf,hi,_⟩ :=
      (BingRadialSuccessor.exists_prepaid_radial_successor H hε).choose_spec.2.2 T hT ray
    exact ⟨G,hg,hf,hi⟩
  · have sm (i : Fin N) := (BingClosedCellSuccessor.exists_mesh_threshold H hQ hε hε
        ).choose_spec.2 _ (bound i).1 (bound i).2
    obtain ⟨G,hg,hf,hi,_⟩ := BingClosedCellSuccessor.exists_controlled_successor H c hε hε
      (fun i => (sm i).1) (fun i => (sm i).2)
    exact ⟨G,hg,hf,hi⟩

abbrev Node := ℕ × (E ≃ₜ E)

/-- A menu entry names a physical terminal. Its next chart is constructed
from the passing local test and becomes the actual predecessor thereafter. -/
def attempt {size : ℕ → ℕ} (menu : (n : ℕ) → Node → Fin (size n) → ℕ)
    (T : ℕ → Set E) (hT : ∀ k, IsClosed (T k)) {Q : Set E} (hQ : IsCompact Q)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (n : ℕ) (u : Node) (i : Fin (size n)) : Option Node := by
  classical
  exact
   let m := menu n u i
   if h : u.1 < m ∧ localTest u.2 (T m) hQ (hb n) then
    some (m,(localTest_payoff (hT m) hQ (hb n) h.2).choose)
   else none

theorem attempt_spec {size : ℕ → ℕ} {menu : (n : ℕ) → Node → Fin (size n) → ℕ}
    {T : ℕ → Set E} {hT : ∀ k, IsClosed (T k)} {Q : Set E} {hQ : IsCompact Q}
    {b : ℕ → ℝ} {hb : ∀ n, 0 < b n} {n : ℕ} {u v : Node} {i : Fin (size n)}
    (he : attempt menu T hT hQ hb n u i = some v) :
    u.1 < v.1 ∧ v.2 '' A = T v.1 ∧ (∀ x, dist (v.2 x) (u.2 x) < b n) ∧
      (∀ x, dist (v.2.symm x) (u.2.symm x) < b n) := by
  classical
  by_cases h : u.1 < menu n u i ∧ localTest u.2 (T (menu n u i)) hQ (hb n)
  · simp only [attempt,dif_pos h,Option.some.injEq] at he
    subst v
    exact ⟨h.1,(localTest_payoff (hT (menu n u i)) hQ (hb n) h.2).choose_spec⟩
  · simp [attempt,h] at he

/-- On the actual prepaid history every boundary point is uniformly close
to the whole terminal, for each index. The chart used to realize the
same set may be changed after a geometric payoff. -/
theorem meets_every_boundary_point {a : E} {C : C(unitInterval × S2,E)} {b : ℕ → ℝ}
    {F : ℕ → Frame a} (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1)))
    (k : ℕ) (G : E ≃ₜ E) (hg : G '' A = (s k).selected.chosen.stage.terminal) :
    ∀ p ∈ fixedWordBoundary, ∃ x ∈ A, dist (G x) p < b k := by
  rw [fixedWordBoundary_eq_embedding_range]
  rintro _ ⟨q,rfl⟩
  let S := (s k).selected
  obtain ⟨t,hm⟩ := S.crosses q
  have hmem := S.on_terminal hm
  let v := BingTerminalCollarCarriers.slabTime S.chosen.lower S.chosen.stage.upper
    S.chosen.stage.upper_after.le t
  change C (v,q) ∈ S.chosen.stage.terminal at hmem
  obtain ⟨x,hx,he⟩ := hg.symm ▸ hmem
  refine ⟨x,hx,?_⟩
  rw [he]
  exact ((S.chosen.close v (BingTerminalCollarCarriers.slabTime_bounds _ _ _ t).1 q).1).trans_le
    S.physical_le

/-- Finite successes imply a single compatible sequence with whole-space
summable increments, plus the bound on the full boundary at every stage. -/
theorem actual_sequence_of_finite_geometric_attempts {a : E} {C : C(unitInterval × S2,E)}
    {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1)))
    (hb : ∀ n, 0 < b n) {Q : Set E} (hQ : IsCompact Q)
    {size : ℕ → ℕ} (menu : (n : ℕ) → Node → Fin (size n) → ℕ)
    (hdepth : ∀ l, reachesDepth
      (attempt menu _ (fun k => (s k).selected.chosen.stage.isPLSphere.isPolyhedron.isCompact.isClosed)
        hQ hb) l 0 (0,(F 1).chart)) :
    ∃ (idx : ℕ → ℕ) (H : ℕ → E ≃ₜ E), StrictMono idx ∧ H 0 = (F 1).chart ∧
      (∀ n, H n '' A = (s (idx n)).selected.chosen.stage.terminal) ∧
      (∀ n x, dist (H n x) (H (n+1) x) ≤ b n) ∧
      (∀ n x, dist ((H n).symm x) ((H (n+1)).symm x) ≤ b n) ∧
      ∀ n p, p ∈ fixedWordBoundary → ∃ x ∈ A, dist (H n x) p < b (idx n) := by
  let T := fun k => (s k).selected.chosen.stage.terminal
  have hc (k) : IsClosed (T k) := (s k).selected.chosen.stage.isPLSphere.isPolyhedron.isCompact.isClosed
  obtain ⟨u,h₀,hn⟩ := exists_run_of_finite_depths (attempt menu T hc hQ hb) _ hdepth
  have move (n) := attempt_spec (hn n).choose_spec
  have im (n : ℕ) : (u n).2 '' A = T (u n).1 := by
    cases n with
    | zero => rw [h₀]; exact (s 0).sphere_image
    | succ n => exact (move n).2.1
  refine ⟨fun n => (u n).1,fun n => (u n).2,strictMono_nat_of_lt_succ (fun n => (move n).1),
    congrArg Prod.snd h₀,im,?_,?_,fun n => meets_every_boundary_point s _ _ (im n)⟩
  · intro n x
    exact (dist_comm _ _).trans_le ((move n).2.2.1 x).le
  · intro n x
    exact (dist_comm _ _).trans_le ((move n).2.2.2 x).le

/-- This condition is entirely finite-depth geometry on one fixed actual
history. The four conclusions concern the literal projected-prefix body. -/
theorem fixed_word_ball_of_finite_geometric_attempts {a : E} {C : C(unitInterval × S2,E)}
    {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1)))
    (hb : ∀ n, 0 < b n) (hs : Summable b) {Q : Set E} (hQ : IsCompact Q)
    {size : ℕ → ℕ} (menu : (n : ℕ) → Node → Fin (size n) → ℕ)
    (hdepth : ∀ l, reachesDepth
      (attempt menu _ (fun k => (s k).selected.chosen.stage.isPLSphere.isPolyhedron.isCompact.isClosed)
        hQ hb) l 0 (0,(F 1).chart)) :
    ∃ h : stablePlane ≃ₜ E,
      h '' closure (range TetranacciFixedWord.projectedPrefix) = closedBall (0:E) 1 ∧
      h '' frontier (closure (range TetranacciFixedWord.projectedPrefix)) = A ∧
      h '' interior (closure (range TetranacciFixedWord.projectedPrefix)) = ball (0:E) 1 ∧
      h '' (closure (range TetranacciFixedWord.projectedPrefix))ᶜ = (closedBall (0:E) 1)ᶜ := by
  obtain ⟨idx,H,hi,_,_,hf,hv,hall⟩ := actual_sequence_of_finite_geometric_attempts s hb hQ menu hdepth
  apply (TetranacciFixedWord.projected_prefix_pair_iff_dense_mark_hits fixedWordBoundary
    (Subset.rfl) subset_closure).2
  refine ⟨H,b,hs,hf,hv,?_⟩
  intro p hp ε hε
  apply Filter.Eventually.frequently
  filter_upwards [(hs.tendsto_atTop_zero.comp hi.tendsto_atTop).eventually_lt_const hε] with n hn
  obtain ⟨x,hx,hd⟩ := hall n p hp
  exact ⟨x,hx,hd.trans hn⟩

end RauzyN4.BingFiniteGeometricHistory
