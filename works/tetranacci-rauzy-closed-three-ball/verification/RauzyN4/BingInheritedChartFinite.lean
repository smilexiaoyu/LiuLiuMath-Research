import RauzyN4.BingInheritedChart

/-! Execute a finite list of actual relative surgeries on a common cell
family. Earlier geometry fixes the source pullbacks for all later moves. -/
noncomputable section

open Set Metric Topology
namespace RauzyN4.BingInheritedChart

open BingRadialSuccessor (E A)
open BingClosedCellSuccessor (BoundaryMatching)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem advance_rim_pullback {ι : Type*} {C : ι → Set E} {S T : Set E}
    {m : BoundaryMatching C S T} (H : Chart S) (g : CellMotion m) (i : ι) :
    (H.advance g).map.symm '' (T ∩ frontier (C i)) = H.map.symm '' (S ∩ frontier (C i)) := by
  have hG : g.ambient '' (S ∩ frontier (C i)) = T ∩ frontier (C i) := by
    rw [Set.image_inter g.ambient.injective, g.target, g.ambient.image_frontier, g.cells i]
  change (H.map.symm ∘ g.ambient.symm) '' (T ∩ frontier (C i)) = _
  rw [Set.image_comp, ← hG]
  have hcancel : g.ambient.symm '' (g.ambient '' (S ∩ frontier (C i))) =
      S ∩ frontier (C i) := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rw [g.ambient.symm_apply_apply]
      exact hy
    · intro hx
      exact ⟨g.ambient x,⟨x,hx,rfl⟩,g.ambient.symm_apply_apply x⟩
  exact congrArg (Set.image H.map.symm) hcancel

/-- The chart at each finite stage is formed by applying that stage's
cell surgery to the chart produced by the preceding stage. -/
def execute {ι : Type*} [Finite ι] {C : ι → Set E} {T : ℕ → Set E} {len : ℕ}
    (start : Chart (T 0)) (matchings : ∀ n, n < len → BoundaryMatching C (T n) (T (n+1))) :
    ∀ n, n ≤ len → Chart (T n) :=
  Nat.rec (motive := fun n => n ≤ len → Chart (T n)) (fun _ => start)
    (fun n prev hn => (prev (Nat.le_of_lt (Nat.lt_of_succ_le hn))).advance
      (cellMotion (matchings n (Nat.lt_of_succ_le hn))))

theorem execute_retains_geometry {ι : Type*} [Finite ι] {C : ι → Set E} {T : ℕ → Set E} {len : ℕ}
    (start : Chart (T 0)) (matchings : ∀ n, n < len → BoundaryMatching C (T n) (T (n+1))) :
    ∀ n (hn : n ≤ len),
      (∀ i, (execute start matchings n hn).map.symm '' C i = start.map.symm '' C i) ∧
      (∀ i, (execute start matchings n hn).map.symm '' (T n ∩ C i) =
        start.map.symm '' (T 0 ∩ C i)) ∧
      (∀ i, (execute start matchings n hn).map.symm '' (T n ∩ frontier (C i)) =
        start.map.symm '' (T 0 ∩ frontier (C i))) ∧
      EqOn (execute start matchings n hn).map.symm start.map.symm (interior (⋃ i, C i))ᶜ := by
  intro n
  induction n with
  | zero =>
    intro hn
    exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl, Set.eqOn_refl _ _⟩
  | succ n ih =>
    intro hn
    let H := execute start matchings n (Nat.le_of_lt (Nat.lt_of_succ_le hn))
    let g := cellMotion (matchings n (Nat.lt_of_succ_le hn))
    obtain ⟨ic,it,ir,ie⟩ := ih (Nat.le_of_lt (Nat.lt_of_succ_le hn))
    exact ⟨fun i => (H.advance_cell_pullback g i).trans (ic i),
      fun i => (H.advance_trace_pullback g i).trans (it i),
      fun i => (advance_rim_pullback H g i).trans (ir i),
      (H.advance_buffer g Subset.rfl).2.trans ie⟩

theorem execute_step {ι : Type*} [Finite ι] {C : ι → Set E} {T : ℕ → Set E} {len : ℕ}
    (start : Chart (T 0)) (matchings : ∀ n, n < len → BoundaryMatching C (T n) (T (n+1)))
    (n : ℕ) (hn : n < len) :
    let H := (execute start matchings n (Nat.le_of_lt hn)).map
    let J := (execute start matchings (n+1) (Nat.succ_le_of_lt hn)).map
    J = H.trans (cellMotion (matchings n hn)).ambient ∧
    ∀ i x, x ∈ frontier (C i) → J (H.symm x) = (matchings n hn).boundary i x := by
  dsimp only
  refine ⟨rfl,?_⟩
  intro i x hx
  let H := (execute start matchings n (Nat.le_of_lt hn)).map
  let g := cellMotion (matchings n hn)
  change g.ambient (H (H.symm x)) = (matchings n hn).boundary i x
  rw [H.apply_symm_apply]
  exact g.skeleton i hx

theorem execute_budget {ι : Type*} [Finite ι] {C : ι → Set E} {T : ℕ → Set E} {len : ℕ}
    (start : Chart (T 0)) (matchings : ∀ n, n < len → BoundaryMatching C (T n) (T (n+1)))
    {d : ℝ} (hd : 0 < d) (hf : ∀ i, diam (C i) < d) (hi : ∀ i, diam (start.map.symm '' C i) < d)
    (n : ℕ) (hn : n < len) :
    let H := (execute start matchings n (Nat.le_of_lt hn)).map
    let J := (execute start matchings (n+1) (Nat.succ_le_of_lt hn)).map
    (∀ x, dist (J x) (H x) < d) ∧ (∀ x, dist (J.symm x) (H.symm x) < d) := by
  dsimp only
  let H := execute start matchings n (Nat.le_of_lt hn)
  have hp (i : ι) : diam (H.map.symm '' C i) < d := by
    rw [(execute_retains_geometry start matchings n (Nat.le_of_lt hn)).1 i]
    exact hi i
  exact H.advance_budget (cellMotion (matchings n hn)) hd hd hf hp

end RauzyN4.BingInheritedChart
