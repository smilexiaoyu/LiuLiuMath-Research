import RauzyN4.BingInheritedChartFinite
import RauzyN4.BingPhysicalTerminalCells

/-! A finite interval of the actual inside terminal history admits a
single two-cell system and an inherited sequence of relative surgeries.
The common cost is determined by these cells in the physical and initial
inverse coordinates. -/
noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingInheritedChart

open BingRadialSuccessor (E A S2)
open BingClosedCellSuccessor (BoundaryMatching)
open BingTerminalHistory (Frame)
open R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3300000

def terminal {a : E} {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1))) (k : ℕ) : Set E :=
  (s k).selected.chosen.stage.terminal

/-- At every prescribed finite depth the original physical terminal charts
can be joined by actual surgeries, using the specific chart produced at
the preceding step. The two-cell geometry decides a common finite budget. -/
theorem actual_finite_cell_execution {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1))) (k len : ℕ)
    (start : Chart (terminal s k)) :
    ∃ (cell : Bool → Set E)
      (m : ∀ n, n < len → BoundaryMatching cell (terminal s (k+n)) (terminal s (k+(n+1))))
      (d : ℝ), 0 < d ∧
      (∀ i, diam (cell i) < d ∧ diam (start.map.symm '' cell i) < d) ∧
      let charts := execute (T := fun n => terminal s (k+n)) start m
      (∀ n (hn : n < len),
        let H := (charts n (Nat.le_of_lt hn)).map
        let J := (charts (n+1) (Nat.succ_le_of_lt hn)).map
        J = H.trans (cellMotion (m n hn)).ambient ∧
        (∀ x, dist (J x) (H x) < d) ∧ (∀ x, dist (J.symm x) (H.symm x) < d) ∧
        ∀ i x, x ∈ frontier (cell i) → J (H.symm x) = (m n hn).boundary i x) ∧
      ∀ n (hn : n ≤ len),
        let H := (charts n hn).map
        (∀ i, H.symm '' cell i = start.map.symm '' cell i) ∧
        (∀ i, H.symm '' (terminal s (k+n) ∩ cell i) = start.map.symm '' (terminal s k ∩ cell i)) ∧
        (∀ i, H.symm '' (terminal s (k+n) ∩ frontier (cell i)) =
          start.map.symm '' (terminal s k ∩ frontier (cell i))) ∧
        EqOn H.symm start.map.symm (interior (⋃ i, cell i))ᶜ := by
  obtain ⟨cell,hc⟩ := BingPhysicalTerminalCells.actual_common_terminal_cells ha s k len
  let j : Fin (len+1) := ⟨0,by omega⟩
  have hcpt (i : Bool) : IsCompact (cell i) :=
    ((Classical.choice (hc j j)).ball i).isPolyhedron.isCompact
  let m (n : ℕ) (hn : n < len) :
      BoundaryMatching cell (terminal s (k+n)) (terminal s (k+(n+1))) :=
    Classical.choice (hc ⟨n,by omega⟩ ⟨n+1,by omega⟩)
  let Q : Set E := ⋃ i, cell i
  have hQ : IsCompact Q := isCompact_iUnion hcpt
  have hJ : IsCompact (start.map.symm '' Q) := hQ.image start.map.symm.continuous
  let d := max (diam Q) (diam (start.map.symm '' Q)) + 1
  have hd : 0 < d := by
    dsimp [d]
    linarith [le_max_left (diam Q) (diam (start.map.symm '' Q)),Metric.diam_nonneg (s := Q)]
  have hf (i : Bool) : diam (cell i) < d := by
    have h := Metric.diam_mono (subset_iUnion cell i) hQ.isBounded
    dsimp [d]
    linarith [le_max_left (diam Q) (diam (start.map.symm '' Q))]
  have hi (i : Bool) : diam (start.map.symm '' cell i) < d := by
    have h := Metric.diam_mono (image_mono (subset_iUnion cell i)) hJ.isBounded
    dsimp [d]
    linarith [le_max_right (diam Q) (diam (start.map.symm '' Q))]
  refine ⟨cell,m,d,hd,fun i => ⟨hf i,hi i⟩,?_,?_⟩
  · intro n hn
    obtain ⟨he,hs⟩ := execute_step (T := fun n => terminal s (k+n)) start m n hn
    obtain ⟨hfw,hbw⟩ := execute_budget (T := fun n => terminal s (k+n)) start m hd hf hi n hn
    exact ⟨he,hfw,hbw,hs⟩
  · exact execute_retains_geometry (T := fun n => terminal s (k+n)) start m

/-- In particular the two actual consecutive target spheres can be reached
starting with the original paid chart. The second support correction is
composed with the precise map constructed in the first correction. -/
theorem actual_two_inherited_cell_surgeries {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1))) (k : ℕ) :
    ∃ (cell : Bool → Set E)
      (m₀ : BoundaryMatching cell (terminal s k) (terminal s (k+1)))
      (m₁ : BoundaryMatching cell (terminal s (k+1)) (terminal s (k+2)))
      (d : ℝ), 0 < d ∧
      let H₀ := (F (k+1)).chart
      let H₁ := H₀.trans (cellMotion m₀).ambient
      let H₂ := H₁.trans (cellMotion m₁).ambient
      H₁ '' A = terminal s (k+1) ∧ H₂ '' A = terminal s (k+2) ∧
      (∀ x, dist (H₁ x) (H₀ x) < d ∧ dist (H₁.symm x) (H₀.symm x) < d) ∧
      (∀ x, dist (H₂ x) (H₁ x) < d ∧ dist (H₂.symm x) (H₁.symm x) < d) ∧
      (∀ i, H₂.symm '' (terminal s (k+2) ∩ frontier (cell i)) =
        H₀.symm '' (terminal s k ∩ frontier (cell i))) ∧
      EqOn H₂.symm H₀.symm (interior (⋃ i, cell i))ᶜ := by
  let start : Chart (terminal s k) := ⟨(F (k+1)).chart,(s k).sphere_image⟩
  obtain ⟨cell,m,d,hd,_,hsteps,hret⟩ := actual_finite_cell_execution ha s k 2 start
  let H := execute (T := fun n => terminal s (k+n)) start m
  have f₁ := (H 1 (by omega)).image
  have f₂ := (H 2 (by omega)).image
  obtain ⟨_,fw₀,bw₀,_⟩ := hsteps 0 (by omega)
  obtain ⟨_,fw₁,bw₁,_⟩ := hsteps 1 (by omega)
  obtain ⟨_,_,rim,exterior⟩ := hret 2 (by omega)
  exact ⟨cell,m 0 (by omega),m 1 (by omega),d,hd,f₁,f₂,
    fun x => ⟨fw₀ x,bw₀ x⟩,fun x => ⟨fw₁ x,bw₁ x⟩,rim,exterior⟩

end RauzyN4.BingInheritedChart
