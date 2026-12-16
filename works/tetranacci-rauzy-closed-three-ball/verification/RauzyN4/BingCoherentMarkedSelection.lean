import RauzyN4.BingMarkedPhysicalCells
import RauzyN4.BingCoherentPhysicalMatching
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingCoherentMarkedSelection

open BingRadialSuccessor (E S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (terminal)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFacePhysical (face PhysicalWitness)
open BingSharedFaceCandidates (rimMotion)
open BingSharedFaceSelection (TwoSidedNear compact_piece_patterns)
open BingCoherentPhysicalMatching (between between_mark)
open BingMarkedPhysicalCells (marked_terminal_block physical_for_matches)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
open private two_bounds from RauzyN4.BingSharedFaceSelection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The five compact entries use two named points, one rim, and two whole
caps. The second matching sends each chosen earlier point to its later
entry, through their shared initial label. -/
theorem select_late_marked_traces {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    (z : Bool → E) (hz : ∀ i, z i ∈ terminal s 0) (cutoff : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (N k l : ℕ) (C : Bool → Set E)
      (m₀ : BoundaryMatching C (terminal s 0) (terminal s k))
      (m₁ : BoundaryMatching C (terminal s k) (terminal s l)),
      cutoff < k ∧ k < l ∧ l ≤ N ∧ PhysicalWitness C m₀ m₁ (terminal s (N+1)) ∧
      (∀ i, z i ∈ face C ∧
        let x := (rimMotion m₀).ambient (z i)
        x ∈ terminal s k ∩ face C ∧ m₁.boundary false x ∈ terminal s l ∩ face C ∧
        dist (m₁.boundary false x) x < ρ/4) ∧
      hausdorffDist (terminal s k ∩ face C) (terminal s l ∩ face C) < ρ/2 ∧
      ∀ side, hausdorffDist (terminal s k ∩ C side) (terminal s l ∩ C side) < ρ/2 := by
  classical
  let Tags := Sum Bool (Option Bool)
  obtain ⟨M,pick⟩ := compact_piece_patterns (Sum Bool (Option Bool)) euclideanTile_isCompact hρ
  let N := cutoff+1+M
  let idx (i : Fin (M+1)) : Fin (N+1) := ⟨cutoff+1+i.val,by dsimp [N]; omega⟩
  obtain ⟨C,d,hd,outer,disk,left,right,buf,all⟩ :=
    marked_terminal_block ha s (hz false) (hz true) N
  have inFace (t : Bool) : z t ∈ face C := by cases t <;> assumption
  let matchAt (i : Fin (M+1)) : BoundaryMatching C (terminal s 0) (terminal s (idx i)) :=
    Classical.choice (all 0 (idx i))
  let loc (i : Fin (M+1)) (t : Bool) := (rimMotion (matchAt i)).ambient (z t)
  have hits (i : Fin (M+1)) (t : Bool) : loc i t ∈ terminal s (idx i) ∩ face C := by
    let g := rimMotion (matchAt i)
    exact ⟨g.target.subset (mem_image_of_mem g.ambient (hz t)),
      (g.cells false).subset (mem_image_of_mem g.ambient (inFace t).1),
      (g.cells true).subset (mem_image_of_mem g.ambient (inFace t).2)⟩
  let region (tag : Option Bool) := tag.elim (face C) C
  let entry (i : Fin (M+1)) : Tags → Set E :=
    Sum.elim (fun t => {loc i t}) (fun tag => terminal s (idx i) ∩ region tag)
  have enclosed (i : Fin (M+1)) : terminal s (idx i) ⊆ euclideanTile :=
    ((BingPrepaidRayHistory.ordered_inside_prepaid_sets ha s).inside _).trans
      (by rw [euclideanInside_eq_interior]; exact interior_subset)
  have contained (i : Fin (M+1)) (t : Tags) : entry i t ⊆ euclideanTile := by
    cases t with
    | inl tag =>
      change {loc i tag} ⊆ euclideanTile
      exact singleton_subset_iff.mpr (enclosed i (hits i tag).1)
    | inr tag => exact inter_subset_left.trans (enclosed i)
  obtain ⟨i,j,ij,near⟩ := pick entry contained
  have late : cutoff < (idx i).val := by dsimp [idx]; omega
  have order : (idx i).val < (idx j).val := Nat.add_lt_add_left ij _
  let m₁ := between (matchAt i) (matchAt j)
  have upper : (idx j).val ≤ N := Nat.lt_succ_iff.mp (idx j).isLt
  have p := physical_for_matches ha s hd outer disk buf order upper (matchAt i) m₁
  refine ⟨N,idx i,idx j,C,matchAt i,m₁,late,order,upper,p,?_,?_,?_⟩
  · intro t
    have pt := (near (Sum.inl t)).2 (loc j t) (mem_singleton _)
    change ∃ y ∈ ({loc i t} : Set E), dist (loc j t) y < ρ/4 at pt
    obtain ⟨y,hy,close⟩ := pt
    have eq : m₁.boundary false (loc i t) = loc j t := between_mark _ _ false _
    have measured : dist (m₁.boundary false (loc i t)) (loc i t) < ρ/4 := by
      rw [eq]
      simpa only [mem_singleton_iff.mp hy] using close
    exact ⟨inFace t,hits i t,eq.symm ▸ hits j t,measured⟩
  · exact (two_bounds hρ (near (Sum.inr none))).2
  · intro side
    exact (two_bounds hρ (near (Sum.inr (some side)))).2

end RauzyN4.BingCoherentMarkedSelection
