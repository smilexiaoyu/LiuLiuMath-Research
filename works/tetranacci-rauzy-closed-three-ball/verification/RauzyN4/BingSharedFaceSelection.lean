import RauzyN4.BingSharedFacePhysical
import Mathlib.Data.Fintype.Pigeonhole

/-! A finite net of the fixed compact tile is chosen before the common
face. Two late trace circles meet precisely the same balls in that net. -/
noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingSharedFaceSelection

open BingRadialSuccessor (E S2)
open BingTerminalHistory (Frame)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart (terminal)
open BingSharedFacePhysical (face PhysicalWitness)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

def TwoSidedNear (δ : ℝ) (A B : Set E) : Prop :=
  (∀ x ∈ A, ∃ y ∈ B, dist x y < δ) ∧ (∀ y ∈ B, ∃ x ∈ A, dist y x < δ)

/-- The number of samples depends only on the compact containing set and
the tolerance. The actual sequence of closed subsets can be chosen later. -/
theorem compact_piece_patterns (ι : Type*) [Fintype ι] {P : Set E} (hP : IsCompact P) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ J : Fin (M+1) → ι → Set E, (∀ i e, J i e ⊆ P) →
      ∃ i j : Fin (M+1), i < j ∧ ∀ e, TwoSidedNear (ε/4) (J i e) (J j e) := by
  classical
  obtain ⟨cs,_,hfin,cover⟩ := hP.finite_cover_balls (show 0 < ε/8 by positivity)
  letI : Fintype ↥cs := hfin.fintype
  let hit (U : Set E) : Finset ↥cs := Finset.univ.filter fun p => (U ∩ ball (p:E) (ε/8)).Nonempty
  let M := Fintype.card (ι → Finset ↥cs)
  refine ⟨M,?_⟩
  intro J built
  let code (i : Fin (M+1)) : ι → Finset ↥cs := fun e => hit (J i e)
  have near (i j : Fin (M+1)) (h : code i = code j) (e : ι) :
      ∀ x ∈ J i e, ∃ y ∈ J j e, dist x y < ε/4 := by
    have equalHit : hit (J i e) = hit (J j e) := congrFun h e
    intro x hx
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (cover (built i e hx))
    let c : ↥cs := ⟨p,hp⟩
    have atI : c ∈ hit (J i e) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hxp⟩
    have atJ : c ∈ hit (J j e) := equalHit ▸ atI
    obtain ⟨y,hy,hyp⟩ := (Finset.mem_filter.mp atJ).2
    have hx' := mem_ball.mp hxp
    have hy' : dist y p < ε/8 := mem_ball.mp hyp
    exact ⟨y,hy,by linarith [dist_triangle_right x y p]⟩
  obtain ⟨i,j,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt code
    (show Fintype.card (ι → Finset ↥cs) < Fintype.card (Fin (M+1)) by
      rw [Fintype.card_fin]; exact Nat.lt_succ_self M)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i,j,h,fun e => ⟨near i j heq e,near j i heq.symm e⟩⟩
  · exact ⟨j,i,h,fun e => ⟨near j i heq.symm e,near i j heq e⟩⟩

theorem compact_trace_patterns {P : Set E} (hP : IsCompact P) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ J : Fin (M+1) → Set E, (∀ i, J i ⊆ P) →
      ∃ i j : Fin (M+1), i < j ∧ TwoSidedNear (ε/4) (J i) (J j) := by
  obtain ⟨M,all⟩ := compact_piece_patterns Unit hP hε
  refine ⟨M,?_⟩
  intro J hJ
  obtain ⟨i,j,lt,near⟩ := all (fun n _ => J n) (fun n _ => hJ n)
  exact ⟨i,j,lt,near ()⟩

private theorem two_bounds {ε : ℝ} (hε : 0 < ε) {U V : Set E} (near : TwoSidedNear (ε/4) U V) :
    TwoSidedNear (ε/2) U V ∧ hausdorffDist U V < ε/2 := by
  have hδ : ε/4 < ε/2 := by linarith
  have hHaus : hausdorffDist U V ≤ ε/4 := by
    apply hausdorffDist_le_of_mem_dist (by positivity)
    · intro x hx
      obtain ⟨y,hy,h⟩ := near.1 x hx
      exact ⟨y,hy,h.le⟩
    · intro y hy
      obtain ⟨x,hx,h⟩ := near.2 y hy
      exact ⟨x,hx,h.le⟩
  refine ⟨⟨?_,?_⟩,hHaus.trans_lt hδ⟩
  · intro x hx
    obtain ⟨y,hy,h⟩ := near.1 x hx
    exact ⟨y,hy,h.trans hδ⟩
  · intro y hy
    obtain ⟨x,hx,h⟩ := near.2 y hy
    exact ⟨x,hx,h.trans hδ⟩

/-- Select two late physical rims after the budget is given. Every point of
either complete rim has a nearby point on the other on the same physical face. -/
theorem actual_late_close_face_and_caps {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {H : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (H n) (H (n+1)))
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N k l : ℕ) (C : Bool → Set E)
      (m₀ : BoundaryMatching C (terminal s 0) (terminal s k))
      (m₁ : BoundaryMatching C (terminal s k) (terminal s l)),
      K < k ∧ k < l ∧ l ≤ N ∧ PhysicalWitness C m₀ m₁ (terminal s (N+1)) ∧
      TwoSidedNear (ε/2) (terminal s k ∩ face C) (terminal s l ∩ face C) ∧
      hausdorffDist (terminal s k ∩ face C) (terminal s l ∩ face C) < ε/2 ∧
      ∀ i : Bool, TwoSidedNear (ε/2) (terminal s k ∩ C i) (terminal s l ∩ C i) ∧
        hausdorffDist (terminal s k ∩ C i) (terminal s l ∩ C i) < ε/2 := by
  obtain ⟨M,choosePair⟩ := compact_piece_patterns (Option Bool) euclideanTile_isCompact hε
  let N := K+1+M
  obtain ⟨C,hC,physical⟩ := BingSharedFacePhysical.actual_shared_face_family ha s N
  let idx (i : Fin (M+1)) := K+1+i.val
  let piece : Option Bool → Set E := fun e => e.elim (face C) C
  let J (i : Fin (M+1)) (e : Option Bool) := terminal s (idx i) ∩ piece e
  have insideTile : euclideanInside ⊆ euclideanTile := by
    rw [euclideanInside_eq_interior]
    exact interior_subset
  have contained (i : Fin (M+1)) (e : Option Bool) : J i e ⊆ euclideanTile := by
    cases e with
    | none => exact fun _ hx => insideTile (hC false hx.2.1)
    | some side => exact fun _ hx => insideTile (hC side hx.2)
  obtain ⟨i,j,ij,near⟩ := choosePair J contained
  have hk : K < idx i := by dsimp [idx]; omega
  have hkl : idx i < idx j := Nat.add_lt_add_left (show i.val < j.val from ij) _
  have hN : idx j ≤ N := by dsimp [idx,N]; have := j.isLt; omega
  obtain ⟨m₀,m₁,phys⟩ := physical 0 (idx i) (idx j) (by omega) hkl hN
  obtain ⟨rim,hd⟩ := two_bounds hε (near none)
  exact ⟨N,idx i,idx j,C,m₀,m₁,hk,hkl,hN,phys,rim,hd,fun side => two_bounds hε (near (some side))⟩

/-- Select two late physical rims after the budget is given. Every point of
either complete rim has a nearby point on the other on the same physical face. -/
theorem actual_late_close_face {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {H : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (H n) (H (n+1)))
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N k l : ℕ) (C : Bool → Set E)
      (m₀ : BoundaryMatching C (terminal s 0) (terminal s k))
      (m₁ : BoundaryMatching C (terminal s k) (terminal s l)),
      K < k ∧ k < l ∧ l ≤ N ∧ PhysicalWitness C m₀ m₁ (terminal s (N+1)) ∧
      TwoSidedNear (ε/2) (terminal s k ∩ face C) (terminal s l ∩ face C) ∧
      hausdorffDist (terminal s k ∩ face C) (terminal s l ∩ face C) < ε/2 := by
  obtain ⟨N,k,l,C,m₀,m₁,hK,hkl,hN,p,near,hHaus,_⟩ := actual_late_close_face_and_caps ha s K ε hε
  exact ⟨N,k,l,C,m₀,m₁,hK,hkl,hN,p,near,hHaus⟩

end RauzyN4.BingSharedFaceSelection
