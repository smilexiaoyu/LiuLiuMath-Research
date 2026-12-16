import RauzyN4.R148FixedNeighborhoodRefinement

/-!
One compatible refinement makes EVERY complete closed leaf small.
The finite cover is selected from source neighborhoods that precede any
current tree.  Its controls are applied successively to the CURRENT tree;
closed-star monotonicity preserves all earlier controls.  No common overlay
of independently drawn trees and no sample-point diameter estimate is used.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148SynchronizedClosedMesh

open R148FiniteJordanProtection R148JordanRefinementTree
open R148OriginalInteriorLeafStars R148FixedNeighborhoodRefinement

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

/-- Simultaneous actual controls are achieved by successive compatible
extensions.  Each local control can be applied to ANY current refinement. -/
theorem refine_finite_open_controls {P : Cell} {ι : Type*}
    (T : Refinement P) (F : Finset ι)
    (N O : ι → Set BoundarySpace)
    (hlocal : ∀ i : ι, ∀ S : Refinement P,
      ∃ U : Refinement P, Refinement.Extends S U ∧
        ∀ z ∈ N i, closedStar U z ⊆ O i) :
    ∃ U : Refinement P, Refinement.Extends T U ∧
      ∀ i ∈ F, ∀ z ∈ N i, closedStar U z ⊆ O i := by
  classical
  induction F using Finset.induction_on generalizing T with
  | empty =>
      refine ⟨T,Refinement.extends_refl T,?_⟩
      intro i hi
      simp at hi
  | @insert i F hi ih =>
      obtain ⟨U,hTU,hU⟩ := ih T
      obtain ⟨V,hUV,hV⟩ := hlocal i U
      refine ⟨V,Refinement.extends_trans hTU hUV,?_⟩
      intro j hj z hz
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hV z hz
      · exact (closedStar_mono hUV z).trans (hU j hj z hz)

/-- The bound concerns every pair in each WHOLE actual closed leaf. -/
def closedMeshBound {P : Cell} (T : Refinement P) (ε : ℝ) : Prop :=
  ∀ E ∈ T.leaves, ∀ a ∈ E.closed, ∀ b ∈ E.closed, dist a b < ε

/-- No geometric certificate is supplied: the accepted fixed-neighborhood
constructor provides the cover before successive refinements begin. -/
theorem exists_compatible_closed_mesh {P : Cell} (T : Refinement P)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Refinement P, Refinement.Extends T U ∧ closedMeshBound U ε := by
  classical
  have hthird : 0 < ε / 3 := by linarith
  choose N hN hpN hNO href using
    (fun p : P.closed => fixed_neighborhood_for_all_refinements
      (p : BoundarySpace) p.property (Metric.ball (p : BoundarySpace) (ε / 3))
      Metric.isOpen_ball (Metric.mem_ball_self hthird))
  have hcover : P.closed ⊆ ⋃ p : P.closed, N p := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hpN ⟨x,hx⟩⟩
  obtain ⟨F,hF⟩ := P.closed_isCompact.elim_finite_subcover N hN hcover
  obtain ⟨U,hTU,hstar⟩ := refine_finite_open_controls T F N
    (fun p : P.closed => Metric.ball (p : BoundarySpace) (ε / 3)) href
  refine ⟨U,hTU,?_⟩
  intro E hE a ha b hb
  obtain ⟨x,hx⟩ := E.closed_nonempty
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (hF (U.leaf_closed_subset hE hx))
  have hEO : E.closed ⊆ Metric.ball (p : BoundarySpace) (ε / 3) :=
    fun y hy => hstar p hp x hxp ⟨E,hE,hx,hy⟩
  have ha' : dist a (p : BoundarySpace) < ε / 3 := hEO ha
  have hb' : dist b (p : BoundarySpace) < ε / 3 := hEO hb
  have ht := dist_triangle a (p : BoundarySpace) b
  rw [dist_comm (p : BoundarySpace) b] at ht
  linarith

/-- A single successive sequence retains every earlier seam and shrinks
the complete closed leaves at all stages.  No disk recognition is claimed. -/
theorem exists_shrinking_compatible_closed_mesh {P : Cell} (T : Refinement P) :
    ∃ S : ℕ → Refinement P,
      Refinement.Extends T (S 0) ∧
      (∀ n : ℕ, Refinement.Extends (S n) (S (n + 1))) ∧
      ∀ n : ℕ, closedMeshBound (S n) ((1 / 2 : ℝ) ^ n) := by
  classical
  let next (n : ℕ) (U : Refinement P) : Refinement P :=
    Classical.choose (exists_compatible_closed_mesh U ((1 / 2 : ℝ) ^ n)
      (pow_pos (by norm_num) n))
  have hnext (n : ℕ) (U : Refinement P) :
      Refinement.Extends U (next n U) ∧
        closedMeshBound (next n U) ((1 / 2 : ℝ) ^ n) :=
    Classical.choose_spec (exists_compatible_closed_mesh U ((1 / 2 : ℝ) ^ n)
      (pow_pos (by norm_num) n))
  let S : ℕ → Refinement P :=
    Nat.rec (next 0 T) (fun n U => next (n + 1) U)
  refine ⟨S,(hnext 0 T).1,?_,?_⟩
  · intro n
    exact (hnext (n + 1) (S n)).1
  · intro n
    cases n with
    | zero => exact (hnext 0 T).2
    | succ n => exact (hnext (n + 1) (S n)).2

end RauzyN4.R148SynchronizedClosedMesh
