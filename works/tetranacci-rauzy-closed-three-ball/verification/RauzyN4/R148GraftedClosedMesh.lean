import RauzyN4.R148SynchronizedClosedMesh

/-!
Actual shrinking meshes obtained by literal grafting of the existing tree.
Each old leaf is refined separately and its full closed descendants inherit
the accepted mesh bound.  All previous binary nodes and complete seams are
retained by the actual graft constructor.  This extra structural information
lets a finite reference realization be extended leaf by leaf; no reference
realization, disk chart, or cell homeomorphism is assumed here.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148GraftedClosedMesh

open R148FiniteJordanProtection R148JordanRefinementTree
open R148SynchronizedClosedMesh

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

/-- Full closed leaves of a graft inherit the bound from their actual old
leaf's chosen refinement. -/
theorem graft_closedMeshBound {P : Cell} (T : Refinement P)
    (f : ∀ D : Cell, Refinement D) (ε : ℝ)
    (hf : ∀ D ∈ T.leaves, closedMeshBound (f D) ε) :
    closedMeshBound (T.graft f) ε := by
  intro E hE x hx y hy
  obtain ⟨D,hD,hED⟩ := T.graft_leaf_origin f hE
  exact hf D hD E hED x hx y hy

/-- Construct the actual refinement of every complete leaf using BQ;
the result concerns its entire closed leaves, without sampled points. -/
def leafMeshRefinement (ε : ℝ) (hε : 0 < ε) (D : Cell) : Refinement D :=
  Classical.choose (exists_compatible_closed_mesh (.leaf D) ε hε)

theorem leafMeshRefinement_mesh (ε : ℝ) (hε : 0 < ε) (D : Cell) :
    closedMeshBound (leafMeshRefinement ε hε D) ε :=
  (Classical.choose_spec (exists_compatible_closed_mesh (.leaf D) ε hε)).2

/-- One literal graft, retaining all actual old binary nodes, makes every
whole closed leaf small.  No geometry certificate is an input. -/
theorem exists_graft_closed_mesh {P : Cell} (T : Refinement P)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ∀ D : Cell, Refinement D,
      Refinement.Extends T (T.graft f) ∧
      closedMeshBound (T.graft f) ε ∧
      ∀ D : Cell, closedMeshBound (f D) ε := by
  let f := leafMeshRefinement ε hε
  have hf (D : Cell) : closedMeshBound (f D) ε :=
    leafMeshRefinement_mesh ε hε D
  exact ⟨f,T.graft_extends f,graft_closedMeshBound T f ε (fun D _ => hf D),hf⟩

/-- A prescribed positive mesh sequence is achieved by literal successive
grafts.  The old tree occurs as the unchanged outer structure of S 0;
every S n is the unchanged outer structure of S (n+1). -/
theorem exists_grafted_mesh_sequence {P : Cell} (T : Refinement P)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ (F : ℕ → ∀ D : Cell, Refinement D) (S : ℕ → Refinement P),
      S 0 = T.graft (F 0) ∧
      (∀ n, S (n + 1) = (S n).graft (F (n + 1))) ∧
      Refinement.Extends T (S 0) ∧
      (∀ n, Refinement.Extends (S n) (S (n + 1))) ∧
      (∀ n, closedMeshBound (S n) (ε n)) ∧
      ∀ n (D : Cell), closedMeshBound (F n D) (ε n) := by
  let F : ℕ → ∀ D : Cell, Refinement D :=
    fun n => leafMeshRefinement (ε n) (hε n)
  have hF (n : ℕ) (D : Cell) : closedMeshBound (F n D) (ε n) :=
    leafMeshRefinement_mesh (ε n) (hε n) D
  let S : ℕ → Refinement P :=
    Nat.rec (T.graft (F 0)) (fun n U => U.graft (F (n + 1)))
  refine ⟨F,S,rfl,fun _ => rfl,T.graft_extends (F 0),?_,?_,hF⟩
  · intro n
    exact (S n).graft_extends (F (n + 1))
  · intro n
    cases n with
    | zero => exact graft_closedMeshBound T (F 0) (ε 0) (fun D _ => hF 0 D)
    | succ n =>
      exact graft_closedMeshBound (S n) (F (n + 1)) (ε (n + 1))
        (fun D _ => hF (n + 1) D)

/-- The actual dyadic shrinking construction with explicit grafts, rather
than only the weaker closed-cover extension relation. -/
theorem exists_grafted_shrinking_closed_mesh {P : Cell} (T : Refinement P) :
    ∃ (F : ℕ → ∀ D : Cell, Refinement D) (S : ℕ → Refinement P),
      S 0 = T.graft (F 0) ∧
      (∀ n, S (n + 1) = (S n).graft (F (n + 1))) ∧
      Refinement.Extends T (S 0) ∧
      (∀ n, Refinement.Extends (S n) (S (n + 1))) ∧
      (∀ n, closedMeshBound (S n) ((1 / 2 : ℝ) ^ n)) ∧
      ∀ n (D : Cell), closedMeshBound (F n D) ((1 / 2 : ℝ) ^ n) :=
  exists_grafted_mesh_sequence T (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => pow_pos (by norm_num) n)

end RauzyN4.R148GraftedClosedMesh
