import RauzyN4.PinnedLoopCompatible
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
An arbitrary non-null closed walk in a geometric graph contains a
non-null simple cycle.  The test is made in an arbitrary target space,
so an even winding number is not lost by reducing coefficients modulo two.

The proof takes a shortest non-null closed walk, at any vertex.  Every
closed proper subwalk is null, and deleting it would contradict minimality.
No surface, orientability, irreducibility, or product assumption is used.
-/
noncomputable section
open Set Topology Classical SimpleGraph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.NontrivialGraphCycle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}
  {X : Type*} [TopologicalSpace X]

def walkClass (f : C(K.space, X)) {u v : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u v) :
    Path.Homotopic.Quotient (f (vertexPoint K u)) (f (vertexPoint K v)) :=
  Path.Homotopic.Quotient.mk ((walkPath p).map f.continuous)

def edgeClass (f : C(K.space, X)) {u v : K.vertices}
    (h : (SimplicialComplex.edgeGraph K).Adj u v) :
    Path.Homotopic.Quotient (f (vertexPoint K u)) (f (vertexPoint K v)) :=
  Path.Homotopic.Quotient.mk ((edgePath h).map f.continuous)

theorem walkClass_nil (f : C(K.space, X)) (u : K.vertices) :
    walkClass f (Walk.nil : (SimplicialComplex.edgeGraph K).Walk u u) =
      Path.Homotopic.Quotient.refl (f (vertexPoint K u)) := by
  unfold walkClass
  rw [walkPath_nil]
  have hpath : (Path.refl (vertexPoint K u)).map f.continuous =
      Path.refl (f (vertexPoint K u)) := by
    apply Path.ext
    rfl
  rw [hpath, Path.Homotopic.Quotient.mk_refl]

theorem walkClass_cons (f : C(K.space, X)) {u v w : K.vertices}
    (h : (SimplicialComplex.edgeGraph K).Adj u v)
    (p : (SimplicialComplex.edgeGraph K).Walk v w) :
    walkClass f (Walk.cons h p) = (edgeClass f h).trans (walkClass f p) := by
  unfold walkClass edgeClass
  rw [walkPath_cons, Path.map_trans, Path.Homotopic.Quotient.mk_trans]

theorem edgeClass_symm (f : C(K.space, X)) {u v : K.vertices}
    (h : (SimplicialComplex.edgeGraph K).Adj u v) :
    edgeClass f h.symm = (edgeClass f h).symm := by
  unfold edgeClass
  rw [edgePath_symm h, ← Path.map_symm, Path.Homotopic.Quotient.mk_symm]

theorem walkClass_append (f : C(K.space, X)) {u v w : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u v)
    (q : (SimplicialComplex.edgeGraph K).Walk v w) :
    walkClass f (p.append q) = (walkClass f p).trans (walkClass f q) := by
  apply Path.Homotopic.Quotient.eq.mpr
  have h := (walkPath_append p q).map f
  rw [Path.map_trans] at h
  exact h

theorem walkClass_eq_refl_of_length_lt_three (f : C(K.space, X))
    {u : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hp : p.length < 3) :
    walkClass f p = Path.Homotopic.Quotient.refl (f (vertexPoint K u)) := by
  cases p with
  | nil => exact walkClass_nil f u
  | @cons a b _ h q =>
      cases q with
      | nil => exact (h.ne rfl).elim
      | @cons b c _ h' r =>
          cases r with
          | nil =>
              have he : h' = h.symm := Subsingleton.elim _ _
              rw [walkClass_cons f h, walkClass_cons f h', walkClass_nil,
                Path.Homotopic.Quotient.trans_refl, he, edgeClass_symm f h]
              exact Path.Homotopic.Quotient.trans_symm _
          | cons h'' s =>
              simp only [Walk.length_cons] at hp
              omega

/-- A shortest non-null closed walk is a simple cycle.  The base vertex
is allowed to change, which is essential when a nontrivial subloop is
strictly shorter than the original based loop. -/
theorem exists_isCycle_of_walkClass_ne_refl (f : C(K.space, X))
    {u : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hp : walkClass f p ≠ Path.Homotopic.Quotient.refl (f (vertexPoint K u))) :
    ∃ (v : K.vertices) (q : (SimplicialComplex.edgeGraph K).Walk v v),
      q.IsCycle ∧
      walkClass f q ≠ Path.Homotopic.Quotient.refl (f (vertexPoint K v)) := by
  let P : ℕ → Prop := fun n => ∃ (v : K.vertices)
    (q : (SimplicialComplex.edgeGraph K).Walk v v), q.length = n ∧
      walkClass f q ≠ Path.Homotopic.Quotient.refl (f (vertexPoint K v))
  have hex : ∃ n, P n := ⟨p.length, u, p, rfl, hp⟩
  obtain ⟨v, q, hlen, hnon⟩ := Nat.find_spec hex
  have hshort (w : K.vertices)
      (c : (SimplicialComplex.edgeGraph K).Walk w w)
      (hc : c.length < q.length) :
      walkClass f c = Path.Homotopic.Quotient.refl (f (vertexPoint K w)) := by
    by_contra h
    have hle : Nat.find hex ≤ c.length := Nat.find_min' hex ⟨w, c, rfl, h⟩
    omega
  refine ⟨v, q, ?_, hnon⟩
  have hthree : 3 ≤ q.length := by
    by_contra h
    exact hnon (walkClass_eq_refl_of_length_lt_three f q (by omega))
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, hthree⟩
  cases q with
  | nil => exact (by simpa using hthree : False).elim
  | @cons a b _ h r =>
      rw [Walk.tail_cons, Walk.isPath_copy]
      apply Walk.isPath_iff_isSubwalk_imp_nil.mpr
      intro w c hc
      by_contra hcnil
      obtain ⟨r₁, r₂, hr⟩ := hc
      have hcpos : 0 < c.length := Walk.not_nil_iff_lt_length.mp hcnil
      have hclt : c.length < (Walk.cons h r).length := by
        rw [hr]
        simp only [Walk.length_cons, Walk.length_append]
        omega
      have hcnull := hshort w c hclt
      let q' := Walk.cons h (r₁.append r₂)
      have hq'lt : q'.length < (Walk.cons h r).length := by
        rw [hr]
        simp only [q', Walk.length_cons, Walk.length_append]
        omega
      have hq'null := hshort _ q' hq'lt
      have heq : walkClass f (Walk.cons h r) = walkClass f q' := by
        rw [hr]
        dsimp only [q']
        rw [walkClass_cons f h, walkClass_cons f h,
          walkClass_append f (r₁.append c) r₂, walkClass_append f r₁ c,
          walkClass_append f r₁ r₂, hcnull, Path.Homotopic.Quotient.trans_refl]
      exact hnon (heq.trans hq'null)

/-- The same result in the usual nullhomotopy language. -/
theorem exists_isCycle_of_not_homotopic_refl (f : C(K.space, X))
    {u : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hp : ¬ ((walkPath p).map f.continuous).Homotopic
      (Path.refl (f (vertexPoint K u)))) :
    ∃ (v : K.vertices) (q : (SimplicialComplex.edgeGraph K).Walk v v),
      q.IsCycle ∧ ¬ ((walkPath q).map f.continuous).Homotopic
        (Path.refl (f (vertexPoint K v))) := by
  have hp' : walkClass f p ≠ Path.Homotopic.Quotient.refl (f (vertexPoint K u)) :=
    fun h => hp (Path.Homotopic.Quotient.eq.mp h)
  obtain ⟨v, q, hq, hnon⟩ := exists_isCycle_of_walkClass_ne_refl f p hp'
  exact ⟨v, q, hq, fun h => hnon (Path.Homotopic.Quotient.eq.mpr h)⟩

end RauzyN4.NontrivialGraphCycle
