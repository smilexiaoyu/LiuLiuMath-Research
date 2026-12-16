import RauzyN4.NontrivialGraphCycle

/-!
Retain a nonzero field-homology detector while extracting a simple
geometric cycle.  Paths with different endpoints are compared in the
actual quotient C₁ / im ∂₂.  Thus deletion of a null detected subwalk
is legitimate even when the base vertex changes.

The chain identities below are the elementary field singular-chain
identities of FieldHurewiczOne (Apache 2.0, DifferentialGeometry
contributors, 2026), exposed here for paths with arbitrary endpoints.
-/

noncomputable section
open Set Topology Classical SimpleGraph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularHomologicalGraphCycle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {k X : Type} [Field k] [TopologicalSpace X]

abbrev OneChainQuotient (k X : Type) [Field k] [TopologicalSpace X] :=
  (fieldSingularChains (k := k) (X := X)).X 1 ⧸
    LinearMap.range ((fieldSingularChains (k := k) (X := X)).d 2 1).hom

def oneChainClass : (fieldSingularChains (k := k) (X := X)).X 1 →ₗ[k]
    OneChainQuotient k X :=
  (LinearMap.range ((fieldSingularChains (k := k) (X := X)).d 2 1).hom).mkQ

def pathClass {a b : X} (p : Path a b) : OneChainQuotient k X :=
  oneChainClass (fieldPathChain (k := k) p)

theorem pathClass_homotopic {a b : X} {p q : Path a b}
    (h : p.Homotopic q) : pathClass (k := k) p = pathClass (k := k) q :=
  (Submodule.Quotient.eq _).mpr (fieldPathChain_sub_mem_range_of_homotopic h)

theorem pathClass_trans {a b c : X} (p : Path a b) (q : Path b c) :
    pathClass (k := k) (p.trans q) = pathClass (k := k) p + pathClass (k := k) q := by
  unfold pathClass
  rw [← map_add]
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨-fieldSimplexChain (k := k) 2 (pathConcatenationSimplex p q), ?_⟩
  rw [map_neg, pathConcatenationSimplex_field_boundary]
  abel

theorem pathClass_refl (a : X) : pathClass (k := k) (Path.refl a) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨fieldSimplexChain (k := k) 2
    (pathConcatenationSimplex (Path.refl a) (Path.refl a)), ?_⟩
  rw [pathConcatenationSimplex_field_boundary, Path.refl_trans_refl, sub_self, zero_add]

theorem pathClass_symm {a b : X} (p : Path a b) :
    pathClass (k := k) p.symm = -pathClass (k := k) p := by
  have h := pathClass_homotopic (k := k) (Path.Homotopic.trans_symm p)
  rw [pathClass_trans, pathClass_refl] at h
  exact eq_neg_of_add_eq_zero_right h

theorem pathClass_cast {a b a' b' : X} (p : Path a b)
    (ha : a' = a) (hb : b' = b) :
    pathClass (k := k) (p.cast ha hb) = pathClass (k := k) p := by
  cases ha
  cases hb
  rfl

theorem pathClass_conjugate {a b : X} (r : Path a b) (p : Path b b) :
    pathClass (k := k) ((r.trans p).trans r.symm) = pathClass (k := k) p := by
  rw [pathClass_trans, pathClass_trans, pathClass_symm]
  abel

/-- On loops, the auxiliary chain quotient detects exactly the actual
first field singular homology class. -/
theorem pathClass_eq_zero_iff {a : X} (p : Path a a) :
    pathClass (k := k) p = 0 ↔ fieldLoopHomologyClass (k := k) p = 0 := by
  constructor
  · intro hp
    have heq : pathClass (k := k) p = pathClass (k := k) (Path.refl a) :=
      hp.trans (pathClass_refl a).symm
    have hmem := (Submodule.Quotient.eq _).mp heq
    exact (fieldLoopHomologyClass_eq_of_sub_mem_range hmem).trans
      (fieldLoopHomologyClass_refl a)
  · intro hp
    have heq := congrArg (fieldSingularHomologyCycleEquiv (k := k) (X := X) 0) hp
    rw [fieldLoopHomologyClass, LinearEquiv.apply_symm_apply, map_zero] at heq
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp heq
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨c, congrArg Subtype.val hc⟩

theorem pathClass_loopPow {a : X} (p : Path a a) (n : ℕ) :
    pathClass (k := k) (loopPow p n) = n • pathClass (k := k) p := by
  induction n with
  | zero => rw [loopPow_zero, pathClass_refl, zero_nsmul]
  | succ n ih =>
      rw [loopPow_succ, pathClass_trans, ih, succ_nsmul]
      exact add_comm _ _

theorem pathClass_loopZPow {a : X} (p : Path a a) (n : ℤ) :
    pathClass (k := k) (loopZPow p n) = n • pathClass (k := k) p := by
  cases n with
  | ofNat n =>
      change pathClass (k := k) (loopPow p n) =
        (n : ℤ) • pathClass (k := k) p
      rw [pathClass_loopPow, natCast_zsmul]
  | negSucc n =>
      rw [loopZPow_negSucc, pathClass_loopPow, pathClass_symm,
        smul_neg, negSucc_zsmul]

section GeometricGraph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

def walkClass (f : C(K.space, X)) {u v : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u v) : OneChainQuotient k X :=
  pathClass ((walkPath p).map f.continuous)

def edgeClass (f : C(K.space, X)) {u v : K.vertices}
    (h : (SimplicialComplex.edgeGraph K).Adj u v) : OneChainQuotient k X :=
  pathClass ((edgePath h).map f.continuous)

theorem walkClass_nil (f : C(K.space, X)) (u : K.vertices) :
    walkClass (k := k) f (Walk.nil : (SimplicialComplex.edgeGraph K).Walk u u) = 0 := by
  unfold walkClass
  rw [walkPath_nil]
  exact pathClass_refl _

theorem walkClass_cons (f : C(K.space, X)) {u v w : K.vertices}
    (h : (SimplicialComplex.edgeGraph K).Adj u v)
    (p : (SimplicialComplex.edgeGraph K).Walk v w) :
    walkClass (k := k) f (Walk.cons h p) = edgeClass (k := k) f h +
      walkClass (k := k) f p := by
  unfold walkClass edgeClass
  rw [walkPath_cons, Path.map_trans, pathClass_trans]

theorem edgeClass_symm (f : C(K.space, X)) {u v : K.vertices}
    (h : (SimplicialComplex.edgeGraph K).Adj u v) :
    edgeClass (k := k) f h.symm = -edgeClass (k := k) f h := by
  unfold edgeClass
  rw [edgePath_symm h, ← Path.map_symm, pathClass_symm]

theorem walkClass_append (f : C(K.space, X)) {u v w : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u v)
    (q : (SimplicialComplex.edgeGraph K).Walk v w) :
    walkClass (k := k) f (p.append q) = walkClass (k := k) f p +
      walkClass (k := k) f q := by
  unfold walkClass
  have h := pathClass_homotopic (k := k) ((walkPath_append p q).map f)
  rw [Path.map_trans, pathClass_trans] at h
  exact h

theorem walkClass_eq_zero_of_length_lt_three (f : C(K.space, X))
    {u : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hp : p.length < 3) : walkClass (k := k) f p = 0 := by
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
                add_zero, he, edgeClass_symm]
              exact neg_add_cancel _
          | cons h'' s =>
              simp only [Walk.length_cons] at hp
              omega

/-- Shortest nonzero detected walks give actual simple cycles, without
reducing the detector modulo two or discarding its rational value. -/
theorem exists_isCycle_of_walkClass_ne_zero (f : C(K.space, X))
    {u : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hp : walkClass (k := k) f p ≠ 0) :
    ∃ (v : K.vertices) (q : (SimplicialComplex.edgeGraph K).Walk v v),
      q.IsCycle ∧ walkClass (k := k) f q ≠ 0 := by
  let P : ℕ → Prop := fun n => ∃ (v : K.vertices)
    (q : (SimplicialComplex.edgeGraph K).Walk v v), q.length = n ∧
      walkClass (k := k) f q ≠ 0
  have hex : ∃ n, P n := ⟨p.length, u, p, rfl, hp⟩
  obtain ⟨v, q, hlen, hnon⟩ := Nat.find_spec hex
  have hshort (w : K.vertices)
      (c : (SimplicialComplex.edgeGraph K).Walk w w)
      (hc : c.length < q.length) : walkClass (k := k) f c = 0 := by
    by_contra h
    have hle : Nat.find hex ≤ c.length := Nat.find_min' hex ⟨w, c, rfl, h⟩
    omega
  refine ⟨v, q, ?_, hnon⟩
  have hthree : 3 ≤ q.length := by
    by_contra h
    exact hnon (walkClass_eq_zero_of_length_lt_three f q (by omega))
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
      have heq : walkClass (k := k) f (Walk.cons h r) = walkClass (k := k) f q' := by
        rw [hr]
        dsimp only [q']
        rw [walkClass_cons f h, walkClass_cons f h,
          walkClass_append f (r₁.append c) r₂, walkClass_append f r₁ c,
          walkClass_append f r₁ r₂, hcnull, add_zero]
      exact hnon (heq.trans hq'null)

theorem exists_isCycle_of_fieldLoopHomologyClass_ne_zero (f : C(K.space, X))
    {u : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hp : fieldLoopHomologyClass (k := k) ((walkPath p).map f.continuous) ≠ 0) :
    ∃ (v : K.vertices) (q : (SimplicialComplex.edgeGraph K).Walk v v),
      q.IsCycle ∧ fieldLoopHomologyClass (k := k) ((walkPath q).map f.continuous) ≠ 0 := by
  obtain ⟨v, q, hq, hnon⟩ := exists_isCycle_of_walkClass_ne_zero (k := k) f p
    (fun h => hp ((pathClass_eq_zero_iff _).mp h))
  exact ⟨v, q, hq, fun h => hnon ((pathClass_eq_zero_iff _).mpr h)⟩

end GeometricGraph
end RauzyN4.AnnularHomologicalGraphCycle
