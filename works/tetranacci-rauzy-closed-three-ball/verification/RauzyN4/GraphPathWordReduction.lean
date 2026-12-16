import RauzyN4.GraphGlobalGluing

/-! EVERY continuous path in the concrete abstract graph has a global finite
word normal form, rel its endpoints. At vertex endpoints there are no residual
partial edges. The resulting word passes the existing Boolean chain checker.
Parallel edges and loops are retained by Incidence's private-vertex model. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph
set_option maxHeartbeats 3000000
variable {V : Type*} [DecidableEq V]
variable (R : V → V → Prop)
open StarSubdivision

private theorem homotopic_endpoint_cast {X : Type*} [TopologicalSpace X]
    {a b c d : X} {p q : Path a b} (ha : c=a) (hb : d=b) (h : p.Homotopic q) :
    (p.cast ha hb).Homotopic (q.cast ha hb) := by
  subst c; subst d; exact h

theorem vertex_star_iff (a b : V) : vertexPoint R a ∈ star R b ↔ a=b := by
  change 0<vertex a b ↔ a=b
  by_cases h : a=b
  · subst b; simp [vertex]
  · simp [vertex,Ne.symm h,h]

theorem radial_at_vertex (a : V) (h : vertexPoint R a ∈ star R a) :
    radial R a (vertexPoint R a) h=Path.refl (vertexPoint R a) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  funext k
  change (1-(t:ℝ))*vertex a k+(t:ℝ)*vertex a k=vertex a k
  ring

/-- The general normal form includes short explicit endpoint spokes when
an endpoint is not a vertex. The finite middle word is globally composable. -/
theorem arbitrary_path_normal_form {x y : Realization R} (p : Path x y) :
    ∃ a b : V,∃ hx : x ∈ star R a,∃ hy : y ∈ star R b,
      ∃ w : FiniteWalk R a b,
        p.Homotopic (((radial R a x hx).trans w.path).trans (radial R b y hy).symm) := by
  let D : StarSubdivision R p.toContinuousMap := Classical.choice
    (LoopSubdivision.exists_subdivision p.toContinuousMap (star R) (star_isOpen R)
      (fun t => stars_cover R (p t)))
  have h0 : x=p (D.time 0) := by rw [D.start,Path.source]
  have hN : y=p (D.time D.length) := by rw [D.terminal D.length le_rfl,Path.target]
  have hx : x ∈ star R (D.label 0) := by
    have h := atStart D 0
    change p (D.time 0) ∈ star R (D.label 0) at h
    rwa [← h0] at h
  have hy : y ∈ star R (D.label D.length) := by
    have h := atStart D D.length
    change p (D.time D.length) ∈ star R (D.label D.length) at h
    rwa [← hN] at h
  have hr0 : (spoke D 0).cast h0 rfl=radial R (D.label 0) x hx := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change mix (D.label 0) t (p (D.time 0)).val=mix (D.label 0) t x.val
    rw [← h0]
  have hrN : (spoke D D.length).cast hN rfl=radial R (D.label D.length) y hy := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change mix (D.label D.length) t (p (D.time D.length)).val=mix (D.label D.length) t y.val
    rw [← hN]
  have hparam : (prefixPath D D.length).cast h0 hN=D.reparametrize := by
    apply Path.ext
    funext t
    rfl
  have hh := homotopic_endpoint_cast h0 hN (GraphGluing.prefix_normal_form D D.length)
  rw [hparam] at hh
  have he : (((spoke D 0).trans (walk D D.length).path).trans (spoke D D.length).symm).cast h0 hN=
      ((radial R (D.label 0) x hx).trans (walk D D.length).path).trans
        (radial R (D.label D.length) y hy).symm := by
    rw [Path.cast_trans _ _ h0 rfl hN,Path.cast_trans _ _ h0 rfl rfl,
      Path.cast_symm _ hN rfl,Path.cast_rfl_rfl,hr0,hrN]
  rw [he] at hh
  have hstart : p.Homotopic D.reparametrize := ⟨D.original_homotopy⟩
  exact ⟨D.label 0,D.label D.length,hx,hy,walk D D.length,hstart.trans hh⟩

/-- Main global result: an arbitrary continuous path with vertex endpoints
is homotopic rel endpoints to a finite elementary edge walk. -/
theorem arbitrary_vertex_path_finite_walk (a b : V)
    (p : Path (vertexPoint R a) (vertexPoint R b)) :
    ∃ w : FiniteWalk R a b,p.Homotopic w.path := by
  obtain ⟨u,v,hu,hv,w,H⟩ := arbitrary_path_normal_form R p
  have ha : a=u := (vertex_star_iff R a u).mp hu
  have hb : b=v := (vertex_star_iff R b v).mp hv
  subst u; subst v
  rw [radial_at_vertex,radial_at_vertex] at H
  exact ⟨w,H.trans (((Path.Homotopic.refl_trans w.path).hcomp
    (Path.Homotopic.refl (Path.refl (vertexPoint R b)))).trans (Path.Homotopic.trans_refl w.path))⟩

/-- No regularity or pre-existing edge-word description of p is required.
The endpoint-chain Boolean evaluates to true by a kernel-checked proof. -/
theorem arbitrary_vertex_path_checked_word (a b : V)
    (p : Path (vertexPoint R a) (vertexPoint R b)) :
    ∃ w : PathWords.Word (DirectedStep R),
      ∃ h : PathWords.checked (elementaryGraph R) a b w=true,
        p.Homotopic (PathWords.path (elementaryGraph R) a b w h) := by
  obtain ⟨w,hw⟩ := arbitrary_vertex_path_finite_walk R a b p
  exact ⟨w.word,w.word_checked,by rwa [w.path_eq_checked_word] at hw⟩

theorem arbitrary_vertex_loop_checked_word (a : V)
    (p : Path (vertexPoint R a) (vertexPoint R a)) :
    ∃ w : PathWords.Word (DirectedStep R),
      ∃ h : PathWords.checked (elementaryGraph R) a a w=true,
        p.Homotopic (PathWords.path (elementaryGraph R) a a w h) :=
  arbitrary_vertex_path_checked_word R a a p

/-- Every given continuous positive realization preserves the entire
rel-endpoint reduction; it need not be injective. No converse lift is claimed. -/
theorem mapped_vertex_path_checked_word {X : Type*} [TopologicalSpace X]
    (F : C(Realization R,X)) (a b : V) (p : Path (vertexPoint R a) (vertexPoint R b)) :
    ∃ w : PathWords.Word (DirectedStep R),
      ∃ h : PathWords.checked (elementaryGraph R) a b w=true,
        (p.map F.continuous).Homotopic ((PathWords.path (elementaryGraph R) a b w h).map F.continuous) := by
  obtain ⟨w,h,hh⟩ := arbitrary_vertex_path_checked_word R a b p
  exact ⟨w,h,hh.map F⟩

private theorem cancel_spoke {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient x z) :
    p.trans (p.symm.trans q)=q := by
  rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private theorem unframe_homotopy {X : Type*} [TopologicalSpace X] {x a : X}
    (r : Path x a) (p : Path x x) (q : Path a a)
    (h : ((r.symm.trans p).trans r).Homotopic q) :
    p.Homotopic ((r.trans q).trans r.symm) := by
  have he := congrArg (fun z : Path.Homotopic.Quotient a a =>
    (Path.Homotopic.Quotient.mk r).trans (z.trans (Path.Homotopic.Quotient.mk r).symm))
      (Path.Homotopic.Quotient.eq.mpr h)
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl,cancel_spoke] using he

/-- Arbitrary basepoints, including interior points of edges: the continuous
loop is a checked finite CLOSED word conjugated by one explicit radial spoke. -/
theorem arbitrary_loop_closed_word {x : Realization R} (p : Path x x) :
    ∃ a : V,∃ hx : x ∈ star R a,∃ w : PathWords.Word (DirectedStep R),
      ∃ h : PathWords.checked (elementaryGraph R) a a w=true,
        p.Homotopic (((radial R a x hx).trans
          (PathWords.path (elementaryGraph R) a a w h)).trans (radial R a x hx).symm) := by
  obtain ⟨a,ha⟩ := stars_cover R x
  let r := radial R a x ha
  obtain ⟨w,h,hh⟩ := arbitrary_vertex_loop_checked_word R a ((r.symm.trans p).trans r)
  exact ⟨a,ha,w,h,unframe_homotopy r p _ hh⟩

/-- Finite-word nullhomotopies suffice for every continuously parametrized
loop at the given graph vertex, AFTER a continuous forward map is supplied.
It makes no assertion that paths in its image admit lifts. -/
theorem mapped_loop_null_of_all_finite_words {X : Type*} [TopologicalSpace X]
    (F : C(Realization R,X)) (a : V)
    (hwords : ∀ w : PathWords.Word (DirectedStep R),
      ∀ h : PathWords.checked (elementaryGraph R) a a w=true,
      ((PathWords.path (elementaryGraph R) a a w h).map F.continuous).Homotopic
        (Path.refl (F (vertexPoint R a))))
    (p : Path (vertexPoint R a) (vertexPoint R a)) :
    (p.map F.continuous).Homotopic (Path.refl (F (vertexPoint R a))) := by
  obtain ⟨w,h,hh⟩ := mapped_vertex_path_checked_word R F a a p
  exact hh.trans (hwords w h)

namespace Incidence
variable {E X : Type*} [DecidableEq E] [TopologicalSpace X]
variable (D : PathWords.Graph V E X)

/-- In particular, arbitrary paths in the multigraph model admit finite
checked subdivision words. Private edge nodes retain all parallel edges and
self-loops, rather than collapsing them to a simple graph. -/
theorem continuous_multigraph_path_word (a b : V)
    (p : Path (vertexNode D a) (vertexNode D b)) :
    ∃ w : PathWords.Word (DirectedStep (relation D)),
      ∃ h : PathWords.checked (elementaryGraph (relation D)) (Sum.inl a) (Sum.inl b) w=true,
        p.Homotopic (PathWords.path (elementaryGraph (relation D)) (Sum.inl a) (Sum.inl b) w h) :=
  arbitrary_vertex_path_checked_word (relation D) (Sum.inl a) (Sum.inl b) p

end Incidence
end RauzyN4.AbstractGraph
