import RauzyN4.DowkerOneChains

/-! A genuine integral map on edge chains modulo triangle boundaries between
relation nerves. Common witnesses are selected from actual relation proofs.
The construction works with empty relations and never adds ghost vertices. -/
noncomputable section
open Set
namespace RauzyN4.DowkerOne
universe u v
variable {X : Type u} {Y : Type v} (R : X → Y → Prop)

def vertexChoice (a : Vertex R) : Vertex (transpose R) :=
  ⟨Classical.choose a.property, a.val, Classical.choose_spec a.property⟩
theorem vertexChoice_rel (a : Vertex R) : R a.val (vertexChoice R a).val :=
  Classical.choose_spec a.property

def edgeChoice (e : Edge R) : Vertex (transpose R) :=
  ⟨Classical.choose e.common, e.a.val, (Classical.choose_spec e.common).1⟩
theorem edgeChoice_rel (e : Edge R) :
    R e.a.val (edgeChoice R e).val ∧ R e.b.val (edgeChoice R e).val :=
  Classical.choose_spec e.common

def spoke (a : Vertex R) (w : Vertex (transpose R)) (hw : R a.val w.val) :
    EdgeQuotient (transpose R) :=
  edge (transpose R) (vertexChoice R a) w ⟨a.val,vertexChoice_rel R a,hw⟩
def edgeImage (e : Edge R) : EdgeQuotient (transpose R) :=
  spoke R e.a (edgeChoice R e) (edgeChoice_rel R e).1 -
    spoke R e.b (edgeChoice R e) (edgeChoice_rel R e).2

theorem edgeImage_via (e : Edge R) (w : Vertex (transpose R))
    (ha : R e.a.val w.val) (hb : R e.b.val w.val) :
    edgeImage R e = spoke R e.a w ha - spoke R e.b w hb := by
  let z := edgeChoice R e
  have hza := (edgeChoice_rel R e).1
  have hzb := (edgeChoice_rel R e).2
  have hzw : Common (transpose R) w z := ⟨e.a.val,ha,hza⟩
  have h1 := edge_add (transpose R)
    ⟨e.a.val,vertexChoice_rel R e.a,ha,hza⟩
    ⟨e.a.val,vertexChoice_rel R e.a,ha⟩ hzw
    ⟨e.a.val,vertexChoice_rel R e.a,hza⟩
  have h2 := edge_add (transpose R)
    ⟨e.b.val,vertexChoice_rel R e.b,hb,hzb⟩
    ⟨e.b.val,vertexChoice_rel R e.b,hb⟩ hzw
    ⟨e.b.val,vertexChoice_rel R e.b,hzb⟩
  change spoke R e.a w ha + edge (transpose R) w z hzw = spoke R e.a z hza at h1
  change spoke R e.b w hb + edge (transpose R) w z hzw = spoke R e.b z hzb at h2
  change spoke R e.a z hza - spoke R e.b z hzb = _
  rw [← h1,← h2]
  abel

theorem edgeImage_triangle (t : Triangle R) :
    edgeImage R (t.bc R) - edgeImage R (t.ac R) + edgeImage R (t.ab R) = 0 := by
  obtain ⟨y,ha,hb,hc⟩ := t.common
  let w : Vertex (transpose R) := ⟨y,t.a.val,ha⟩
  rw [edgeImage_via R (t.bc R) w hb hc,
    edgeImage_via R (t.ac R) w ha hc,edgeImage_via R (t.ab R) w ha hb]
  change (spoke R t.b w hb - spoke R t.c w hc) -
    (spoke R t.a w ha - spoke R t.c w hc) +
    (spoke R t.a w ha - spoke R t.b w hb) = 0
  abel

def dual : EdgeQuotient R →ₗ[ℤ] EdgeQuotient (transpose R) :=
  lift R (edgeImage R) (edgeImage_triangle R)

@[simp] theorem dual_edge (a b : Vertex R) (h : Common R a b) :
    dual R (edge R a b h) = edgeImage R ⟨a,b,h⟩ :=
  lift_edge R (edgeImage R) (edgeImage_triangle R) a b h

theorem dual_edge_via (a b : Vertex R) (h : Common R a b)
    (w : Vertex (transpose R)) (ha : R a.val w.val) (hb : R b.val w.val) :
    dual R (edge R a b h) = spoke R a w ha - spoke R b w hb :=
  (dual_edge R a b h).trans (edgeImage_via R ⟨a,b,h⟩ w ha hb)

def vertexMap : C0 R →ₗ[ℤ] C0 (transpose R) :=
  Finsupp.linearCombination ℤ (fun a => Finsupp.single (vertexChoice R a) 1)

@[simp] theorem boundary_spoke (a : Vertex R) (w : Vertex (transpose R))
    (h : R a.val w.val) :
    boundary (transpose R) (spoke R a w h) =
      Finsupp.single w 1 - Finsupp.single (vertexChoice R a) 1 :=
  boundary_edge (transpose R) _ _ _

theorem boundary_dual : (boundary (transpose R)).comp (dual R) =
    (vertexMap R).comp (boundary R) := by
  apply edge_ext
  intro a b h
  simp only [LinearMap.comp_apply,dual_edge,edgeImage,map_sub,boundary_spoke,boundary_edge]
  simp [vertexMap]

end RauzyN4.DowkerOne
