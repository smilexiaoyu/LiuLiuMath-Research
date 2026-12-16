import Mathlib

/-! Degree-one integral simplicial chains for a relation nerve. Vertices are
exactly nonempty singleton faces. Edges and triangles require ONE common
relation witness. The edge quotient imposes actual triangle boundaries; its
boundary kernel is a concrete first simplicial homology model, not a claim
about singular homology of an unrelated topological space. -/
noncomputable section
open Set
namespace RauzyN4.DowkerOne
universe u v w
variable {X : Type u} {Y : Type v} (R : X → Y → Prop)

abbrev transpose : Y → X → Prop := fun y x => R x y
abbrev Vertex := {x : X // ∃ y, R x y}
def Common (a b : Vertex R) : Prop := ∃ y, R a.val y ∧ R b.val y
def Triple (a b c : Vertex R) : Prop :=
  ∃ y, R a.val y ∧ R b.val y ∧ R c.val y
structure Edge where
  a : Vertex R
  b : Vertex R
  common : Common R a b
structure Triangle where
  a : Vertex R
  b : Vertex R
  c : Vertex R
  common : Triple R a b c

theorem Common.symm {a b : Vertex R} (h : Common R a b) : Common R b a := by
  obtain ⟨y,ha,hb⟩ := h
  exact ⟨y,hb,ha⟩
theorem common_self (a : Vertex R) : Common R a a := by
  obtain ⟨y,hy⟩ := a.property
  exact ⟨y,hy,hy⟩
def Triangle.ab (t : Triangle R) : Edge R :=
  ⟨t.a,t.b,by obtain ⟨y,ha,hb,hc⟩ := t.common; exact ⟨y,ha,hb⟩⟩
def Triangle.bc (t : Triangle R) : Edge R :=
  ⟨t.b,t.c,by obtain ⟨y,ha,hb,hc⟩ := t.common; exact ⟨y,hb,hc⟩⟩
def Triangle.ac (t : Triangle R) : Edge R :=
  ⟨t.a,t.c,by obtain ⟨y,ha,hb,hc⟩ := t.common; exact ⟨y,ha,hc⟩⟩
abbrev C0 := Vertex R →₀ ℤ
abbrev C1 := Edge R →₀ ℤ
abbrev C2 := Triangle R →₀ ℤ
def triangleBoundary (t : Triangle R) : C1 R :=
  Finsupp.single (t.bc R) 1 - Finsupp.single (t.ac R) 1 + Finsupp.single (t.ab R) 1
def d1 : C1 R →ₗ[ℤ] C0 R :=
  Finsupp.linearCombination ℤ (fun e => Finsupp.single e.b 1 - Finsupp.single e.a 1)
def d2 : C2 R →ₗ[ℤ] C1 R := Finsupp.linearCombination ℤ (triangleBoundary R)
def boundaries : Submodule ℤ (C1 R) := Submodule.span ℤ (Set.range (triangleBoundary R))
abbrev EdgeQuotient := C1 R ⧸ boundaries R
def edge (a b : Vertex R) (h : Common R a b) : EdgeQuotient R :=
  (boundaries R).mkQ (Finsupp.single (Edge.mk a b h) 1)

theorem d1_triangleBoundary (t : Triangle R) : d1 R (triangleBoundary R t) = 0 := by
  simp [d1,triangleBoundary,Triangle.ab,Triangle.bc,Triangle.ac]

theorem boundaries_le_ker : boundaries R ≤ LinearMap.ker (d1 R) := by
  apply Submodule.span_le.mpr
  rintro z ⟨t,rfl⟩
  exact d1_triangleBoundary R t

def boundary : EdgeQuotient R →ₗ[ℤ] C0 R :=
  (boundaries R).liftQ (d1 R) (boundaries_le_ker R)
abbrev H1 := LinearMap.ker (boundary R)

@[simp] theorem boundary_edge (a b : Vertex R) (h : Common R a b) :
    boundary R (edge R a b h) = Finsupp.single b 1 - Finsupp.single a 1 := by
  simp [boundary,edge,Submodule.mkQ_apply,Submodule.liftQ_apply,d1]

theorem edge_add {a b c : Vertex R} (h : Triple R a b c)
    (hab : Common R a b) (hbc : Common R b c) (hac : Common R a c) :
    edge R a b hab + edge R b c hbc = edge R a c hac := by
  let t : Triangle R := ⟨a,b,c,h⟩
  have hz : (boundaries R).mkQ (triangleBoundary R t) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero (boundaries R)).mpr
    exact Submodule.subset_span ⟨t,rfl⟩
  have he : edge R b c hbc - edge R a c hac + edge R a b hab = 0 := by
    simpa [triangleBoundary,edge,Triangle.ab,Triangle.bc,Triangle.ac,t] using hz
  apply sub_eq_zero.mp
  calc
    (edge R a b hab + edge R b c hbc) - edge R a c hac =
        edge R b c hbc - edge R a c hac + edge R a b hab := by abel
    _ = 0 := he

theorem edge_self (a : Vertex R) : edge R a a (common_self R a) = 0 := by
  obtain ⟨y,hy⟩ := a.property
  have h := edge_add R ⟨y,hy,hy,hy⟩ (common_self R a) (common_self R a) (common_self R a)
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem edge_reverse {a b : Vertex R} (h : Common R a b) :
    edge R b a (Common.symm R h) = -edge R a b h := by
  obtain ⟨y,ha,hb⟩ := h
  have h : Common R a b := ⟨y,ha,hb⟩
  have he := edge_add R ⟨y,ha,hb,ha⟩ h (Common.symm R h) (common_self R a)
  rw [edge_self] at he
  exact eq_neg_of_add_eq_zero_right he

variable {M : Type w} [AddCommGroup M]
def lift (f : Edge R → M)
    (hf : ∀ t : Triangle R, f (t.bc R) - f (t.ac R) + f (t.ab R) = 0) :
    EdgeQuotient R →ₗ[ℤ] M :=
  (boundaries R).liftQ (Finsupp.linearCombination ℤ f) (by
    apply Submodule.span_le.mpr
    rintro z ⟨t,rfl⟩
    change Finsupp.linearCombination ℤ f (triangleBoundary R t) = 0
    simpa [triangleBoundary] using hf t)

@[simp] theorem lift_edge (f : Edge R → M)
    (hf : ∀ t : Triangle R, f (t.bc R) - f (t.ac R) + f (t.ab R) = 0)
    (a b : Vertex R) (h : Common R a b) :
    lift R f hf (edge R a b h) = f ⟨a,b,h⟩ := by
  change Finsupp.linearCombination ℤ f (Finsupp.single (Edge.mk a b h) 1) = _
  simp

theorem edge_ext {f g : EdgeQuotient R →ₗ[ℤ] M}
    (h : ∀ (a b : Vertex R) (hab : Common R a b),
      f (edge R a b hab) = g (edge R a b hab)) : f = g := by
  have hh : f.comp (boundaries R).mkQ = g.comp (boundaries R).mkQ := by
    apply Finsupp.lhom_ext
    intro e z
    have hs : Finsupp.single e z = z • Finsupp.single e (1 : ℤ) := by simp
    change f ((boundaries R).mkQ (Finsupp.single e z)) =
      g ((boundaries R).mkQ (Finsupp.single e z))
    rw [hs,map_smul,map_smul,map_smul]
    exact congrArg (fun q => z • q) (h e.a e.b e.common)
  apply LinearMap.ext
  intro z
  obtain ⟨c,rfl⟩ := (boundaries R).mkQ_surjective z
  exact LinearMap.congr_fun hh c

end RauzyN4.DowkerOne
