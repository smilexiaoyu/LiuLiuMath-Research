import RauzyN4.AbstractIncidenceGraph

/-! At a shared open-star point, the two radial pieces are homotopic to
ONE elementary edge. The proof handles equal stars, reversed orientation,
and both endpoints; it never assumes a path lift through an original image. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph
set_option maxHeartbeats 3000000
variable {V : Type*} [DecidableEq V]
variable (R : V → V → Prop)

def Adj (a b : V) : Prop := a=b ∨ R a b ∨ R b a

theorem line_reverse (a b : V) (t : I) : line a b t=line b a (unitInterval.symm t) := by
  funext k
  simp only [line,unitInterval.coe_symm_eq]
  ring

theorem line_mem {a b : V} (h : Adj R a b) (t : I) : line a b t ∈ pointSet R := by
  rcases h with h|h|h
  · exact ⟨a,b,Or.inl h,t,rfl⟩
  · exact ⟨a,b,Or.inr h,t,rfl⟩
  · exact ⟨b,a,Or.inr h,unitInterval.symm t,(line_reverse a b t).symm⟩

def elementary {a b : V} (h : Adj R a b) : Path (vertexPoint R a) (vertexPoint R b) where
  toFun t := ⟨line a b t,line_mem R h t⟩
  continuous_toFun := (line_continuous a b).subtype_mk _
  source' := Subtype.ext (line_zero a b)
  target' := Subtype.ext (line_one a b)

@[simp] theorem elementary_value {a b : V} (h : Adj R a b) (t : I) :
    (elementary R h t).val=line a b t := rfl

def radial (a : V) (x : Realization R) (h : x ∈ star R a) : Path x (vertexPoint R a) :=
  (radialPath R a ⟨x,h⟩).map continuous_subtype_val

@[simp] theorem radial_value (a : V) (x : Realization R) (h : x ∈ star R a) (t : I) :
    (radial R a x h t).val=mix a t x.val := rfl

theorem shared_star_edge {a b : V} {x : Realization R}
    (ha : x ∈ star R a) (hb : x ∈ star R b) (hne : a ≠ b) :
    Adj R a b ∧ ∃ t : I,line a b t=x.val := by
  obtain ⟨u,v,huv,t,he⟩ := x.property
  have hapos : 0<line u v t a := by change 0<x.val a at ha; rwa [he]
  have hbpos : 0<line u v t b := by change 0<x.val b at hb; rwa [he]
  rcases positive_at_endpoint hapos with ha'|ha' <;>
    rcases positive_at_endpoint hbpos with hb'|hb'
  · exact (hne (ha'.trans hb'.symm)).elim
  · subst a; subst b
    exact ⟨huv.elim Or.inl (fun h => Or.inr (Or.inl h)),t,he⟩
  · subst a; subst b
    refine ⟨huv.elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inr h)),unitInterval.symm t,?_⟩
    rw [← line_reverse]
    exact he
  · exact (hne (ha'.trans hb'.symm)).elim

theorem adjacent_of_common_star {a b : V} {x : Realization R}
    (ha : x ∈ star R a) (hb : x ∈ star R b) : Adj R a b := by
  by_cases he : a=b
  · exact Or.inl he
  · exact (shared_star_edge R ha hb he).1

def blendParameter (s t u : I) : I := ⟨(1-(s:ℝ))*(t:ℝ)+(s:ℝ)*(u:ℝ),by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1)
      (mul_nonneg s.property.1 u.property.1)
  · have h0 := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr s.property.2)
    have h1 := mul_le_mul_of_nonneg_left u.property.2 s.property.1
    linarith⟩

def blend (s : I) (x y : V → ℝ) : V → ℝ := fun k => (1-(s:ℝ))*x k+(s:ℝ)*y k

theorem blend_line (a b : V) (s t u : I) :
    blend s (line a b t) (line a b u)=line a b (blendParameter s t u) := by
  funext k
  simp only [blend,line,blendParameter]
  ring

/-- Explicit straight interpolation inside the same elementary edge. -/
def edgeHomotopy {a b : V} (h : Adj R a b) {x y : Realization R}
    (p q : Path x y) (hp : ∀ t,(p t).val ∈ range (line a b))
    (hq : ∀ t,(q t).val ∈ range (line a b)) : p.Homotopy q where
  toFun z := ⟨blend z.1 (p z.2).val (q z.2).val,by
    obtain ⟨t,ht⟩ := hp z.2
    obtain ⟨u,hu⟩ := hq z.2
    rw [← ht,← hu,blend_line]
    exact line_mem R h _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    have ht : Continuous (fun z : I × I => (z.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    have hp' : Continuous (fun z : I × I => (p z.2).val k) := (continuous_apply k).comp (continuous_subtype_val.comp (p.continuous.comp continuous_snd))
    have hq' : Continuous (fun z : I × I => (q z.2).val k) := (continuous_apply k).comp (continuous_subtype_val.comp (q.continuous.comp continuous_snd))
    exact ((continuous_const.sub ht).mul hp').add (ht.mul hq')
  map_zero_left t := by apply Subtype.ext; funext k; simp [blend]
  map_one_left t := by apply Subtype.ext; funext k; simp [blend]
  prop' s t ht := by
    rcases ht with h0|h1
    · subst t
      apply Subtype.ext; funext k; simp [blend]; ring
    · have h1' : t=1 := h1
      subst t
      apply Subtype.ext; funext k; simp [blend]; ring

/-- The bridge across consecutive open stars is a genuine edge up to a
homotopy that fixes both abstract vertices, even at repeated labels. -/
theorem radial_bridge {a b : V} {x : Realization R}
    (ha : x ∈ star R a) (hb : x ∈ star R b) :
    ((radial R a x ha).symm.trans (radial R b x hb)).Homotopic
      (elementary R (adjacent_of_common_star R ha hb)) := by
  by_cases he : a=b
  · subst b
    have hh := Path.Homotopic.symm_trans (radial R a x ha)
    have hp : elementary R (adjacent_of_common_star R ha hb)=Path.refl (vertexPoint R a) := by
      apply Path.ext
      funext t
      apply Subtype.ext
      funext k
      change (1-(t:ℝ))*vertex a k+(t:ℝ)*vertex a k=vertex a k
      ring
    rw [hp]
    exact hh
  · obtain ⟨hadj,t,ht⟩ := shared_star_edge R ha hb he
    refine ⟨edgeHomotopy R hadj _ _ ?_ (fun u => ⟨u,rfl⟩)⟩
    intro s
    rw [Path.trans_apply]
    split_ifs
    · change mix a _ x.val ∈ range (line a b)
      rw [← ht,mix_left]
      exact mem_range_self _
    · change mix b _ x.val ∈ range (line a b)
      rw [← ht,mix_right]
      exact mem_range_self _

end RauzyN4.AbstractGraph
