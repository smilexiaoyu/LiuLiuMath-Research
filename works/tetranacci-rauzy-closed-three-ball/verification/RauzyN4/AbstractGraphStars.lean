import Mathlib

/-! A concrete topological realization of a finite abstract graph, with its
actual open vertex stars. Every star has an explicit contraction; no local
contractibility or path-homotopy axiom is supplied as input. Parallel edges
and self-loops are retained by a separate incidence subdivision, not by
identifying their images in an ambient original carrier. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph
set_option maxHeartbeats 2000000
variable {V : Type*} [DecidableEq V]
abbrev I := unitInterval

def vertex (v : V) : V → ℝ := Pi.single v 1

def line (a b : V) (t : I) : V → ℝ :=
  fun v => (1-(t:ℝ))*vertex a v+(t:ℝ)*vertex b v

theorem line_continuous (a b : V) : Continuous (line a b) := by
  apply continuous_pi
  intro v
  unfold line
  fun_prop

@[simp] theorem line_zero (a b : V) : line a b 0=vertex a := by
  funext v
  simp [line]

@[simp] theorem line_one (a b : V) : line a b 1=vertex b := by
  funext v
  simp [line]

def pointSet (R : V → V → Prop) : Set (V → ℝ) :=
  {x | ∃ a b,(a=b ∨ R a b) ∧ ∃ t : I,line a b t=x}

abbrev Realization (R : V → V → Prop) := pointSet R

variable (R : V → V → Prop)

theorem vertex_mem (v : V) : vertex v ∈ pointSet R := ⟨v,v,Or.inl rfl,0,line_zero v v⟩

def vertexPoint (v : V) : Realization R := ⟨vertex v,vertex_mem R v⟩

def star (v : V) : Set (Realization R) := {x | 0<x.val v}

theorem star_isOpen (v : V) : IsOpen (star R v) :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

theorem vertex_in_star (v : V) : vertexPoint R v ∈ star R v := by
  change 0<vertex v v
  simp [vertex]

theorem positive_at_endpoint {a b v : V} {t : I} (h : 0<line a b t v) : v=a ∨ v=b := by
  by_contra hn
  have ha : v ≠ a := fun e => hn (Or.inl e)
  have hb : v ≠ b := fun e => hn (Or.inr e)
  simp [line,vertex,Pi.single_apply,ha,hb] at h

theorem stars_cover (x : Realization R) : ∃ v : V,x ∈ star R v := by
  obtain ⟨a,b,_,t,he⟩ := x.property
  by_cases hab : a=b
  · refine ⟨a,?_⟩
    change 0<x.val a
    rw [← he,hab]
    simp [line,vertex]
  · by_cases ht : (t:ℝ)=1
    · refine ⟨b,?_⟩
      change 0<x.val b
      rw [← he]
      simp [line,vertex,ht]
    · refine ⟨a,?_⟩
      change 0<x.val a
      rw [← he]
      have htt : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 ht
      simpa [line,vertex,Pi.single_apply,hab] using sub_pos.mpr htt

def mix (v : V) (s : I) (x : V → ℝ) : V → ℝ :=
  fun k => (1-(s:ℝ))*x k+(s:ℝ)*vertex v k

def shrinkParameter (s t : I) : I := ⟨(1-(s:ℝ))*(t:ℝ),by
  have hs := s.property
  have ht := t.property
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hs.2) ht.1
  · have hb := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hs.2)
    nlinarith [hs.1]⟩

def growParameter (s t : I) : I := ⟨(1-(s:ℝ))*(t:ℝ)+(s:ℝ),by
  have hs := s.property
  have ht := t.property
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ht.1) hs.1
  · have hb := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hs.2)
    nlinarith [hs.1]⟩

theorem mix_left (a b : V) (s t : I) : mix a s (line a b t)=line a b (shrinkParameter s t) := by
  funext v
  simp only [mix,line,shrinkParameter]
  ring

theorem mix_right (a b : V) (s t : I) : mix b s (line a b t)=line a b (growParameter s t) := by
  funext v
  simp only [mix,line,growParameter]
  ring

theorem mix_mem {x : V → ℝ} {v : V} (hx : x ∈ pointSet R) (hv : 0<x v) (s : I) :
    mix v s x ∈ pointSet R := by
  obtain ⟨a,b,hab,t,he⟩ := hx
  have ht : 0<line a b t v := by rwa [he]
  rcases positive_at_endpoint ht with hva|hvb
  · rw [hva,← he,mix_left]
    exact ⟨a,b,hab,shrinkParameter s t,rfl⟩
  · rw [hvb,← he,mix_right]
    exact ⟨a,b,hab,growParameter s t,rfl⟩

theorem mix_positive {x : V → ℝ} {v : V} (hx : 0<x v) (s : I) : 0 < mix v s x v := by
  simp only [mix,vertex,Pi.single_eq_same,mul_one]
  by_cases h : (s:ℝ)<1
  · have hp := mul_pos (sub_pos.mpr h) hx
    linarith [s.property.1]
  · have hs : (s:ℝ)=1 := le_antisymm s.property.2 (le_of_not_gt h)
    simp [hs]

def starCenter (v : V) : star R v := ⟨vertexPoint R v,vertex_in_star R v⟩

def starContraction (v : V) :
    (ContinuousMap.id (star R v)).Homotopy (ContinuousMap.const _ (starCenter R v)) where
  toFun z := ⟨⟨mix v z.1 z.2.val.val,mix_mem R z.2.val.property z.2.property z.1⟩,
    mix_positive z.2.property z.1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    change Continuous (fun z : I × star R v => (1-(z.1:ℝ))*z.2.val.val k+(z.1:ℝ)*vertex v k)
    have ht : Continuous (fun z : I × star R v => (z.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun z : I × star R v => z.2.val.val k) :=
      (continuous_apply k).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    simp [mix]
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    simp [mix,starCenter,vertexPoint]

/-- The local contractibility is proved from the concrete coordinates. -/
theorem star_contractible (v : V) : ContractibleSpace (star R v) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨starCenter R v,⟨starContraction R v⟩⟩

/-- Any two continuous paths in the same star with the same endpoints are
homotopic rel endpoints. The input paths need not already be finite words. -/
theorem star_paths_homotopic (v : V) {x y : star R v} (p q : Path x y) : p.Homotopic q := by
  letI := star_contractible R v
  exact SimplyConnectedSpace.paths_homotopic p q

/-- Positive realization into another space preserves this LOCAL homotopy.
No embedding, inverse, or lifting hypothesis on f is used or concluded. -/
theorem mapped_star_paths_homotopic {X : Type*} [TopologicalSpace X]
    (f : C(Realization R,X)) (v : V) {x y : star R v} (p q : Path x y) :
    (p.map (show Continuous (fun z : star R v => f z.val) from f.continuous.comp continuous_subtype_val)).Homotopic
      (q.map (show Continuous (fun z : star R v => f z.val) from f.continuous.comp continuous_subtype_val)) := by
  obtain ⟨H⟩ := star_paths_homotopic R v p q
  exact ⟨H.map (⟨fun z : star R v => f z.val,f.continuous.comp continuous_subtype_val⟩ : C(star R v,X))⟩

end RauzyN4.AbstractGraph
