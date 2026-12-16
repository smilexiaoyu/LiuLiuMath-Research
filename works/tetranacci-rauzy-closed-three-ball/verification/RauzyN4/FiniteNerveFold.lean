import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Normed.Module.Basic

/-! Strong collapses of finite nerves, interpreted as actual continuous
homotopies of their barycentric realizations. This says nothing by itself
about the homotopy type of a closed fractal cover's union. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.NerveCollapse
set_option maxHeartbeats 3000000
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Faces (V : Type*) := Finset (Finset V)

def inSimplex (s : Finset V) (x : V → ℝ) : Prop :=
  (∀ v,0≤x v) ∧ (∑ v,x v)=1 ∧ ∀ v,v ∉ s → x v=0

def realization (F : Faces V) : Set (V → ℝ) := {x | ∃ s∈F,inSimplex s x}

def vertex (v : V) : V → ℝ := fun w => if w=v then 1 else 0

@[simp] theorem sum_vertex (v : V) : (∑ w,vertex v w)=1 := by simp [vertex]

theorem vertex_mem {F : Faces V} {v : V} (hv : {v} ∈ F) : vertex v ∈ realization F := by
  refine ⟨{v},hv,?_,sum_vertex v,?_⟩
  · intro w; simp only [vertex]; split_ifs <;> norm_num
  · intro w hw
    simp only [Finset.mem_singleton] at hw
    exact if_neg hw

def remove (F : Faces V) (a : V) : Faces V := F.filter (fun s => a ∉ s)

def StepOK (F : Faces V) (a b : V) : Prop :=
  a ≠ b ∧ ∀ s∈F,a ∈ s → insert b s ∈ F ∧ (insert b s).erase a ∈ F
instance (F : Faces V) (a b : V) : Decidable (StepOK F a b) := by unfold StepOK; infer_instance

def transfer (a b : V) (t : unitInterval) (x : V → ℝ) : V → ℝ :=
  fun v => x v+(t:ℝ)*x a*(vertex b v-vertex a v)

@[simp] theorem transfer_zero (a b : V) (x : V → ℝ) : transfer a b 0 x=x := by
  funext v; simp [transfer]

theorem transfer_zero_weight {a b : V} {x : V → ℝ} (hx : x a=0) (t : unitInterval) :
    transfer a b t x=x := by funext v; simp [transfer,hx]

theorem transfer_sum (a b : V) (t : unitInterval) (x : V → ℝ) :
    (∑ v,transfer a b t x v)=(∑ v,x v) := by
  simp only [transfer,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,sum_vertex]
  ring

theorem transfer_nonnegative {a b : V} (hab : a ≠ b) (t : unitInterval)
    {x : V → ℝ} (hx : ∀ v,0≤x v) : ∀ v,0≤transfer a b t x v := by
  intro v
  by_cases hva : v=a
  · subst v
    simp only [transfer,vertex,if_neg hab,ite_true,zero_sub,mul_neg_one]
    nlinarith [hx a,t.property.1,t.property.2]
  · by_cases hvb : v=b
    · subst v
      simp only [transfer,vertex,ite_true,if_neg hab.symm,sub_zero]
      simpa only [mul_one] using add_nonneg (hx b) (mul_nonneg t.property.1 (hx a))
    · simpa [transfer,vertex,hva,hvb] using hx v

theorem transfer_support {a b : V} (t : unitInterval) {x : V → ℝ} {s : Finset V}
    (ha : a ∈ s) (hx : ∀ v,v ∉ s → x v=0) :
    ∀ v,v ∉ insert b s → transfer a b t x v=0 := by
  intro v hv
  have hb : v≠b := by intro he; subst v; exact hv (Finset.mem_insert_self _ _)
  have hs : v∉s := fun h => hv (Finset.mem_insert_of_mem h)
  have hav : v≠a := fun he => hs (he ▸ ha)
  simp [transfer,vertex,hb,hav,hx v hs]

theorem transfer_mem {F : Faces V} {a b : V} (h : StepOK F a b)
    (t : unitInterval) {x : V → ℝ} (hx : x∈realization F) : transfer a b t x∈realization F := by
  obtain ⟨s,hs,hn,hsm,hz⟩ := hx
  by_cases ha : a∈s
  · exact ⟨insert b s,(h.2 s hs ha).1,transfer_nonnegative h.1 t hn,
      (transfer_sum _ _ _ _).trans hsm,transfer_support t ha hz⟩
  · rw [transfer_zero_weight (hz a ha)]
    exact ⟨s,hs,hn,hsm,hz⟩

theorem transfer_one_mem {F : Faces V} {a b : V} (h : StepOK F a b)
    {x : V → ℝ} (hx : x∈realization F) : transfer a b 1 x∈realization (remove F a) := by
  obtain ⟨s,hs,hn,hsm,hz⟩ := hx
  by_cases ha : a∈s
  · refine ⟨(insert b s).erase a,Finset.mem_filter.mpr ⟨(h.2 s hs ha).2,by simp⟩,
      transfer_nonnegative h.1 1 hn,(transfer_sum _ _ _ _).trans hsm,?_⟩
    intro v hv
    by_cases he : v=a
    · subst v; simp [transfer,vertex,h.1]
    · exact transfer_support 1 ha hz v (by intro hv';exact hv (Finset.mem_erase.mpr ⟨he,hv'⟩))
  · rw [transfer_zero_weight (hz a ha)]
    exact ⟨s,Finset.mem_filter.mpr ⟨hs,ha⟩,hn,hsm,hz⟩

theorem realization_remove_subset (F : Faces V) (a : V) :
    realization (remove F a) ⊆ realization F := by
  rintro x ⟨s,hs,hx⟩
  exact ⟨s,(Finset.mem_filter.mp hs).1,hx⟩

def foldMap {F : Faces V} {a b : V} (h : StepOK F a b) :
    C(realization F,realization (remove F a)) where
  toFun x := ⟨transfer a b 1 x.val,transfer_one_mem h x.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    change Continuous (fun x : realization F => x.val v+(1:ℝ)*x.val a*(vertex b v-vertex a v))
    have hv := (continuous_apply v).comp (continuous_subtype_val : Continuous (fun x : realization F => x.val))
    have ha := (continuous_apply a).comp (continuous_subtype_val : Continuous (fun x : realization F => x.val))
    exact hv.add ((continuous_const.mul ha).mul continuous_const)

def includeMap (F : Faces V) (a : V) : C(realization (remove F a),realization F) :=
  ContinuousMap.inclusion (realization_remove_subset F a)

def foldHomotopy {F : Faces V} {a b : V} (h : StepOK F a b) :
    (ContinuousMap.id (realization F)).Homotopy ((includeMap F a).comp (foldMap h)) where
  toFun tx := ⟨transfer a b tx.1 tx.2.val,transfer_mem h tx.1 tx.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    change Continuous (fun tx : unitInterval × realization F =>
      tx.2.val v+(tx.1:ℝ)*tx.2.val a*(vertex b v-vertex a v))
    have hv := (continuous_apply v).comp (continuous_subtype_val.comp (continuous_snd : Continuous (fun tx : unitInterval × realization F => tx.2)))
    have ha := (continuous_apply a).comp (continuous_subtype_val.comp (continuous_snd : Continuous (fun tx : unitInterval × realization F => tx.2)))
    have ht := continuous_subtype_val.comp (continuous_fst : Continuous (fun tx : unitInterval × realization F => tx.1))
    exact hv.add ((ht.mul ha).mul continuous_const)
  map_zero_left := by intro x; apply Subtype.ext; exact transfer_zero a b x.val
  map_one_left := fun _ => rfl

/-- A fold fixes the entire surviving realization, not just the vertex labels. -/
theorem fold_include {F : Faces V} {a b : V} (h : StepOK F a b) :
    (foldMap h).comp (includeMap F a)=ContinuousMap.id (realization (remove F a)) := by
  ext x v
  obtain ⟨s,hs,_,_,hz⟩ := x.property
  exact congrFun (transfer_zero_weight (hz a (Finset.mem_filter.mp hs).2) 1) v

end RauzyN4.NerveCollapse
