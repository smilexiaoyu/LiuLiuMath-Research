import RauzyN4.MaximumNerveFolds

/-! A checked strong nerve collapse supplies a contraction of its open
maximum-coordinate region whose formula extends to the entire ambient vector
space. This yields an actual Tietze extension space without assuming that the
original fractal cover members are ANRs or contractible. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.MaxNerve
universe u v
set_option maxHeartbeats 3000000
variable {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V]

structure AmbientContraction (F : NerveCollapse.Faces V) where
  point : Weights (V := V)
  point_mem : point∈region F
  homotopy : (ContinuousMap.id (Weights (V := V))).Homotopy (ContinuousMap.const _ point)
  preserves : ∀ x∈region F,∀ t : unitInterval,homotopy (t,x)∈region F

theorem mix_ge (t : unitInterval) {a b m : ℝ} (ha : m≤a) (hb : m≤b) : m≤mix t a b := by
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.property.2)
  have h2 := mul_le_mul_of_nonneg_left hb t.property.1
  unfold mix
  nlinarith

theorem mix_strict_mono (t : unitInterval) {a b c d : ℝ} (ha : a<c) (hb : b<d) : mix t a b<mix t c d := by
  have hpos : 0<min (c-a) (d-b) := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hh := mix_ge t (min_le_left (c-a) (d-b)) (min_le_right (c-a) (d-b))
  dsimp only [mix] at *
  nlinarith

theorem vertex_top (a : V) : top (NerveCollapse.vertex a)=1 := by
  apply top_eq_of_bounds
  · intro v;simp only [NerveCollapse.vertex];split_ifs <;> norm_num
  · exact ⟨a,by simp [NerveCollapse.vertex]⟩

def singletonContraction (a : V) : AmbientContraction ({{a}} : NerveCollapse.Faces V) where
  point := NerveCollapse.vertex a
  point_mem := by
    refine ⟨{a},by simp,?_⟩
    intro v hv
    have h : v≠a := by simpa using hv
    simp [NerveCollapse.vertex,h,vertex_top]
  homotopy := {
    toFun tx := fun v => mix tx.1 (tx.2 v) (NerveCollapse.vertex a v)
    continuous_toFun := by
      apply continuous_pi
      intro v
      have ht : Continuous (fun tx : unitInterval × Weights (V := V) => (tx.1:ℝ)) := continuous_subtype_val.comp continuous_fst
      have hv : Continuous (fun tx : unitInterval × Weights (V := V) => tx.2 v) := (continuous_apply v).comp continuous_snd
      exact ((continuous_const.sub ht).mul hv).add (ht.mul continuous_const)
    map_zero_left := by intro x;funext v;exact mix_zero _ _
    map_one_left := by intro x;funext v;exact mix_one _ _ }
  preserves := by
    intro x hx t
    obtain ⟨s,hs,hx⟩ := hx
    have hs' : s={a} := Finset.mem_singleton.mp hs
    subst s
    obtain ⟨v,hv⟩ := exists_top x
    have hva : v=a := by
      by_contra hne
      have hh := hx v (by simpa using hne)
      rw [hv] at hh
      exact lt_irrefl _ hh
    have hxa : x a=top x := hva ▸ hv
    refine ⟨{a},by simp,?_⟩
    intro v hv
    have hva : v≠a := by simpa using hv
    have hlt : x v<x a := by simpa only [hxa] using hx v hv
    have hh := mix_strict_mono t hlt (by norm_num : (0:ℝ)<1)
    have he : mix t (x v) (NerveCollapse.vertex a v)<mix t (x a) (NerveCollapse.vertex a a) := by
      simpa [NerveCollapse.vertex,hva] using hh
    exact he.trans_le (le_top (fun w => mix t (x w) (NerveCollapse.vertex a w)) a)

def AmbientContraction.prepend {F : NerveCollapse.Faces V} {a b : V}
    (h : NerveCollapse.StepOK F a b) (C : AmbientContraction (NerveCollapse.remove F a)) :
    AmbientContraction F := by
  let G : (foldedMap a b).Homotopy (ContinuousMap.const _ C.point) := {
    toFun tx := C.homotopy (tx.1,foldedMap a b tx.2)
    continuous_toFun := C.homotopy.continuous.comp
      (continuous_fst.prodMk ((foldedMap a b).continuous.comp continuous_snd))
    map_zero_left := fun x => C.homotopy.apply_zero (foldedMap a b x)
    map_one_left := fun x => C.homotopy.apply_one (foldedMap a b x) }
  refine ⟨C.point,region_remove_subset F a C.point_mem,(foldingHomotopy h).trans G,?_⟩
  intro x hx t
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact folding_preserves h hx _
  · exact region_remove_subset F a (C.preserves _ (fall_one_removed h hx) _)

theorem checked_contraction (F : NerveCollapse.Faces V) (a : V) (L : List (V×V))
    (h : NerveCollapse.check F a L=true) : Nonempty (AmbientContraction F) := by
  induction L generalizing F with
  | nil =>
    have he : F={{a}} := of_decide_eq_true h
    rw [he]
    exact ⟨singletonContraction a⟩
  | cons p L ih =>
    obtain ⟨hp,ht⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨C⟩ := ih _ ht
    exact ⟨C.prepend (NerveCollapse.stepCheck_sound hp)⟩

def certificateContraction {F : NerveCollapse.Faces V} (C : NerveCollapse.Certificate F) : AmbientContraction F :=
  Classical.choice (checked_contraction F C.point C.steps C.checked)

/-- An ambient-defined contraction turns the finite nerve region into an
all-normal-source extension space. The arbitrary original closed subset is
fixed exactly; no extension into this region is assumed in the proof. -/
theorem AmbientContraction.tietze {F : NerveCollapse.Faces V} (C : AmbientContraction F) :
    TietzeExtension.{u,v} (region F) where
  exists_restrict_eq' A hA f := by
    let e : C(region F,Weights (V := V)) := ⟨Subtype.val,continuous_subtype_val⟩
    obtain ⟨g,hg⟩ := (e.comp f).exists_restrict_eq hA
    let U := g ⁻¹' region F
    have hU : IsOpen U := (region_isOpen F).preimage g.continuous
    have hAU : A ⊆ U := by
      intro a ha
      have he := congrArg (fun q => q ⟨a,ha⟩) hg
      change g a=(f ⟨a,ha⟩).val at he
      change g a∈region F
      rw [he]
      exact (f ⟨a,ha⟩).property
    have hd : Disjoint A Uᶜ := Set.disjoint_left.mpr (fun a ha hn => hn (hAU ha))
    obtain ⟨t,ht0,ht1,htbound⟩ := exists_continuous_zero_one_of_isClosed hA hU.isClosed_compl hd
    let T : C(_,unitInterval) := ⟨fun y => ⟨t y,htbound y⟩,t.continuous.subtype_mk _⟩
    let G := C.homotopy.toContinuousMap.comp (T.prodMk g)
    have hG : ∀ y,G y∈region F := by
      intro y
      by_cases hy : g y∈region F
      · exact C.preserves _ hy _
      · have ht : T y=1 := Subtype.ext (ht1 hy)
        change C.homotopy (T y,g y)∈region F
        rw [ht,C.homotopy.apply_one]
        exact C.point_mem
    refine ⟨⟨fun y => ⟨G y,hG y⟩,G.continuous.subtype_mk _⟩,?_⟩
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    have ht : T a.val=0 := Subtype.ext (ht0 a.property)
    change C.homotopy (T a.val,g a.val)=(f a).val
    rw [ht,C.homotopy.apply_zero]
    exact congrArg (fun q => q a) hg

/-- The finite certified nerve now gives a reusable universal extension
operator on its maximum-coordinate region. -/
theorem region_tietze {F : NerveCollapse.Faces V} (C : NerveCollapse.Certificate F) :
    TietzeExtension.{u,v} (region F) := (certificateContraction C).tietze

end RauzyN4.MaxNerve
