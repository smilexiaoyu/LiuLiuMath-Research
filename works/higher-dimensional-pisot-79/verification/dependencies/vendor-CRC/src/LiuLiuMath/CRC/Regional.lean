import LiuLiuMath.CRC.RescaledFlow
import Mathlib.MeasureTheory.Measure.Regular

/-! # Equality in an equicontinuous factor and approximate joint returns
For an open invariant relation the measures of the sections are constant
by minimality. Their pairwise intersection measures are then continuous. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open MeasureTheory Set Filter Topology
variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] [Measure.Regular μ]

omit [CompactSpace Y] [BorelSpace Y] in
lemma lower_sections {P : Type*} [TopologicalSpace P] {V : P → Set Y}
    (ho : IsOpen {p : P × Y | p.2 ∈ V p.1}) {x : P} {a : ℝ}
    (ha : a < μ.real (V x)) : ∀ᶠ y in 𝓝 x, a < μ.real (V y) := by
  by_cases h : a < 0
  · exact Eventually.of_forall fun _ => h.trans_le ENNReal.toReal_nonneg
  have op : IsOpen (V x) := ho.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨K,hs,hc,hK⟩ := op.exists_lt_isCompact (μ := μ)
    ((ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt h) (measure_ne_top μ _)).mpr ha)
  obtain ⟨u,v,hu,_,hx,hv,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) hc ho (by
      rintro ⟨y,z⟩ ⟨hy,hz⟩
      rw [mem_singleton_iff] at hy
      change y = x at hy
      subst y
      exact hs hz)
  filter_upwards [hu.mem_nhds (hx (mem_singleton x))] with y hy
  have hk : a < μ.real K := (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt h) (measure_ne_top μ K)).mp hK
  exact hk.trans_le (measureReal_mono (show K ⊆ V y from fun z hz =>
    sub (show (y,z) ∈ u ×ˢ v from ⟨hy,hv hz⟩)))

variable (A : Flow ℝ Y)
def closeAlong (δ : ℝ) (x : Y) := {y | ∃ t, dist (A t x) (A t y) < δ}

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma closeAlong_open (δ : ℝ) : IsOpen {z : Y × Y | z.2 ∈ closeAlong A δ z.1} := by
  change IsOpen {z : Y × Y | ∃ t, dist (A t z.1) (A t z.2) < δ}
  rw [ofPred_exists]
  exact isOpen_iUnion fun t => isOpen_lt
    (((A.continuous_toFun t).comp continuous_fst).dist
      ((A.continuous_toFun t).comp continuous_snd)) continuous_const

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma closeAlong_move (δ t : ℝ) (x : Y) :
    (A t) ⁻¹' closeAlong A δ (A t x) = closeAlong A δ x := by
  ext y
  change (∃ s, dist (A s (A t x)) (A s (A t y)) < δ) ↔ _
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s+t,by rw [A.map_add,A.map_add];exact h⟩
  · rintro ⟨s,h⟩
    exact ⟨s-t,by rw [← A.map_add, ← A.map_add,sub_add_cancel];exact h⟩

variable [μ.IsOpenPosMeasure] (inv : ∀ t, MeasurePreserving (A t) μ μ)
    (minimal : ∀ x, DenseRange (fun t => A t x))
include inv minimal in
theorem regional {x y : Y} (he : UnitMEF.MEF A x y) (δ : ℝ) (hd : 0 < δ)
    {U V : Set Y} (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 y) :
    ∃ u ∈ U, ∃ v ∈ V, ∃ t, dist (A t u) (A t v) < δ := by
  let W := closeAlong A δ
  have op : IsOpen {p : Y × Y | p.2 ∈ W p.1} := closeAlong_open A δ
  have wo (z : Y) : IsOpen (W z) := op.preimage (continuous_const.prodMk continuous_id)
  have tr (t : ℝ) (z : Y) : μ.real (W (A t z)) = μ.real (W z) := by
    unfold Measure.real
    rw [← (inv t).measure_preimage (wo _).measurableSet.nullMeasurableSet,
      closeAlong_move]
  have le (u v : Y) : μ.real (W u) ≤ μ.real (W v) := by
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp (minimal v u) _
      (lower_sections μ op h)
    obtain ⟨t,rfl⟩ := hz'
    exact (tr t v).not_gt hz
  have eq (u : Y) : μ.real (W u) = μ.real (W x) := le_antisymm (le u x) (le x u)
  let I := fun p : Y × Y => W p.1 ∩ W p.2
  let J := fun p : Y × Y => W p.1 ∪ W p.2
  let m := fun p => μ.real (I p)
  have cont : Continuous m := by
    have h₁ := op.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd :
      Continuous (fun p : (Y × Y) × Y => (p.1.1,p.2)))
    have h₂ := op.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd :
      Continuous (fun p : (Y × Y) × Y => (p.1.2,p.2)))
    have add (p : Y × Y) : μ.real (J p) + m p = μ.real (W x) + μ.real (W x) := by
      unfold J m I
      rw [measureReal_union_add_inter (wo _).measurableSet,eq p.1,eq p.2]
    apply continuous_iff_continuousAt.mpr
    intro p
    apply Metric.tendsto_nhds.mpr
    intro ε he'
    filter_upwards [lower_sections μ (V := I) (h₁.inter h₂) (sub_lt_self (m p) he'),
      lower_sections μ (V := J) (h₁.union h₂) (sub_lt_self (μ.real (J p)) he')] with q hi hj
    change m p - ε < m q at hi
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [add p,add q]
  have me (a b : Y) (t : ℝ) : m (A t a,A t b) = m (a,b) := by
    change (μ (W (A t a) ∩ W (A t b))).toReal = _
    rw [← (inv t).measure_preimage ((wo _).inter (wo _)).measurableSet.nullMeasurableSet,
      preimage_inter,closeAlong_move,closeAlong_move]
    rfl
  let f : C(Y,ℝ) := ⟨fun z => m (z,x),cont.comp (continuous_id.prodMk continuous_const)⟩
  have obs : UnitMEF.Observable A f := by
    intro a
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous cont) ε hε
    filter_upwards [Metric.ball_mem_nhds a hr] with b hb t
    change dist (m (A t a,x)) (m (A t b,x)) < ε
    rw [← me _ _ (-t),← me (A t b) _ (-t),← A.map_add,← A.map_add,neg_add_cancel,
      A.map_zero_apply,A.map_zero_apply]
    apply h
    rw [Prod.dist_eq, max_lt_iff,dist_self,dist_comm]
    exact ⟨hb,hr⟩
  have ee : μ.real (W y ∩ W x) = μ.real (W x) := by
    have e : μ.real (W x ∩ W x) = μ.real (W y ∩ W x) := he f obs
    rw [inter_self] at e
    exact e.symm
  by_contra! no
  let O := interior U ∩ W x
  have o : IsOpen O := isOpen_interior.inter (wo x)
  have pos : 0 < μ.real O := ENNReal.toReal_pos
    (o.measure_pos μ ⟨x,mem_interior_iff_mem_nhds.mpr hu,0,by simpa using hd⟩).ne'
    (measure_ne_top μ _)
  have sep : Disjoint O (W y ∩ W x) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨⟨t,ht⟩,_⟩
    exact (no z (interior_subset hz.1) y (mem_of_mem_nhds hv) t).not_gt (by rw [dist_comm];exact ht)
  have h := measureReal_mono (μ := μ) (show O ∪ (W y ∩ W x) ⊆ W x from
    union_subset inter_subset_right inter_subset_right)
  rw [measureReal_union sep ((wo y).inter (wo x)).measurableSet,ee] at h
  linarith

end LiuLiuMath.CRC
