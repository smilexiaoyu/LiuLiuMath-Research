import LiuLiuMath.CRC.FlowMeasure

/-! # Full support from minimality -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open MeasureTheory Set Filter Topology

theorem full_support {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : Flow ℝ X)
    (μ : Measure X) [IsProbabilityMeasure μ] (inv : ∀ t, MeasurePreserving (A t) μ μ)
    (minimal : ∀ x, DenseRange (fun t => A t x)) : μ.IsOpenPosMeasure := by
  constructor
  intro U hu hne h
  let V (t : ℝ) := A t ⁻¹' U
  have ho (t) : IsOpen (V t) := hu.preimage (A.continuous_toFun t)
  have cover : univ ⊆ ⋃ t, V t := by
    intro x _
    obtain ⟨t,ht⟩ := (minimal x).exists_mem_open hu hne
    exact mem_iUnion.mpr ⟨t,ht⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V ho cover
  have zero (t) : μ (V t) = 0 :=
    ((inv t).measure_preimage hu.measurableSet.nullMeasurableSet).trans h
  have ht : univ ⊆ ⋃ t : ↥s, V t.val := by
    intro x hx
    obtain ⟨t,ht,hx'⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,hx'⟩
  have hz := measure_mono_null ht (measure_iUnion_null (μ := μ) (fun i => zero i.val))
  simp at hz

end LiuLiuMath.CRC
