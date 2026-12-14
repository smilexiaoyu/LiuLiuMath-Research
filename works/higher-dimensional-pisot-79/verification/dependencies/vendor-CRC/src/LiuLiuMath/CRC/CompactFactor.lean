import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Dynamics.Flow

/-! # A countable basis for Hausdorff factors of compact metric spaces -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC
open Set TopologicalSpace Topology Filter

theorem factor_countable {Y Z : Type} [MetricSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [T2Space Z] {g : Y → Z}
    (hg : Continuous g) (onto : Function.Surjective g) : SecondCountableTopology Z := by
  classical
  let I := ↥(countableBasis Y)
  let : Countable I := (countable_countableBasis Y).to_subtype
  let O (s : Finset I) := ⋃ i ∈ s, (i : Set Y)
  let V (s : Finset I) := (g '' (O s)ᶜ)ᶜ
  suffices IsTopologicalBasis (range V) from this.secondCountableTopology (countable_range _)
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨s,rfl⟩
    exact (hg.isClosedMap _ (isOpen_iUnion fun i => isOpen_iUnion fun _ =>
      (isBasis_countableBasis Y).isOpen i.property).isClosed_compl).isOpen_compl
  intro z U hz hu
  let J := {i : I // i.val ⊆ g ⁻¹' U}
  let K (i : J) := i.val.val
  have hc : IsCompact (g ⁻¹' {z}) := (isClosed_singleton.preimage hg).isCompact
  have cover : g ⁻¹' {z} ⊆ ⋃ i, K i := by
    intro y hy
    have h : y ∈ g ⁻¹' U := by change g y ∈ U; rwa [show g y = z from hy]
    obtain ⟨o,ho,hyo,hs⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open h (hu.preimage hg)
    exact mem_iUnion.mpr ⟨⟨⟨o,ho⟩,hs⟩,hyo⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover K
    (fun i => (isBasis_countableBasis Y).isOpen i.val.property) cover
  let s := t.image (fun i => i.val)
  refine ⟨V s,mem_range_self _,?_,?_⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨i,hi,hy'⟩ := mem_iUnion₂.mp (ht (show y ∈ g ⁻¹' {z} from he))
    exact hy (mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi,hy'⟩)
  · intro w hw
    obtain ⟨y,rfl⟩ := onto w
    have h : y ∈ O s := by
      by_contra hy
      exact hw ⟨y,hy,rfl⟩
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property hy

theorem compatible_metric {Z : Type} [u : UniformSpace Z] [T2Space Z] [CompactSpace Z]
    [SecondCountableTopology Z] : ∃ d : MetricSpace Z, d.toUniformSpace = u := by
  let d := metrizableSpaceMetric Z
  have hc := @CompactSpace.uniformContinuous_of_continuous Z Z u d.toUniformSpace _ id continuous_id
  have hi := @CompactSpace.uniformContinuous_of_continuous Z Z d.toUniformSpace u _ id continuous_id
  refine ⟨d,UniformSpace.ext (le_antisymm ?_ ?_)⟩
  · change Filter.map id _ ≤ _ at hi
    rwa [Filter.map_id] at hi
  · change Filter.map id _ ≤ _ at hc
    rwa [Filter.map_id] at hc

end LiuLiuMath.CRC
