import RauzyN4.MetricANRCriterion
import Mathlib.Topology.Constructions

/-!
The metric absolute-neighborhood-extensor property is inherited by an open
subspace.  The extension supplied by the ambient space is restricted to the
inverse image of the open target subspace.
-/

noncomputable section
open Set Topology

namespace RauzyN4.ANR

universe u v

theorem metricANE_open_subspace
    {X : Type v} [TopologicalSpace X]
    (h : MetricANE.{v,u} X) (U : Set X) (hU : IsOpen U) :
    MetricANE.{v,u} U := by
  intro Y _ A hA f
  let valU : C(U, X) :=
    ⟨(fun z : U => z.1), hU.isOpenEmbedding_subtypeVal.continuous⟩
  let fX : C(A, X) := valU.comp f
  obtain ⟨O, hO, hAO, F, hF⟩ := h Y inferInstance A hA fX
  let V₀ : Set O := F ⁻¹' U
  have hV₀ : IsOpen V₀ := hU.preimage F.continuous
  let V : Set Y := Subtype.val '' V₀
  have hV : IsOpen V := hO.isOpenEmbedding_subtypeVal.isOpenMap V₀ hV₀
  have hVO : V ⊆ O := by
    rintro y ⟨z, _, rfl⟩
    exact z.property
  have hAV : A ⊆ V := by
    intro a ha
    refine ⟨⟨a,hAO ha⟩,?_,rfl⟩
    change F ⟨a,hAO ha⟩ ∈ U
    rw [hF ⟨a,ha⟩]
    exact (f ⟨a,ha⟩).property
  have hFU (y : V) : F ⟨y.val,hVO y.property⟩ ∈ U := by
    obtain ⟨z,hz,he⟩ := y.property
    have hz' : (⟨y.val,hVO y.property⟩ : O) = z := Subtype.ext he.symm
    rw [hz']
    exact hz
  let FV : C(V, U) :=
    ⟨(fun y : V => ⟨F ⟨y.val,hVO y.property⟩,hFU y⟩),
      (F.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  refine ⟨V, hV, hAV, FV, ?_⟩
  intro a
  apply Subtype.ext
  exact hF a

end RauzyN4.ANR
