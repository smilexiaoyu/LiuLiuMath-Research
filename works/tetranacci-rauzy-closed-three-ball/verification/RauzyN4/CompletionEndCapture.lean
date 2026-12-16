import RauzyN4.FrozenCompletionEndGoal

/-! Compactness pays the escape-to-ends argument on the ORIGINAL ambient
space. No extension of a completion map to the original wild boundary is
used or claimed. A single radius is selected before every connected subset.
The selected end is one genuine open member, not their union. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.CompletionEndCapture
open CompletionGluing CompletionEndGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
universe u v

variable {X : Type u} [TopologicalSpace X]

/-- A neighborhood of ALL added boundary points has its entire complement
inside the original embedded space. -/
theorem image_preimage_compl_eq (c : Completion X) (V : Set c.Carrier)
    (hboundary : c.coreᶜ ⊆ V) :
    c.inclusion '' (c.inclusion ⁻¹' Vᶜ) = Vᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    have hc : y ∈ c.core := by
      by_contra hn
      exact hy (hboundary hn)
    obtain ⟨x, rfl⟩ := hc
    exact ⟨x, hy, rfl⟩

/-- Compactness of the whole completion, together with the actual embedding,
produces a compact subset in the ORIGINAL domain. -/
theorem compact_core_outside (c : Completion X) (V : Set c.Carrier)
    (hV : IsOpen V) (hboundary : c.coreᶜ ⊆ V) :
    IsCompact (c.inclusion ⁻¹' Vᶜ) := by
  apply c.open_embedding.isEmbedding.isCompact_iff.mpr
  rw [image_preimage_compl_eq c V hboundary]
  exact hV.isClosed_compl.isCompact

/-- The inverse construction is exact; it is not just an abstract compact core. -/
theorem boundary_neighborhood_complement (c : Completion X) (K : Set X)
    (hK : IsCompact K) :
    IsOpen (c.inclusion '' K)ᶜ ∧ c.coreᶜ ⊆ (c.inclusion '' K)ᶜ ∧
      c.inclusion ⁻¹' ((c.inclusion '' K)ᶜ)ᶜ = K := by
  refine ⟨(hK.image c.inclusion.continuous).isClosed.isOpen_compl, ?_, ?_⟩
  · intro y hy himage
    obtain ⟨x, hx, rfl⟩ := himage
    exact hy ⟨x, rfl⟩
  · rw [compl_compl, Set.preimage_image_eq _ c.open_embedding.injective]

/-- Every approach to an excluded original ambient point escapes every
compact core of the supplied completion. -/
theorem boundary_escape {E : Type u} [MetricSpace E]
    (U : Set E) (p : E) (hp : p ∉ U)
    (c : Completion ↥U) (V : Set c.Carrier)
    (hV : IsOpen V) (hboundary : c.coreᶜ ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ↥U, x.val ∈ Metric.ball p δ → c.inclusion x ∈ V := by
  let K : Set ↥U := c.inclusion ⁻¹' Vᶜ
  have hK : IsCompact K := compact_core_outside c V hV hboundary
  have hKE : IsCompact ((Subtype.val : ↥U → E) '' K) :=
    hK.image continuous_subtype_val
  have hpK : p ∈ ((Subtype.val : ↥U → E) '' K)ᶜ := by
    rintro ⟨x, hx, he⟩
    exact hp (he ▸ x.property)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp hKE.isClosed.isOpen_compl p hpK
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  by_contra hn
  exact hball hx ⟨x, hn, rfl⟩

/-- A connected set in a disjoint open family lies in ONE member. No finite
index-set, compactness of the connected set, or chosen member is assumed. -/
theorem connected_subset_one_open {Y : Type u} [TopologicalSpace Y]
    {ι : Type v} (V : ι → Set Y)
    (hV : ∀ i, IsOpen (V i))
    (hdisjoint : Pairwise (fun i j => Disjoint (V i) (V j)))
    (A : Set Y) (hA : IsConnected A) (hcover : A ⊆ ⋃ i, V i) :
    ∃ i, A ⊆ V i := by
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
  let W : Set Y := ⋃ j, ⋃ (_ : j ≠ i), V j
  have hW : IsOpen W := isOpen_iUnion (fun j => isOpen_iUnion (fun _ => hV j))
  have hd : Disjoint (V i) W := by
    apply Set.disjoint_left.mpr
    intro y hy hyW
    obtain ⟨j, hj⟩ := mem_iUnion.mp hyW
    obtain ⟨hji, hyj⟩ := mem_iUnion.mp hj
    exact Set.disjoint_left.mp (hdisjoint hji) hyj hy
  have hc : A ⊆ V i ∪ W := by
    intro y hy
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hcover hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyj)
    · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hji, hyj⟩⟩)
  exact ⟨i, hA.isPreconnected.subset_left_of_subset_union
    (hV i) hW hd hc ⟨x, hx, hxi⟩⟩

/-- Uniform radius, then arbitrary connected small original subsets, then a
single genuine end neighborhood. The completion remains the original c. -/
theorem single_end_capture {E : Type u} [MetricSpace E]
    (U : Set E) (p : E) (hp : p ∉ U)
    (c : Completion ↥U) (ι : Type v) (V : ι → Set c.Carrier)
    (hV : ∀ i, IsOpen (V i))
    (hdisjoint : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hboundary : c.coreᶜ ⊆ ⋃ i, V i) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (A : Set E) (hA : A ⊆ U ∩ Metric.ball p δ), IsConnected A →
        ∃ i : ι, ∀ x : ↥A,
          c.inclusion ⟨x.val, (hA x.property).1⟩ ∈ V i := by
  obtain ⟨δ, hδ, hescape⟩ :=
    boundary_escape U p hp c (⋃ i, V i) (isOpen_iUnion hV) hboundary
  refine ⟨δ, hδ, ?_⟩
  intro A hA hconn
  letI : ConnectedSpace ↥A := isConnected_iff_connectedSpace.mp hconn
  let g : C(↥A, c.Carrier) :=
    c.inclusion.comp ⟨fun x => ⟨x.val, (hA x.property).1⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hgconn : IsConnected (Set.range g) := by
    simpa only [Set.image_univ] using
      (isConnected_univ.image g g.continuous.continuousOn)
  have hgcover : Set.range g ⊆ ⋃ i, V i := by
    rintro y ⟨x, rfl⟩
    exact hescape ⟨x.val, (hA x.property).1⟩ (hA x.property).2
  obtain ⟨i, hi⟩ := connected_subset_one_open V hV hdisjoint
    (Set.range g) hgconn hgcover
  exact ⟨i, fun x => hi (Set.mem_range_self x)⟩

/-- Independently frozen statements, used unchanged. -/
theorem original_frozen_goal : FrozenCompletionEndGoal := by
  constructor
  · intro E _ U p hp c V hV hb
    exact boundary_escape U p hp c V hV hb
  · intro E _ U p hp c ι V hV hd hb
    exact single_end_capture U p hp c ι V hV hd hb

end RauzyN4.CompletionEndCapture
