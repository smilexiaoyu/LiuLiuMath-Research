import RauzyN4.CompletionRegluingCertified
import Mathlib.Topology.Constructions

/-!
Finite actual ends can be completed independently and glued back to a compact
central piece.  This module constructs the compact Hausdorff carrier and the
literal open dense root map from the supplied individual end completions.
It does not assert that an end has product coordinates or a completion.
-/
noncomputable section
open Set Topology Classical

namespace RauzyN4.FiniteEndCompletion
open CompletionGluing CompletionBoundaryCharts

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def compactCompletion (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Completion X where
  Carrier := X
  topology := inferInstance
  compact := inferInstance
  hausdorff := inferInstance
  inclusion := ⟨id, continuous_id⟩
  open_embedding := IsOpenEmbedding.id
  dense := fun x => subset_closure ⟨x, rfl⟩

theorem compact_hasBoundaryCompletion (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : HasBoundaryCompletion X := by
  refine ⟨compactCompletion X, ?_⟩
  intro x hx
  exact False.elim (hx ⟨x, rfl⟩)

section Sigma
variable {ι : Type} [Finite ι] {X : ι → Type} [∀ i, TopologicalSpace (X i)]
  (c : ∀ i, Completion (X i))

def sigmaRoot : (Σ i, X i) → Σ i, (c i).Carrier :=
  Sigma.map id (fun i => (c i).inclusion)

theorem sigmaRoot_openEmbedding : IsOpenEmbedding (sigmaRoot c) := by
  exact (Topology.isOpenEmbedding_sigmaMap Function.injective_id).mpr
    (fun i => (c i).open_embedding)

theorem sigmaRoot_dense : Dense (range (sigmaRoot c)) := by
  rintro ⟨i, z⟩
  let f : (c i).Carrier → Σ j, (c j).Carrier := fun a => ⟨i, a⟩
  have h : f z ∈ closure (f '' range (c i).inclusion) :=
    image_closure_subset_closure_image continuous_sigmaMk ⟨z, (c i).dense z, rfl⟩
  apply closure_mono (t := range (sigmaRoot c)) ?_ h
  rintro y ⟨a, ⟨x, rfl⟩, rfl⟩
  exact ⟨⟨i, x⟩, rfl⟩

def sigmaCompletion : Completion (Σ i, X i) where
  Carrier := Σ i, (c i).Carrier
  topology := inferInstance
  compact := inferInstance
  hausdorff := inferInstance
  inclusion := ⟨sigmaRoot c, (sigmaRoot_openEmbedding c).continuous⟩
  open_embedding := sigmaRoot_openEmbedding c
  dense := sigmaRoot_dense c

theorem sigmaRoot_fiber (i : ι) (z : (c i).Carrier) :
    z ∈ (c i).core ↔ (⟨i, z⟩ : Σ j, (c j).Carrier) ∈ (sigmaCompletion c).core := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨i, x⟩, rfl⟩
  · rintro ⟨⟨j, x⟩, hx⟩
    change (⟨j, (c j).inclusion x⟩ : Σ k, (c k).Carrier) = ⟨i, z⟩ at hx
    have hji : j = i := congrArg Sigma.fst hx
    subst j
    exact ⟨x, @sigma_mk_injective ι (fun j => (c j).Carrier) i _ _ hx⟩

theorem sigmaCompletion_boundaryCharts (bc : ∀ i, BoundaryCharts halfInterior (c i)) :
    BoundaryCharts halfInterior (sigmaCompletion c) := by
  rintro ⟨i, z⟩ hz
  have hzi : z ∉ (c i).core := fun h => hz ((sigmaRoot_fiber c i z).mp h)
  exact modelAt_push (c i).core (sigmaCompletion c).core halfInterior
    (fun a : (c i).Carrier => (⟨i, a⟩ : Σ j, (c j).Carrier))
    (@Topology.IsOpenEmbedding.sigmaMk ι (fun j => (c j).Carrier)
      (fun j => (c j).topology) i) (sigmaRoot_fiber c i) z (bc i z hzi)
end Sigma

section ActualUnion
variable {X : Type} [TopologicalSpace X] {ι : Type} [Finite ι]
  (T : ι → Set X)

def unionMap : (Σ i, T i) → X := fun x => x.2.val

theorem unionMap_range : range (unionMap T) = ⋃ i, T i := by
  ext x
  constructor
  · rintro ⟨⟨i, y⟩, rfl⟩
    exact mem_iUnion.mpr ⟨i, y.property⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩

theorem unionMap_closedEmbedding (hT : ∀ i, IsClosed (T i))
    (hd : Pairwise (fun i j => Disjoint (T i) (T j))) :
    IsClosedEmbedding (unionMap T) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact continuous_sigma (fun _ => continuous_subtype_val)
  · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    change x.val = y.val at hxy
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.mp (hd hne) x.property (hxy.symm ▸ y.property)
    subst j
    exact congrArg (fun a : T i => (⟨i, a⟩ : Σ j, T j)) (Subtype.ext hxy)
  · intro F hF
    have he : unionMap T '' F =
        ⋃ i, (Subtype.val : T i → X) '' ((fun a : T i => (⟨i, a⟩ : Σ j, T j)) ⁻¹' F) := by
      ext x
      constructor
      · rintro ⟨⟨i, y⟩, hy, rfl⟩
        exact mem_iUnion.mpr ⟨i, y, hy, rfl⟩
      · intro hx
        obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
        exact ⟨⟨i, y⟩, hy, rfl⟩
    rw [he]
    exact isClosed_iUnion_of_finite (fun i =>
      (hT i).isClosedEmbedding_subtypeVal.isClosedMap _
        (hF.preimage continuous_sigmaMk))

def unionHomeomorph (hT : ∀ i, IsClosed (T i))
    (hd : Pairwise (fun i j => Disjoint (T i) (T j))) :
    (Σ i, T i) ≃ₜ (⋃ i, T i) :=
  (unionMap_closedEmbedding T hT hd).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (unionMap_range T))

theorem finite_disjoint_union_hasBoundaryCompletion
    (hT : ∀ i, IsClosed (T i))
    (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hc : ∀ i, HasBoundaryCompletion (T i)) :
    HasBoundaryCompletion (⋃ i, T i) := by
  let c : ∀ i, Completion (T i) := fun i => (hc i).choose
  have bc : ∀ i, BoundaryCharts halfInterior (c i) := fun i => (hc i).choose_spec
  let e := unionHomeomorph T hT hd
  exact ⟨(sigmaCompletion c).along e.symm,
    boundaryCharts_along halfInterior (sigmaCompletion c) e.symm
      (sigmaCompletion_boundaryCharts c bc)⟩

theorem compact_core_and_finite_ends [T2Space X]
    (K : Set X) (hK : IsCompact K) (hT : ∀ i, IsClosed (T i))
    (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hcover : K ∪ (⋃ i, T i) = univ)
    (hc : ∀ i, HasBoundaryCompletion (T i)) : HasBoundaryCompletion X := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨cK, bK⟩ := compact_hasBoundaryCompletion K
  obtain ⟨cT, bT⟩ := finite_disjoint_union_hasBoundaryCompletion T hT hd hc
  have hU : IsClosed (⋃ i, T i) := isClosed_iUnion_of_finite hT
  have hS : IsCompact (K ∩ ⋃ i, T i) :=
    hK.of_isClosed_subset (hK.isClosed.inter hU) inter_subset_left
  exact ⟨closedCoverCompletion K (⋃ i, T i) hK.isClosed hU hcover hS cK cT,
    boundaryCharts_closedCover halfInterior K (⋃ i, T i) hK.isClosed hU hcover hS cK cT bK bT⟩
end ActualUnion

end RauzyN4.FiniteEndCompletion
