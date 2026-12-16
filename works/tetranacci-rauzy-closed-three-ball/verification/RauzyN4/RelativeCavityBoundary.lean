import RauzyN4.CavityHull
import RauzyN4.ActualTerminalBoundaryCollar
import RauzyN4.TerminalCollarOrientation
import RauzyN4.FiniteFrontierPLManifold
import RauzyN4.ActualBoundaryComplexity

/- Main mathematical content: a component-saturated cavity hull retains WHOLE original
   boundary components, not arbitrary closed subsets of them. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeCavityBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {X B I : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
  [TopologicalSpace B] {e : B → X}

theorem frontier_hull_subset (K : Set X) (a : I → X) (hK : IsClosed K) :
    frontier (CavityHull.hull K a) ⊆ frontier K := by
  intro x hx
  have hxH : x ∈ CavityHull.hull K a :=
    (CavityHull.hull_closed K a hK).frontier_subset hx
  have hxK : x ∈ K := by
    by_contra hn
    exact hx.2 (CavityHull.added_points_interior K a hK hxH hn)
  exact ⟨subset_closure hxK, fun hi => hx.2
    (interior_mono (CavityHull.subset_hull K a) hi)⟩

theorem outward_piece_dichotomy (K : Set X) (a : I → X)
    (c : ThreeManifold.TwoSidedCollar e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (A : Set B) (hA : IsPreconnected A) :
    c.toFun '' (A ×ˢ Ioi (0 : ℝ)) ⊆ CavityHull.hull K a ∨
      c.toFun '' (A ×ˢ Ioi (0 : ℝ)) ⊆ (CavityHull.hull K a)ᶜ := by
  let P := c.toFun '' (A ×ˢ Ioi (0 : ℝ))
  have hP : IsPreconnected P :=
    (hA.prod isConnected_Ioi.isPreconnected).image c.toFun
      c.isOpenEmbedding_toFun.continuous.continuousOn
  have hPK : P ⊆ Kᶜ := by
    rintro x ⟨p, hp, rfl⟩ hk
    exact (not_le_of_gt hp.2) ((hside p).mp hk)
  by_cases hn : P.Nonempty
  · obtain ⟨z, hz⟩ := hn
    by_cases hzH : z ∈ CavityHull.hull K a
    · left
      exact (hP.subset_connectedComponentIn hz hPK).trans
        (CavityHull.unselected_component_subset K a hzH)
    · right
      have hzU : z ∈ ⋃ i, CavityHull.region K a i := by
        simpa only [CavityHull.hull, mem_compl_iff, not_not] using hzH
      obtain ⟨i, hi⟩ := mem_iUnion.mp hzU
      have hPR : P ⊆ CavityHull.region K a i := by
        have h := hP.subset_connectedComponentIn hz hPK
        change P ⊆ connectedComponentIn Kᶜ (a i)
        rw [connectedComponentIn_eq hi]
        exact h
      intro x hx
      change x ∈ (⋃ i, CavityHull.region K a i)ᶜᶜ
      simpa only [compl_compl] using mem_iUnion.mpr ⟨i, hPR hx⟩
  · left
    intro x hx
    exact (hn ⟨x,hx⟩).elim

theorem zero_section_closure_positive (c : ThreeManifold.TwoSidedCollar e)
    (A : Set B) : e '' A ⊆ closure (c.toFun '' (A ×ˢ Ioi (0 : ℝ))) := by
  rintro x ⟨b, hb, rfl⟩
  have hb0 : (b, (0 : ℝ)) ∈ closure (A ×ˢ Ioi (0 : ℝ)) := by
    rw [closure_prod_eq, closure_Ioi]
    exact ⟨subset_closure hb, by change (0:ℝ) ≤ 0; exact le_rfl⟩
  exact image_closure_subset_closure_image c.isOpenEmbedding_toFun.continuous
    ⟨(b, 0), hb0, c.zero_eq b⟩

/-- The decisive new local theorem. One old clopen connected boundary
    component is either entirely swallowed into the hull interior, or is
    entirely retained as actual frontier. -/
theorem boundary_piece_dichotomy (K : Set X) (a : I → X)
    (c : ThreeManifold.TwoSidedCollar e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (A : Set B) (hAo : IsOpen A) (hA : IsPreconnected A) :
    e '' A ⊆ interior (CavityHull.hull K a) ∨
      e '' A ⊆ frontier (CavityHull.hull K a) := by
  have hzero : e '' A ⊆ K := by
    rintro x ⟨b, hb, rfl⟩
    rw [← c.zero_eq b]
    exact (hside (b, 0)).mpr (le_refl _)
  rcases outward_piece_dichotomy K a c hside A hA with hin | hout
  · left
    let W := c.toFun '' (A ×ˢ (univ : Set ℝ))
    have hWo : IsOpen W := c.isOpenEmbedding_toFun.isOpenMap _ (hAo.prod isOpen_univ)
    have hWH : W ⊆ CavityHull.hull K a := by
      rintro x ⟨p, hp, rfl⟩
      by_cases ht : p.2 ≤ 0
      · exact CavityHull.subset_hull K a ((hside p).mpr ht)
      · exact hin ⟨p, ⟨hp.1, lt_of_not_ge ht⟩, rfl⟩
    rintro x ⟨b, hb, rfl⟩
    exact interior_maximal hWH hWo ⟨(b, 0), ⟨hb, mem_univ _⟩, c.zero_eq b⟩
  · right
    intro x hx
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure (CavityHull.subset_hull K a (hzero hx)),
      closure_mono hout (zero_section_closure_positive c A hx)⟩

/-- From a finite clopen connected partition of the original full
    boundary, the hull frontier is exactly a SUBFAMILY of that partition.
    The selected predicate is independently geometric: actual contact
    with the new frontier. No component matching is an input. -/
theorem frontier_subfamily {J : Type*}
    (K : Set X) (a : I → X) (hK : IsClosed K)
    (c : ThreeManifold.TwoSidedCollar e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (A : J → Set B) (hAo : ∀j, IsOpen (A j))
    (hA : ∀j, IsPreconnected (A j))
    (hcover : frontier K = ⋃j, e '' A j) :
    frontier (CavityHull.hull K a) =
      ⋃j : {j : J // (e '' A j ∩ frontier (CavityHull.hull K a)).Nonempty},
        e '' A j.val := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover.subset (frontier_hull_subset K a hK hx))
    exact mem_iUnion.mpr ⟨⟨j, ⟨x, hj, hx⟩⟩, hj⟩
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    rcases boundary_piece_dichotomy K a c hside (A j.val) (hAo _) (hA _) with hi | hf
    · obtain ⟨z, hzA, hzf⟩ := j.property
      exact (hzf.2 (hi hzA)).elim
    · exact hf hj

end RauzyN4.RelativeCavityBoundary
