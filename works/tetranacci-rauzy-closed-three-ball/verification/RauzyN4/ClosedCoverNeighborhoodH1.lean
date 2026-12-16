import RauzyN4.FrozenClosedCoverH1Goal
import RauzyN4.ConnectedClosedCoverNeighborhoods
import RauzyN4.OpenCoverH1Detection

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ClosedCoverNeighborhoodH1
open R148IntegerNeighborhoodCohomology R148SphereNeighborhoodCompactCohomology
open R148PunctureNeighborhoodCohomology (AmbientNeighborhood)
open IntegralComplementRestriction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- Genuine singular cohomology detection on an OPEN union. -/
theorem open_union {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hconn : IsPathConnected (U ∩ V))
    (z : integralSingularCohomology 1 (U ∪ V : Set X))
    (hzU : integralSingularCohomologyMap 1
      (ContinuousMap.inclusion (show U ⊆ U ∪ V from subset_union_left)) z = 0)
    (hzV : integralSingularCohomologyMap 1
      (ContinuousMap.inclusion (show V ⊆ U ∪ V from subset_union_right)) z = 0) : z = 0 := by
  let A : Set (U ∪ V : Set X) := Subtype.val ⁻¹' U
  let B : Set (U ∪ V : Set X) := Subtype.val ⁻¹' V
  have hA : IsOpen A := hU.preimage continuous_subtype_val
  have hB : IsOpen B := hV.preimage continuous_subtype_val
  have hc : A ∪ B = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    exact x.property
  have hAB : IsPathConnected (A ∩ B) :=
    hconn.preimage_coe (fun _ hx => Or.inl hx.1)
  apply OpenCoverH1Detection.open_cover (U ∪ V : Set X) A B hA hB hc hAB z
  · let f : C(A,U) := ⟨fun x => ⟨x.val.val,x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    change integralSingularCohomologyMap 1
      ((ContinuousMap.inclusion (show U ⊆ U ∪ V from subset_union_left)).comp f) z = 0
    rw [integralSingularCohomologyMap_comp, LinearMap.comp_apply, hzU, map_zero]
  · let f : C(B,V) := ⟨fun x => ⟨x.val.val,x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    change integralSingularCohomologyMap 1
      ((ContinuousMap.inclusion (show V ⊆ U ∪ V from subset_union_right)).comp f) z = 0
    rw [integralSingularCohomologyMap_comp, LinearMap.comp_apply, hzV, map_zero]

/-- A closed cover is handled by cofinal actual OPEN neighborhoods, with
no singular-excision assertion about the closed cover itself. -/
theorem closed_cover_detection : ClosedCoverH1Goal.ClosedCoverH1Detection := by
  letI : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  intro S E hS hE hSE z hzS hzE
  obtain ⟨W,x,rfl⟩ := exists_representative (subsetEmbedding (S ∪ E)) 1 z
  rw [restrict_ofNeighborhood] at hzS hzE
  obtain ⟨U,hWU,hxU⟩ := (ofNeighborhood_eq_zero_iff _ _ _ _).mp hzS
  obtain ⟨V,hWV,hxV⟩ := (ofNeighborhood_eq_zero_iff _ _ _ _).mp hzE
  have hSU : S ⊆ U.carrier := fun y hy => U.contains ⟨⟨y,hy⟩,rfl⟩
  have hEV : E ⊆ V.carrier := fun y hy => V.contains ⟨⟨y,hy⟩,rfl⟩
  obtain ⟨U',V',hU',hV',hSU',hEV',hUU,hVV,hconn⟩ :=
    ConnectedClosedCoverNeighborhoods.shrink_connected_intersection
      hS hE hSE U.isOpen V.isOpen hSU hEV
  let N : AmbientNeighborhood (subsetEmbedding (S ∪ E)) :=
    ⟨U' ∪ V',hU'.union hV',by
      rintro y ⟨a,rfl⟩
      rcases a.property with h | h
      · exact Or.inl (hSU' h)
      · exact Or.inr (hEV' h)⟩
  have hWN : W ≤ N := union_subset (hUU.trans hWU) (hVV.trans hWV)
  apply (ofNeighborhood_eq_zero_iff _ _ W x).mpr
  refine ⟨N,hWN,?_⟩
  apply open_union U' V' hU' hV' hconn
  · change integralSingularCohomologyMap 1
      (ContinuousMap.inclusion (show U' ⊆ U' ∪ V' from subset_union_left))
      (integralSingularCohomologyMap 1 (ContinuousMap.inclusion hWN) x) = 0
    rw [← LinearMap.comp_apply, ← integralSingularCohomologyMap_comp]
    change integralSingularCohomologyMap 1
      ((ContinuousMap.inclusion hWU).comp (ContinuousMap.inclusion hUU)) x = 0
    rw [integralSingularCohomologyMap_comp, LinearMap.comp_apply]
    change integralSingularCohomologyMap 1 (ContinuousMap.inclusion hUU)
      (restriction (subsetEmbedding S) 1 _ U hWU x) = 0
    rw [hxU,map_zero]
  · change integralSingularCohomologyMap 1
      (ContinuousMap.inclusion (show V' ⊆ U' ∪ V' from subset_union_right))
      (integralSingularCohomologyMap 1 (ContinuousMap.inclusion hWN) x) = 0
    rw [← LinearMap.comp_apply, ← integralSingularCohomologyMap_comp]
    change integralSingularCohomologyMap 1
      ((ContinuousMap.inclusion hWV).comp (ContinuousMap.inclusion hVV)) x = 0
    rw [integralSingularCohomologyMap_comp, LinearMap.comp_apply]
    change integralSingularCohomologyMap 1 (ContinuousMap.inclusion hVV)
      (restriction (subsetEmbedding E) 1 _ V hWV x) = 0
    rw [hxV,map_zero]

theorem original_frozen_goal : ClosedCoverH1Goal.ClosedCoverH1Detection :=
  closed_cover_detection

end RauzyN4.ClosedCoverNeighborhoodH1
