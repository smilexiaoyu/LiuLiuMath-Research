import RauzyN4.ConnectedOverlapShrinking

/-! A closed cover whose whole overlap is path connected has cofinal
open neighborhoods with an actually path connected overlap. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.ConnectedClosedCoverNeighborhoods
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem shrink_connected_intersection {X : Type} [TopologicalSpace X]
    [NormalSpace X] [LocallyPathConnectedSpace X]
    {S E U V : Set X} (hS : IsClosed S) (hE : IsClosed E)
    (hSE : IsPathConnected (S ∩ E))
    (hU : IsOpen U) (hV : IsOpen V) (hSU : S ⊆ U) (hEV : E ⊆ V) :
    ∃ U' V' : Set X, IsOpen U' ∧ IsOpen V' ∧ S ⊆ U' ∧ E ⊆ V' ∧
      U' ⊆ U ∧ V' ⊆ V ∧ IsPathConnected (U' ∩ V') := by
  obtain ⟨a,ha⟩ := hSE.nonempty
  have hSEUV : S ∩ E ⊆ U ∩ V := fun _ hx => ⟨hSU hx.1,hEV hx.2⟩
  let T := pathComponentIn (U ∩ V) a
  have hT : IsOpen T := (hU.inter hV).pathComponentIn a
  have hSET : S ∩ E ⊆ T := hSE.subset_pathComponentIn ha hSEUV
  have hTconn : IsPathConnected T := isPathConnected_pathComponentIn (hSEUV ha)
  have hTU : T ⊆ U := pathComponentIn_subset.trans inter_subset_left
  have hTV : T ⊆ V := pathComponentIn_subset.trans inter_subset_right
  obtain ⟨U',V',hU',hV',hSU',hEV',hUU,hVV,hUVT⟩ :=
    ConnectedOverlapShrinking.shrink_intersection hS hE hT hSET hU hV hSU hEV
  refine ⟨U' ∪ T,V' ∪ T,hU'.union hT,hV'.union hT,
    hSU'.trans subset_union_left,hEV'.trans subset_union_left,
    union_subset hUU hTU,union_subset hVV hTV,?_⟩
  have heq : (U' ∪ T) ∩ (V' ∪ T) = T := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      rcases hx with hx | hx
      · rcases hy with hy | hy
        · exact hUVT ⟨hx,hy⟩
        · exact hy
      · exact hx
    · intro hx
      exact ⟨Or.inr hx,Or.inr hx⟩
  rw [heq]
  exact hTconn

end RauzyN4.ConnectedClosedCoverNeighborhoods
