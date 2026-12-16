import RauzyN4.FrozenOriginalBoundaryFarDiskGoal

noncomputable section
open Set Topology Classical
namespace RauzyN4.ConnectedOverlapShrinking
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Closed-cover overlap control uses normal separation, not an invalid
excision assumption on an arbitrary closed cover. -/
theorem shrink_intersection {X : Type} [TopologicalSpace X] [NormalSpace X]
    {S E T U V : Set X} (hS : IsClosed S) (hE : IsClosed E) (hT : IsOpen T)
    (hST : S ∩ E ⊆ T) (hU : IsOpen U) (hV : IsOpen V)
    (hSU : S ⊆ U) (hEV : E ⊆ V) :
    ∃ U' V' : Set X, IsOpen U' ∧ IsOpen V' ∧ S ⊆ U' ∧ E ⊆ V' ∧
      U' ⊆ U ∧ V' ⊆ V ∧ U' ∩ V' ⊆ T := by
  have hd : Disjoint (S \ T) (E \ T) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 (hST ⟨hx.1,hy.1⟩)
  obtain ⟨W,Z,hW,hZ,hSW,hEZ,hWZ⟩ := normal_separation (hS.inter hT.isClosed_compl) (hE.inter hT.isClosed_compl) hd
  refine ⟨(W ∪ T) ∩ U,(Z ∪ T) ∩ V,(hW.union hT).inter hU,(hZ.union hT).inter hV,?_,?_,
    inter_subset_right,inter_subset_right,?_⟩
  · intro x hx
    refine ⟨?_,hSU hx⟩
    by_cases ht : x ∈ T
    · exact Or.inr ht
    · exact Or.inl (hSW ⟨hx,ht⟩)
  · intro x hx
    refine ⟨?_,hEV hx⟩
    by_cases ht : x ∈ T
    · exact Or.inr ht
    · exact Or.inl (hEZ ⟨hx,ht⟩)
  · rintro x ⟨⟨hx,hu⟩,⟨hy,hv⟩⟩
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · exact (Set.disjoint_left.mp hWZ hx hy).elim
      · exact hy
    · exact hx

/-- The overlap itself is allowed to be disconnected. All its components
merge in one actual path component of the ORIGINAL target overlap. -/
theorem reducedH0_shrink {X : Type} [TopologicalSpace X] [NormalSpace X]
    [LocallyPathConnectedSpace X] {S E : Set X} (hS : IsClosed S) (hE : IsClosed E)
    (hSE : IsPathConnected (S ∩ E)) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hSU : S ⊆ U) (hEV : E ⊆ V) :
    ∃ U' V' : Set X, IsOpen U' ∧ IsOpen V' ∧ S ⊆ U' ∧ E ⊆ V' ∧
      U' ⊆ U ∧ V' ⊆ V ∧ ∃ h : U' ∩ V' ⊆ U ∩ V,
        IntegerHomology.reducedZeroMap (IntegerHomology.setInclusion h) = 0 := by
  obtain ⟨a,ha⟩ := hSE.nonempty
  have hSEUV : S ∩ E ⊆ U ∩ V := fun _ hx => ⟨hSU hx.1,hEV hx.2⟩
  let T := pathComponentIn (U ∩ V) a
  have hT : IsOpen T := (hU.inter hV).pathComponentIn a
  have hSET : S ∩ E ⊆ T := hSE.subset_pathComponentIn ha hSEUV
  have hTconn : IsPathConnected T := isPathConnected_pathComponentIn (hSEUV ha)
  obtain ⟨U',V',hU',hV',hSU',hEV',hUU,hVV,hUVT⟩ :=
    shrink_intersection hS hE hT hSET hU hV hSU hEV
  have h : U' ∩ V' ⊆ U ∩ V := fun _ hx => ⟨hUU hx.1,hVV hx.2⟩
  refine ⟨U',V',hU',hV',hSU',hEV',hUU,hVV,h,?_⟩
  apply IntegerHomology.reducedZero_inclusion_eq_zero_of_joinedIn h
  intro x hx y hy
  exact (hTconn.joinedIn x (hUVT hx) y (hUVT hy)).mono pathComponentIn_subset

end RauzyN4.ConnectedOverlapShrinking
