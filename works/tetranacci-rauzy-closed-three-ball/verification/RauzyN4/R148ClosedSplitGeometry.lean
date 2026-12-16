import RauzyN4.R148PointSeparatingSubdivision

/-! Closed-side geometry of actual binary subdivisions. In particular an
open child is disjoint from the OTHER CLOSED child. These are statements
about whole sets, including their original boundary and seam points. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148ClosedSplitGeometry
open R148FiniteJordanProtection R148ProtectedJordanSubdivision
open R148PointSeparatingSubdivision R148CellBridges
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem open_disjoint_closed (D E : Cell) (hd : Disjoint D.inside E.inside) :
    Disjoint D.inside E.closed := by
  have hh : E.closed ⊆ D.insideᶜ := closure_minimal
    (fun z hz hi => disjoint_left.mp hd hi hz) D.inside_open.isClosed_compl
  exact disjoint_left.mpr (fun z hi hc => hh hc hi)

theorem closed_meets_parent_circle (D P : Cell) (hDP : D.inside ⊆ P.inside) :
    D.closed ∩ range P.circle ⊆ range D.circle := by
  rintro x ⟨hx,hxP⟩
  rcases (closure_eq_self_union_frontier (s := D.inside)).subset hx with hi|hf
  · exact False.elim ((P.sides_cover.subset (Or.inl (hDP hi))) hxP)
  · exact D.inside_frontier ▸ hf

/-- The off-diagonal pair is separated by the given original split whenever
its first point is inside a child, and the second lies in an open set whose
frontier is confined to the parent circle plus the SAME cut. -/
theorem split_separates_frontier (P : Cell) (S : BinarySplit P)
    (x y : BoundarySpace) (hx : x ∈ P.inside) (hxcut : x ∉ range S.cut)
    (hy : y ∈ P.closed) (I : Set BoundarySpace) (hI : IsOpen I)
    (hxI : x ∉ closure I) (hyI : y ∈ I)
    (hFI : frontier I ⊆ range P.circle ∪ range S.cut) :
    ∃ R : BinarySplit P, x ∈ R.left.inside ∧ y ∈ R.right.closed ∧ y ∉ R.left.closed := by
  have safe (D : Cell) (hDP : D.inside ⊆ P.inside)
      (hDc : Disjoint D.inside (range S.cut)) (hxD : x ∈ D.inside) :
      D.closed ⊆ Iᶜ := by
    have hs : D.inside ⊆ I ∪ (closure I)ᶜ := by
      intro z hz
      have hn : z ∉ frontier I := by
        intro hf
        rcases hFI hf with hC|hcut
        · exact (P.sides_cover.subset (Or.inl (hDP hz))) hC
        · exact disjoint_left.mp hDc hz hcut
      rw [frontier,hI.interior_eq] at hn
      by_cases hi : z ∈ I
      · exact Or.inl hi
      · exact Or.inr (fun hc => hn ⟨hc,hi⟩)
    have hd : Disjoint I (closure I)ᶜ :=
      disjoint_left.mpr (fun z hi hc => hc (subset_closure hi))
    have hsub : D.inside ⊆ (closure I)ᶜ := by
      rcases D.inside_pathConnected.isConnected.isPreconnected.subset_or_subset
        hI isClosed_closure.isOpen_compl hd hs with h|h
      · exact False.elim (hxI (subset_closure (h hxD)))
      · exact h
    exact closure_minimal (fun z hz hi => hsub hz (subset_closure hi)) hI.isClosed_compl
  have hLc : Disjoint S.left.inside (range S.cut) := disjoint_left.mpr
    (fun z hz hc => (S.residual.symm.subset (Or.inl hz)).2 hc)
  have hRc : Disjoint S.right.inside (range S.cut) := disjoint_left.mpr
    (fun z hz hc => (S.residual.symm.subset (Or.inr hz)).2 hc)
  rcases S.residual.subset ⟨hx,hxcut⟩ with hxl|hxr
  · have hyL : y ∉ S.left.closed := fun hc => safe S.left S.left_in hLc hxl hc hyI
    have hyr : y ∈ S.right.closed := (S.closure_union.symm.subset hy).resolve_left hyL
    exact ⟨S,hxl,hyr,hyL⟩
  · have hyR : y ∉ S.right.closed := fun hc => safe S.right S.right_in hRc hxr hc hyI
    have hyl : y ∈ S.left.closed := (S.closure_union.symm.subset hy).resolve_right hyR
    exact ⟨swap S,hxr,hyl,hyR⟩

end RauzyN4.R148ClosedSplitGeometry
