import RauzyN4.R148FiniteBridgeAvoidance
import RauzyN4.R148ClosedSplitGeometry

/-! An original INTERIOR point can be separated from any distinct point
of the ENTIRE closed parent, including a boundary/seam point. The proof
retains the actual exterior partition of BA but chooses its parent arc away
from the marked boundary point. No accessibility of that point is assumed. -/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148MixedPointSeparation
open R148FiniteJordanProtection R148CellBridges R148SlitAnnulusBridges
open R148FiniteBridgeAvoidance R148BridgeCrosscutGeometry R148PrescribedCrosscutPartition
open R148MarkedCircleArcs R148CrosscutCirclePair R148ClosedSplitGeometry
open R148ProtectedJordanSubdivision R148PointSeparatingSubdivision
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

/-- The second marked point is only required in the CLOSED parent. -/
theorem inner_cell_separates_closed_point (P D : Cell) (hDP : D.closed ⊆ P.inside)
    (x y : BoundarySpace) (hx : x ∈ D.inside) (hy : y ∈ P.closed) (hyD : y ∉ D.closed) :
    ∃ S : BinarySplit P, x ∈ S.left.inside ∧ y ∈ S.right.closed ∧ y ∉ S.left.closed := by
  classical
  obtain ⟨T,S,hTS,hTG,hSG,hab,hbd⟩ := two_bridges_avoiding_finite P D hDP {y}
  have hyT : y ∉ range T.path := fun h => disjoint_left.mp hTG h (by simp)
  have hyS : y ∉ range S.path := fun h => disjoint_left.mp hSG h (by simp)
  obtain ⟨τ,hτ,hτP,hyτ⟩ := circle_arc_avoiding P T.a S.a y T.a_circle S.a_circle hab
    (fun he => hyT ⟨0,T.path.source.trans he.symm⟩)
    (fun he => hyS ⟨0,S.path.source.trans he.symm⟩)
  obtain ⟨A,hA,hAr,hAo,hAD⟩ := exterior_crosscut T S hTS τ hτ hτP hDP
  have hyA : y ∉ range A := by
    rw [hAr]
    exact fun h => h.elim (fun h => h.elim hyT hyτ) hyS
  have hyOut : y ∈ D.outside := by rw [←closed_compl D]; exact hyD
  obtain ⟨α,β,J₀,J₁,hα,hβ,hDcov,hDmeet,hJ₀,hJ₁,hr₀,hr₁,hJun,hJint⟩ :=
    crosscut_circle_pair D.circle D.embedded T.b S.b T.b_circle S.b_circle hbd A hA hAD
  obtain ⟨I₀,I₁,hI₀,hI₁,hIc₀,hIc₁,hdis,h0D,h1D,hpart,hF₀,hF₁,hclun,hclin⟩ :=
    crosscut_partitions_prescribed D.circle D.embedded D.outside D.inside
      D.outside_pathConnected D.inside_pathConnected
      ((union_comm _ _).trans D.sides_cover) D.outside_frontier D.inside_frontier
      D.outside_closure D.inside_closure x hx
      T.b S.b T.b_circle S.b_circle hbd A hA hAo hAD
      α β J₀ J₁ hα hβ hDcov hDmeet hJ₀ hJ₁ hr₀ hr₁ hJun hJint
  have finish (μ : Path T.b S.b) (hμ : Function.Injective μ)
      (hμD : range μ ⊆ range D.circle)
      (J : C(loopCircle,BoundarySpace)) (I : Set BoundarySpace)
      (hI : IsOpen I) (hFI : frontier I = range J)
      (hID : I ⊆ D.outside) (hyI : y ∈ I)
      (hJ : range J ⊆ range A ∪ range μ) :
      ∃ R : BinarySplit P, x ∈ R.left.inside ∧ y ∈ R.right.closed ∧ y ∉ R.left.closed := by
    obtain ⟨η,hη,hηr,hηP,hηC⟩ := parent_crosscut T S hTS μ hμ hμD hDP
    have hxη : x ∉ range η := by
      rw [hηr]
      rintro ((h|h)|h)
      · exact disjoint_left.mp (R148BridgeCrosscutGeometry.Bridge.avoids_inner T) h hx
      · exact disjoint_left.mp (circle_not_inside D) (hμD h) hx
      · exact disjoint_left.mp (R148BridgeCrosscutGeometry.Bridge.avoids_inner S) h hx
    have hcover : frontier I ⊆ range P.circle ∪ range η := by
      rw [hFI]
      intro z hz
      rcases hJ hz with ha | hm
      · rw [hAr] at ha
        rcases ha with (ht|hl)|hs
        · exact Or.inr (hηr.symm ▸ Or.inl (Or.inl ht))
        · exact Or.inl (hτP hl)
        · exact Or.inr (hηr.symm ▸ Or.inr hs)
      · exact Or.inr (hηr.symm ▸ Or.inl (Or.inr hm))
    have hxcl : x ∉ closure I := by
      intro hc
      have h := closure_mono hID hc
      rw [D.outside_closure] at h
      exact h hx
    obtain ⟨R,hR⟩ := binarySplit_of_crosscut P T.a S.a T.a_circle S.a_circle hab η hη hηP hηC
    apply split_separates_frontier P R x y (hDP (subset_closure hx)) (hR ▸ hxη) hy I hI hxcl hyI
    rwa [hR]
  rcases hpart.subset ⟨hyOut,hyA⟩ with hy0 | hy1
  · apply finish β.symm (symm_injective β hβ.injective) ?_ J₀ I₀ hI₀ hF₀ h0D hy0 ?_
    · rw [Path.symm_range]; exact subset_union_right.trans hDcov.subset
    · rw [hr₀,Path.symm_range]
  · apply finish α hα.injective (subset_union_left.trans hDcov.subset) J₁ I₁ hI₁ hF₁ h1D hy1
    rw [hr₁,union_comm]

/-- Entire closed-pair conclusion when the first point is interior. -/
theorem interior_closed_separating_split (P : Cell) (x y : BoundarySpace)
    (hx : x ∈ P.inside) (hy : y ∈ P.closed) (hxy : x ≠ y) :
    ∃ S : BinarySplit P, x ∈ S.left.closed ∧ x ∉ S.right.closed ∧
      y ∈ S.right.closed ∧ y ∉ S.left.closed := by
  obtain ⟨D,hxD,hDP⟩ := exists_small_cell x (P.inside \ {y})
    ((P.inside_open.sdiff isClosed_singleton).mem_nhds ⟨hx,hxy⟩)
  obtain ⟨S,hxl,hyr,hyL⟩ := inner_cell_separates_closed_point P D (hDP.trans sdiff_subset)
    x y hxD hy (fun h => (hDP h).2 rfl)
  exact ⟨S,subset_closure hxl,fun hc => disjoint_left.mp
    (open_disjoint_closed S.left S.right S.child_disjoint) hxl hc,hyr,hyL⟩

end RauzyN4.R148MixedPointSeparation
