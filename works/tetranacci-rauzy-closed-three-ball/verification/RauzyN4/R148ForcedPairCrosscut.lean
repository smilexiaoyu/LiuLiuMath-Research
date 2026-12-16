import RauzyN4.R148BridgeCrosscutGeometry
import RauzyN4.R148PrescribedCrosscutPartition

/-! Force progress: two specified actual points, not just protected samples,
are separated by a genuine parent crosscut. Cut the EXTERIOR of a small inner
cell using two bridges and a parent-circle arc. The two exterior children
force at least one parent crosscut to separate the original two points. -/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148ForcedPairCrosscut
open R148FiniteJordanProtection R148CellBridges R148SlitAnnulusBridges
open R148BridgeCrosscutGeometry R148PrescribedCrosscutPartition
open R148MarkedCircleArcs R148CrosscutCirclePair R148MinimalSeparatorFrontiers
open R148BoundaryCircleComponentBound
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4000

/-- The output is a geometrically separating crosscut of the SAME parent. -/
theorem inner_cell_forces_separating_crosscut (P D : Cell) (hDP : D.closed ⊆ P.inside)
    (x y : BoundarySpace) (hx : x ∈ D.inside) (hy : y ∈ P.inside) (hyD : y ∉ D.closed) :
    ∃ (a b : BoundarySpace) (η : Path a b),
      a ∈ range P.circle ∧ b ∈ range P.circle ∧ a ≠ b ∧ IsClosedEmbedding η ∧
      range η ⊆ P.closed ∧ range η ∩ range P.circle = {a,b} ∧
      x ∉ range η ∧ y ∉ range η ∧ ¬ JoinedIn (P.inside \ range η) x y := by
  letI := boundarySpace_locallyPathConnectedSpace
  obtain ⟨T,S,hTS,hyT,hyS,hab,hbd⟩ := exists_two_bridges P D hDP y hy hyD
  obtain ⟨τ,ρ,hτ,hρ,hPC,hPmeet⟩ := exists_marked_arcs P.circle P.embedded
    T.a S.a T.a_circle S.a_circle hab
  have hτP : range τ ⊆ range P.circle := subset_union_left.trans hPC.subset
  obtain ⟨A,hA,hAr,hAo,hAD⟩ := exterior_crosscut T S hTS τ hτ hτP hDP
  have hyA : y ∉ range A := by
    rw [hAr]
    rintro ((h|h)|h)
    · exact hyT h
    · exact (P.sides_cover.subset (Or.inl hy)) (hτP h)
    · exact hyS h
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
      ∃ (a b : BoundarySpace) (η : Path a b),
        a ∈ range P.circle ∧ b ∈ range P.circle ∧ a ≠ b ∧ IsClosedEmbedding η ∧
        range η ⊆ P.closed ∧ range η ∩ range P.circle = {a,b} ∧
        x ∉ range η ∧ y ∉ range η ∧ ¬ JoinedIn (P.inside \ range η) x y := by
    obtain ⟨η,hη,hηr,hηP,hηC⟩ := parent_crosscut T S hTS μ hμ hμD hDP
    have hxη : x ∉ range η := by
      rw [hηr]
      rintro ((h|h)|h)
      · exact disjoint_left.mp (R148BridgeCrosscutGeometry.Bridge.avoids_inner T) h hx
      · exact disjoint_left.mp (circle_not_inside D) (hμD h) hx
      · exact disjoint_left.mp (R148BridgeCrosscutGeometry.Bridge.avoids_inner S) h hx
    have hyη : y ∉ range η := by
      rw [hηr]
      rintro ((h|h)|h)
      · exact hyT h
      · exact hyD (circle_subset_closed D (hμD h))
      · exact hyS h
    have hcover : range J ⊆ range P.circle ∪ range η := by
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
    refine ⟨T.a,S.a,η,T.a_circle,S.a_circle,hab,hη,hηP,hηC,hxη,hyη,?_⟩
    intro hpath
    have hpJ : JoinedIn (range J)ᶜ x y := hpath.mono (by
      intro z hz hj
      rcases hcover hj with hc|hη
      · exact (P.sides_cover.subset (Or.inl hz.1)) hc
      · exact hz.2 hη)
    have sep := separates_frontier_of_open hI
      (singleton_subset_iff.mpr hyI) (singleton_subset_iff.mpr hxcl)
    rw [hFI] at sep
    exact sep.not_mem_connectedComponentIn (mem_singleton y) (mem_singleton x)
      (JoinedIn.target_component hpJ.symm)
  rcases hpart.subset ⟨hyOut,hyA⟩ with hy0 | hy1
  · apply finish β.symm (symm_injective β hβ.injective) ?_ J₀ I₀ hI₀ hF₀ h0D hy0 ?_
    · rw [Path.symm_range]
      exact subset_union_right.trans hDcov.subset
    · rw [hr₀,Path.symm_range]
  · apply finish α hα.injective (subset_union_left.trans hDcov.subset) J₁ I₁ hI₁ hF₁ h1D hy1
    rw [hr₁,union_comm]

/-- The inner shielding cell is actually constructed away from the second
point. Only the supplied original parent and two different interior points
are inputs; there is no unknown separating cut or chart. -/
theorem exists_point_separating_crosscut (P : Cell) (x y : BoundarySpace)
    (hx : x ∈ P.inside) (hy : y ∈ P.inside) (hxy : x ≠ y) :
    ∃ (a b : BoundarySpace) (η : Path a b),
      a ∈ range P.circle ∧ b ∈ range P.circle ∧ a ≠ b ∧ IsClosedEmbedding η ∧
      range η ⊆ P.closed ∧ range η ∩ range P.circle = {a,b} ∧
      x ∉ range η ∧ y ∉ range η ∧ ¬ JoinedIn (P.inside \ range η) x y := by
  obtain ⟨D,hxD,hDP⟩ := exists_small_cell x (P.inside \ {y})
    ((P.inside_open.sdiff isClosed_singleton).mem_nhds ⟨hx,hxy⟩)
  exact inner_cell_forces_separating_crosscut P D (hDP.trans sdiff_subset) x y hxD hy
    (fun h => (hDP h).2 rfl)

end RauzyN4.R148ForcedPairCrosscut
