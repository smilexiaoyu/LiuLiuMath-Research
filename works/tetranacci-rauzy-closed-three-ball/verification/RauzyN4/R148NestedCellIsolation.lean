import RauzyN4.R148NestedCellCapture
import RauzyN4.R148FiniteBridgeAvoidance

/-! Two actual crosscuts isolate a prescribed strictly nested original
Jordan Cell as an EXACT child. First follow one inner-circle arc between
two disjoint bridges; then cut the selected child along the complementary
inner-circle arc. No approximate or newly chosen replacement for D occurs. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148NestedCellIsolation
open R148FiniteJordanProtection R148ProtectedJordanSubdivision
open R148PointSeparatingSubdivision R148NestedCellCapture
open R148FiniteBridgeAvoidance R148CellBridges R148BridgeCrosscutGeometry R148MarkedCircleArcs
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/-- Exactly two successive ORIGINAL cuts suffice. The second cut is a
whole complementary arc of D's original circle; the first cut meets the
whole closed D in the other arc. The designated Cell record is retained. -/
theorem isolate_nested_cell (P D : Cell) (hDP : D.closed ⊆ P.inside) :
    ∃ (S : BinarySplit P) (R : BinarySplit S.left),
      R.left = D ∧ range R.cut ⊆ range D.circle ∧
      (range S.cut ∩ D.closed) ∪ range R.cut = range D.circle := by
  obtain ⟨T,T',hTT,_,_,hab,huv⟩ := two_bridges_avoiding_finite P D hDP ∅
  obtain ⟨μ,ν,hμ,hν,hC,hmeet⟩ := exists_marked_arcs D.circle D.embedded
    T.b T'.b T.b_circle T'.b_circle huv
  have hμD : range μ ⊆ range D.circle := subset_union_left.trans hC.subset
  have hνD : range ν ⊆ range D.circle := subset_union_right.trans hC.subset
  have huμ : T.b ∈ range μ := ⟨0,μ.source⟩
  have hvμ : T'.b ∈ range μ := ⟨1,μ.target⟩
  obtain ⟨η,hη,hηr,hηP,hηC⟩ := parent_crosscut T T' hTT μ hμ.injective hμD hDP
  have hηD : range η ∩ D.closed = range μ := by
    apply Subset.antisymm
    · rintro z ⟨hz,hd⟩
      rw [hηr] at hz
      rcases hz with (ht|hm)|ht'
      · have he : z = T.b := T.inner_meet.subset ⟨ht,hd⟩
        exact he ▸ huμ
      · exact hm
      · have he : z = T'.b := T'.inner_meet.subset ⟨ht',hd⟩
        exact he ▸ hvμ
    · intro z hz
      exact ⟨hηr.symm ▸ Or.inl (Or.inr hz),circle_subset_closed D (hμD hz)⟩
  have hηavoid : Disjoint D.inside (range η) := by
    apply disjoint_left.mpr
    intro z hi he
    have hm := hηD.subset ⟨he,subset_closure hi⟩
    exact disjoint_left.mp (circle_not_inside D) (hμD hm) hi
  obtain ⟨S₀,hS₀⟩ := binarySplit_of_crosscut P T.a T'.a T.a_circle T'.a_circle hab η hη hηP hηC
  obtain ⟨S,hSS₀,hDL⟩ := capture_inside S₀ D (fun z hz => hDP (subset_closure hz))
    (by rwa [hS₀])
  have hS : range S.cut = range η := hSS₀.trans hS₀
  have hSD : range S.cut ∩ D.closed = range μ := by rwa [hS]
  have hμS : range μ ⊆ range S.cut := hSD.symm.subset.trans inter_subset_left
  have huL : T.b ∈ range S.left.circle := cut_in_left_circle S (hμS huμ)
  have hvL : T'.b ∈ range S.left.circle := cut_in_left_circle S (hμS hvμ)
  have hDclL : D.closed ⊆ S.left.closed := closure_mono hDL
  have hνL : range ν ⊆ S.left.closed := hνD.trans ((circle_subset_closed D).trans hDclL)
  have hνmeet : range ν ∩ range S.left.circle = {T'.b,T.b} := by
    apply Subset.antisymm
    · rintro z ⟨hzν,hzC⟩
      rcases left_circle_in_parent_and_cut S hzC with hzP | hzS
      · exact False.elim (disjoint_left.mp (circle_not_inside P) hzP
          (hDP (circle_subset_closed D (hνD hzν))))
      · have hzμ : z ∈ range μ := hSD.subset
          ⟨hzS,circle_subset_closed D (hνD hzν)⟩
        simpa only [pair_comm] using hmeet.subset ⟨hzμ,hzν⟩
    · rintro z (rfl|rfl)
      · exact ⟨⟨0,ν.source⟩,hvL⟩
      · exact ⟨⟨1,ν.target⟩,huL⟩
  obtain ⟨R₀,hR₀⟩ := binarySplit_of_crosscut S.left T'.b T.b hvL huL huv.symm ν hν hνL hνmeet
  have hνavoid : Disjoint D.inside (range ν) := disjoint_left.mpr
    (fun z hi hv => disjoint_left.mp (circle_not_inside D) (hνD hv) hi)
  obtain ⟨Q,hQR₀,hDQ⟩ := capture_inside R₀ D hDL (by rwa [hR₀])
  have hQ : range Q.cut = range ν := hQR₀.trans hR₀
  have hsafe : Q.left.inside ⊆ (range D.circle)ᶜ := by
    intro z hz hc
    rcases hC.symm.subset hc with hm|hv
    · exact disjoint_left.mp (left_avoids_cut S) (Q.left_in hz) (hμS hm)
    · exact disjoint_left.mp (left_avoids_cut Q) hz (hQ.symm ▸ hv)
  obtain ⟨d,hd⟩ := D.inside_pathConnected.nonempty
  have hQD : Q.left.inside ⊆ D.inside :=
    Q.left.inside_pathConnected.isConnected.isPreconnected.subset_left_of_subset_union
      D.inside_open D.outside_open D.sides_disjoint
      (hsafe.trans D.sides_cover.symm.subset) ⟨d,hDQ hd,hd⟩
  have heq : D.inside = Q.left.inside := Subset.antisymm hDQ hQD
  let R : BinarySplit S.left := replace_left Q D heq
  have hR : range R.cut = range ν := (replace_left_cut Q D heq).trans hQ
  refine ⟨S,R,replace_left_left Q D heq,?_,?_⟩
  · rw [hR]
    exact hνD
  · rw [hSD,hR]
    exact hC

end RauzyN4.R148NestedCellIsolation
