import RauzyN4.InteriorChainData

/-! Four entire interior cylinders yield an actual path from 0 to v without
ever using a boundary contact as an interior passage. -/
noncomputable section
open Set Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

def innerCell (i : Fin 4) : Set stablePlane := planeCylinder (innerWord i)

theorem innerCell_pathConnected (i : Fin 4) : IsPathConnected (innerCell i) := planeCylinder_pathConnected _
theorem innerCell_inside (i : Fin 4) : innerCell i ⊆ interior (planeTranslate 0) :=
  planeCylinder_subset_interior _ (innerWord_diagonal i) (innerWord_observer i)

theorem innerCell_join (i : Fin 3) : (innerCell i.castSucc ∩ innerCell i.succ).Nonempty := by
  let a := thirdPoint (witnessNum (innerWitnessA i))
  let b := thirdPoint (witnessNum (innerWitnessB i))
  have ha : a ∈ originalTile := reference_witness_mem _
  have hb : b ∈ originalTile := reference_witness_mem _
  let z := affineWord (innerWord i.castSucc) a
  have hz : z ∈ stablePlane := originalTile_subset_plane (affineWord_mem ha _)
  have hj : proj (innerQ i.castSucc)+a=proj (innerQ i.succ)+b := by
    have h := congrArg thirdPoint (innerWord_join_identity i)
    rw [thirdPoint_sub,thirdPoint_triple,proj_sub] at h
    change a-b=proj (innerQ i.succ)-proj (innerQ i.castSucc) at h
    ext j
    have hj := congrFun h j
    simp only [Pi.add_apply,Pi.sub_apply] at hj ⊢
    linarith
  refine ⟨⟨z,hz⟩,⟨a,ha,rfl⟩,b,hb,?_⟩
  change affineWord (innerWord i.succ) b=affineWord (innerWord i.castSucc) a
  rw [affineWord_at_depth (innerWord_length i.succ) (innerWord_shift i.succ),
      affineWord_at_depth (innerWord_length i.castSucc) (innerWord_shift i.castSucc),hj]

def planeV : stablePlane := ⟨v,v_mem_plane⟩

theorem innerCell_zero : planeZero ∈ innerCell 0 := by
  refine ⟨0,zero_mem_tile,?_⟩
  rw [affineWord_formula,innerWord_first_shift,proj_zero,zero_add]
  change (H^[List.length (innerWord 0)]) (0:R4)=0
  simpa only [Hn_apply] using (Hn (innerWord 0).length).map_zero

theorem innerCell_v : planeV ∈ innerCell 3 := by
  refine ⟨0,zero_mem_tile,?_⟩
  rw [affineWord_formula,innerWord_last_shift]
  have hz : (H^[(innerWord 3).length]) (0:R4)=0 := by simpa only [Hn_apply] using (Hn (innerWord 3).length).map_zero
  rw [hz,add_zero]
  change proj intE0=v
  simp

theorem original_interior_zero_joined_v : JoinedIn (interior (planeTranslate 0)) planeZero planeV := by
  have h01 := (innerCell_pathConnected 0).union (innerCell_pathConnected 1) (innerCell_join 0)
  have h012 : IsPathConnected ((innerCell 0 ∪ innerCell 1) ∪ innerCell 2) := by
    apply h01.union (innerCell_pathConnected 2)
    obtain ⟨x,hx,hy⟩ := innerCell_join 1
    exact ⟨x,Or.inr hx,hy⟩
  have hall : IsPathConnected (((innerCell 0 ∪ innerCell 1) ∪ innerCell 2) ∪ innerCell 3) := by
    apply h012.union (innerCell_pathConnected 3)
    obtain ⟨x,hx,hy⟩ := innerCell_join 2
    exact ⟨x,Or.inr hx,hy⟩
  apply (hall.joinedIn planeZero (Or.inl (Or.inl (Or.inl innerCell_zero))) planeV (Or.inr innerCell_v)).mono
  rintro x (((h|h)|h)|h)
  · exact innerCell_inside 0 h
  · exact innerCell_inside 1 h
  · exact innerCell_inside 2 h
  · exact innerCell_inside 3 h

end RauzyN4
