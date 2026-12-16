import RauzyN4.ArcAtlasData

/-! Exact full-set semantics and exact points of the finite projected atlas. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 4000000

def atlasSet (s : Fin 44) : Set R4 := familySet (atlasQ s)

theorem atlasSet_isCompact (s : Fin 44) : IsCompact (atlasSet s) := familySet_isCompact (atlasQ_zero s)

theorem atlasSet_subset_plane (s : Fin 44) : atlasSet s ⊆ stablePlane :=
  (familySet_subset_tile (atlasQ_zero s)).trans originalTile_subset_plane

theorem atlasSet_step (s : Fin 44) (x : R4) :
    x ∈ atlasSet s ↔ ∃ e : Fin 58,atlasSource e=s ∧
      ∃ y ∈ atlasSet (atlasTarget e),branchAffine (atlasLabel e) y=x := by
  constructor
  · intro hx
    obtain ⟨e,he,hbits⟩ := atlasComplete s (sourceDigits (atlasQ s) x)
      (sourceDigits_valid (atlasQ_pairs s) hx)
    have hm := atlasBranch_match e
    rw [he,hbits] at hm
    obtain ⟨y,hy,hxy⟩ := branch_forward (atlasQ_zero s) hx hm
    exact ⟨e,he,y,hy,hxy⟩
  · rintro ⟨e,he,y,hy,rfl⟩
    have hh := branch_reverse (atlasBranch_match e) ⟨y,hy,rfl⟩
    rwa [he] at hh

def thirdPoint (q : Z4) : R4 := (1/3 : ℝ) • proj q

theorem thirdPoint_mem_plane (q : Z4) : thirdPoint q ∈ stablePlane := by
  change total ((1/3 : ℝ) • proj q)=0
  rw [total_smul]
  have ht : total (proj q)=0 := total_P _
  rw [ht,mul_zero]

theorem thirdPoint_add (q r : Z4) : thirdPoint (q+r)=thirdPoint q+thirdPoint r := by
  simp only [thirdPoint,proj_add,smul_add]

theorem thirdPoint_sub (q r : Z4) : thirdPoint (q-r)=thirdPoint q-thirdPoint r := by
  simp only [thirdPoint,proj_sub,smul_sub]

theorem thirdPoint_triple (q : Z4) : thirdPoint (q+q+q)=proj q := by
  rw [thirdPoint_add,thirdPoint_add]
  ext i
  simp [thirdPoint]
  ring

theorem thirdPoint_integerM (q : Z4) : thirdPoint (integerM q)=H (thirdPoint q) := by
  simp only [thirdPoint,proj_integerM,H_smul]

theorem reference_witness_mem (i : Fin 22) : thirdPoint (witnessNum i) ∈ originalTile := by
  apply finite_coding_witness (fun i : Fin 22 => thirdPoint (witnessNum i)) witnessNext witnessBit
    (fun i => thirdPoint_mem_plane _) ?_ i
  intro j
  rw [witness_identity j,thirdPoint_add,thirdPoint_triple,proj_digitVector,thirdPoint_integerM]

theorem atlasEnd_mem (s : Fin 44) (k : Fin 2) : thirdPoint (atlasEndNum s k) ∈ atlasSet s := by
  intro i
  obtain ⟨j,hj⟩ := atlasEnd_witness s k i
  have he := congrArg thirdPoint hj
  rw [thirdPoint_sub,thirdPoint_triple] at he
  change thirdPoint (atlasEndNum s k)-proj (atlasQ s i) ∈ originalTile
  rw [he]
  exact reference_witness_mem j

theorem atlasSet_nonempty (s : Fin 44) : (atlasSet s).Nonempty := ⟨_,atlasEnd_mem s 0⟩

def pointResidual (s : Fin 32) : Set R4 :=
  (fun x : R4 => x-thirdPoint (atlasEndNum (pointState s) 0)) '' atlasSet (pointState s)

theorem pointResidual_compact (s : Fin 32) : IsCompact (pointResidual s) :=
  (atlasSet_isCompact _).image (continuous_id.sub continuous_const)

theorem finite_atlas_points_exact (s : Fin 32) :
    atlasSet (pointState s)={thirdPoint (atlasEndNum (pointState s) 0)} := by
  let W : Set R4 := ⋃ t : Fin 32,pointResidual t
  have hW : IsCompact W := isCompact_iUnion pointResidual_compact
  have hplane : W ⊆ stablePlane := by
    intro z hz
    obtain ⟨t,x,hx,rfl⟩ := mem_iUnion.mp hz
    exact stable_difference (atlasSet_subset_plane _ hx) (thirdPoint_mem_plane _)
  have hpost : ∀ z ∈ W,∃ u ∈ W,z=H u := by
    intro z hz
    obtain ⟨t,x,hx,rfl⟩ := mem_iUnion.mp hz
    obtain ⟨e,he,y,hy,hxy⟩ := (atlasSet_step _ _).mp hx
    let j := pointTarget e
    have htar : atlasTarget e=pointState j := point_child_target t e he
    refine ⟨y-thirdPoint (atlasEndNum (pointState j) 0),?_,?_⟩
    · apply mem_iUnion.mpr
      exact ⟨j,y,by rwa [← htar],rfl⟩
    · have hid := congrArg thirdPoint (point_child_identity t e he)
      rw [thirdPoint_add,thirdPoint_triple,thirdPoint_integerM,htar] at hid
      rw [← hxy,hid]
      change (proj (atlasLabel e)+H y)-
        (proj (atlasLabel e)+H (thirdPoint (atlasEndNum (pointState j) 0)))=_
      have hsub : H (y-thirdPoint (atlasEndNum (pointState j) 0))=
        H y-H (thirdPoint (atlasEndNum (pointState j) 0)) := by simp [H,M_sub,P_sub]
      rw [hsub]
      abel
  have hz := compact_H_postfixed_zero hW hplane hpost
  ext x
  constructor
  · intro hx
    have h := hz (x-thirdPoint (atlasEndNum (pointState s) 0))
      (mem_iUnion.mpr ⟨s,x,hx,rfl⟩)
    exact sub_eq_zero.mp h
  · rintro rfl
    exact atlasEnd_mem _ _

end RauzyN4
