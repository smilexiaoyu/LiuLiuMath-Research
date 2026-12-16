import RauzyN4.OriginalRootCompleteHitTower

/-! An exact finite-table one-step reduction for full original hit families.
Each step retains the actual normalized point. A positive child mask must
cover every coarse parent origin and be the ENTIRE hit mask of that point.
No sufficiency of an unguarded infinite table path is claimed. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata.Renormalization
open Faces Faces.Finite
set_option autoImplicit false
set_option maxHeartbeats 12000000

theorem placed_shift_mem (b : Z4) (c : Cell) (y : R4) :
    y ∈ placed (c.1,b+c.2) ↔ y-proj b ∈ placed c := by
  rw [placed_mem,placed_mem]
  simp only [proj_add]
  congr 1
  abel

theorem hitFamily_shift (b : Z4) (L : Cells) (y : R4) :
    sameCells (hitFamily (shiftCells b L) y)
      (shiftCells b (hitFamily L (y-proj b))) := by
  apply Finset.ext
  intro c
  simp only [List.mem_toFinset,mem_hitFamily,shiftCells,List.mem_map]
  constructor
  · rintro ⟨⟨d,hd,rfl⟩,hy⟩
    exact ⟨d,⟨hd,(placed_shift_mem b d y).mp hy⟩,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    exact ⟨⟨d,hd.1,rfl⟩,(placed_shift_mem b d y).mpr hd.2⟩

theorem joint_shift_point (b : Z4) (L : Cells) (y : R4)
    (hy : y ∈ joint (shiftCells b L)) : y-proj b ∈ joint L := by
  rw [joint_shift] at hy
  obtain ⟨z,hz,he⟩ := hy
  have h : y-proj b = z := by
    change proj b+z=y at he
    rw [← he]
    abel
  rwa [h]

theorem shifted_inverse_step (b : Z4) (y : R4) :
    H (y-proj (nextShift b)) = H y-proj b := by
  have hh : H (proj (nextShift b)) = proj b := by
    simpa only [nextShift,proj,Bool.false_eq_true,ite_false,sub_self,zero_smul,add_zero]
      using carryNext_projection b false false
  change Hlinear (y-proj (nextShift b)) = _
  rw [map_sub]
  change H y-H (proj (nextShift b)) = _
  rw [hh]

theorem sub_proj_plane (y : R4) (hy : y ∈ stablePlane) (b : Z4) :
    y-proj b ∈ stablePlane := by
  have hp : total (proj b) = 0 := total_P _
  change total y = 0 at hy
  change total (y-proj b) = 0
  have h : total (y-proj b) = total y-total (proj b) := by simp [total]; ring
  rw [h,hy,hp,sub_self]

/-- Necessary parent-origin coverage, decidable on the original finite table. -/
def fullOrigins (i : Fin 1220) (m : ℕ) : Prop :=
  sameCells (parentFamily (Table.row i).members (select (Table.row i).expanded m))
    (Table.row i).members
instance (i : Fin 1220) (m : ℕ) : Decidable (fullOrigins i m) := by
  unfold fullOrigins
  infer_instance

def parentCompleteGoods (i : Fin 1220) : List Good :=
  (allClassifiers i).good.filter (fun g => decide (fullOrigins i g.1))

theorem mem_parentCompleteGoods (i : Fin 1220) (g : Good) :
    g ∈ parentCompleteGoods i ↔ g ∈ (allClassifiers i).good ∧ fullOrigins i g.1 := by
  simp only [parentCompleteGoods,List.mem_filter,decide_eq_true_eq]

/-- A complete child mask above the entire coarse joint is in the filtered
finite transition list; positivity alone is not used as exactness. -/
theorem actual_row_point_step (i : Fin 1220) (z : R4) (hz : z ∈ stablePlane)
    (hp : H z ∈ joint (Table.row i).members) :
    ∃ g ∈ parentCompleteGoods i,
      sameCells (hitFamily (Table.row i).expanded z) (select (Table.row i).expanded g.1) ∧
      z ∈ exactStratum (Table.row i).expanded (select (Table.row i).expanded g.1) ∧
      sameCells (select (Table.row i).expanded g.1)
        (shiftCells g.2.2 (Table.row g.2.1.id).members) := by
  let L := (Table.row i).members
  let E := (Table.row i).expanded
  let A := hitFamily E z
  have hsub : ∀ c ∈ A, c ∈ E := hitFamily_subset E z
  have hne : A ≠ [] := by
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil L (Table.row i).nonempty
    obtain ⟨j,hj⟩ := (parent_hit_iff_child_hit c z hz).mp (hp.2 c hc)
    have hm : child c j ∈ E := (same_mem (Table.row i).expansion _).mpr
      ((mem_children L _).mpr ⟨c,hc,j,rfl⟩)
    have ha : child c j ∈ A := (mem_hitFamily E z _).mpr ⟨hm,hj⟩
    intro he; rw [he] at ha; exact List.not_mem_nil ha
  let m := encode E A
  have henc := select_encode_same E A hsub
  have hm0 : m ≠ 0 := by
    intro h
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil A hne
    have hd := (same_mem henc c).mp hc
    rw [show encode E A = 0 from h,select_zero] at hd
    exact List.not_mem_nil hd
  have hj : (joint (select E m)).Nonempty := by
    rw [← joint_same henc]
    exact ⟨z,point_in_hit_joint E z hz⟩
  obtain ⟨g,hg,hgm,hgc⟩ := (allClassifiers i).mask_classified (encode_bound E A) hm0 hj
  have he : sameCells A (select E g.1) := by rwa [hgm]
  have hex : z ∈ exactStratum E (select E g.1) :=
    (exactStratum_iff_complete_hits E _ (select_subset E g.1) z).mpr ⟨hz,he⟩
  have hall : sameCells (parentFamily L A) L :=
    (parentFamily_same_right L (hitFamily_same (Table.row i).expansion z)).trans
      ((parentFamily_complete_hits L z hz).trans (hitFamily_full_of_joint L hp))
  have hor : fullOrigins i g.1 :=
    (parentFamily_same_right L he).symm.trans hall
  refine ⟨g,(mem_parentCompleteGoods i g).mpr ⟨hg,hor⟩,he,hex,?_⟩
  rw [g.2.1.binding]
  exact hgc

end RauzyN4.Coloured.Common.Cofaces.ExactStrata.Renormalization
