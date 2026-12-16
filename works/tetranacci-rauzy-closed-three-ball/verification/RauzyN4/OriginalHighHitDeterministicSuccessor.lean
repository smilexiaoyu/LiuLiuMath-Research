import RauzyN4.OriginalHighHitSuccessorTable

/-! A full-origin positive child family above a singleton coarse joint has
only ONE possible actual inverse point. The checked greatest family is
therefore the complete child hit set, not merely a positive subfamily. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata
open Coloured.Common.Cofaces.ExactStrata.Renormalization
set_option autoImplicit false
set_option maxHeartbeats 16000000

/-- Every point of a full-origin joint maps into ALL coarse parents. -/
theorem fullOrigin_point_maps_parent (i : Fin 1220) (g : Good)
    (hg : g ∈ parentCompleteGoods i) (z : R4)
    (hz : z ∈ joint (select (Table.row i).expanded g.1)) :
    H z ∈ joint (Table.row i).members := by
  refine ⟨H_mem_plane z,?_⟩
  intro c hc
  have hor := ((mem_parentCompleteGoods i g).mp hg).2
  have hm := (same_mem hor c).mpr hc
  obtain ⟨k,hk⟩ := of_decide_eq_true (List.mem_filter.mp hm).2
  exact child_point_in_parent c k (hz.2 _ hk)

theorem high_joint_point_eq (i : HighHitIndex) (y : R4)
    (hy : y ∈ joint (Table.row i.val).members) :
    y = contactPoint (Table.row i.val).common := by
  rw [(Table.row i.val).full_joint,
    contact_singleton (table_three_members_singleton i.val i.property)] at hy
  exact mem_singleton_iff.mp hy

/-- All positive full-origin child masks share the same actual point. -/
theorem fullOrigin_joint_contains_inverse (i : HighHitIndex) (g : Good)
    (hg : g ∈ parentCompleteGoods i.val) (z : R4) (hz : z ∈ stablePlane)
    (hp : H z ∈ joint (Table.row i.val).members) :
    z ∈ joint (select (Table.row i.val).expanded g.1) := by
  obtain ⟨w,hw⟩ := (allClassifiers i.val).positive_nonempty g
    ((mem_parentCompleteGoods i.val g).mp hg).1
  have hwp := fullOrigin_point_maps_parent i.val g hg w hw
  have he : H w = H z := (high_joint_point_eq i (H w) hwp).trans
    (high_joint_point_eq i (H z) hp).symm
  have hwz := H_injective_on_plane hw.1 hz he
  exact hwz ▸ hw

/-- The selected certified mask is EXACT for every actual inverse point. -/
theorem successor_complete_hits (i : HighHitIndex) (z : R4)
    (hz : z ∈ stablePlane) (hp : H z ∈ joint (Table.row i.val).members) :
    sameCells (hitFamily (Table.row i.val).expanded z)
      (select (Table.row i.val).expanded (successorMask i.val)) := by
  obtain ⟨g,hg,hgmask,_,_⟩ := actual_row_point_step i.val z hz hp
  have hsub := select_bit_subset (Table.row i.val).expanded
    ((selected_spec i).2.2.2.2 g hg)
  have hchosen := fullOrigin_joint_contains_inverse i (selected i)
    (selected_spec i).1 z hz hp
  apply Finset.ext
  intro c
  simp only [List.mem_toFinset]
  constructor
  · intro hc
    have hcg := (same_mem hgmask c).mp hc
    have hcsel := hsub c hcg
    simpa only [(selected_spec i).2.1] using hcsel
  · intro hc
    apply (mem_hitFamily _ _ _).mpr
    refine ⟨select_subset _ _ c hc,?_⟩
    apply hchosen.2 c
    simpa only [(selected_spec i).2.1] using hc

theorem successor_exact_guard (i : HighHitIndex) (z : R4)
    (hz : z ∈ stablePlane) (hp : H z ∈ joint (Table.row i.val).members) :
    z ∈ exactStratum (Table.row i.val).expanded
      (select (Table.row i.val).expanded (successorMask i.val)) :=
  (exactStratum_iff_complete_hits _ _ (select_subset _ _) z).mpr
    ⟨hz,successor_complete_hits i z hz hp⟩

theorem successor_normalization (i : HighHitIndex) :
    sameCells (select (Table.row i.val).expanded (successorMask i.val))
      (shiftCells (selected i).2.2 (Table.row (nextIndex i.val)).members) := by
  have hg := (allClassifiers i.val).good_correct (selected i)
    ((mem_parentCompleteGoods i.val (selected i)).mp (selected_spec i).1).1
  change sameCells (select (Table.row i.val).expanded (selected i).1)
    (shiftCells (selected i).2.2 (selected i).2.1.value.members) at hg
  rw [← (selected i).2.1.binding,(selected_spec i).2.1,
    (selected_spec i).2.2.1] at hg
  exact hg

/-- The unique inverse point is itself an explicit translated old marker. -/
def inverseMarker (i : HighHitIndex) : R4 :=
  proj (selected i).2.2 + (highHitPoint (nextHigh i)).val

theorem inverseMarker_in_joint (i : HighHitIndex) :
    inverseMarker i ∈ joint
      (select (Table.row i.val).expanded (successorMask i.val)) := by
  have hs : (Table.row (nextIndex i.val)).common ∈ Data.singletonIds :=
    table_three_members_singleton (nextIndex i.val) (nextHigh i).property
  rw [joint_same (successor_normalization i),joint_shift,
    (Table.row (nextIndex i.val)).full_joint,contact_singleton hs,image_singleton]
  exact mem_singleton _

theorem inverseMarker_equation (i : HighHitIndex) :
    H (inverseMarker i) = (highHitPoint i).val := by
  apply high_joint_point_eq i
  have hh := inverseMarker_in_joint i
  rw [← (selected_spec i).2.1] at hh
  exact fullOrigin_point_maps_parent i.val (selected i) (selected_spec i).1 _ hh

theorem actual_inverse_eq_marker (i : HighHitIndex) (z : R4)
    (hz : z ∈ stablePlane) (hp : H z ∈ joint (Table.row i.val).members) :
    z = inverseMarker i := by
  apply H_injective_on_plane hz (inverseMarker_in_joint i).1
  exact (high_joint_point_eq i (H z) hp).trans (inverseMarker_equation i).symm

/-- Positivity and full-origin coverage still do not imply exactness: the
candidate is exact precisely when it is the certified greatest mask. -/
theorem fullOrigin_exact_iff (i : HighHitIndex) (g : Good)
    (hg : g ∈ parentCompleteGoods i.val) :
    (exactStratum (Table.row i.val).expanded
      (select (Table.row i.val).expanded g.1)).Nonempty ↔
      g.1 = successorMask i.val := by
  constructor
  · rintro ⟨z,hz⟩
    have hp := fullOrigin_point_maps_parent i.val g hg z hz.1
    have he := ((exactStratum_iff_complete_hits _ _ (select_subset _ _) z).mp hz).2
    have hs := successor_complete_hits i z hz.1.1 hp
    exact table_full_origin_masks_faithful i.val i.property g hg (he.symm.trans hs)
  · intro he
    rw [he]
    have hz := inverseMarker_in_joint i
    have hp : H (inverseMarker i) ∈ joint (Table.row i.val).members := by
      apply fullOrigin_point_maps_parent i.val (selected i) (selected_spec i).1
      simpa only [(selected_spec i).2.1] using hz
    exact ⟨inverseMarker i,successor_exact_guard i _ hz.1 hp⟩

/-- Original all-address root points satisfy the deterministic complete step. -/
theorem original_high_hit_successor {r : Fin 12} {n : ℕ} {x : rootContact r}
    (P : Position r n x) (h : 3 ≤ multiplicity r n x) :
    sameCells (hits r (n+1) x)
      (shiftCells (nextShift P.shift)
        (select (Table.row P.index).expanded (successorMask P.index))) ∧
    nextCoordinate r n x P.shift = inverseMarker (P.highHitIndex h) := by
  have hp := nextCoordinate_parent_joint r n x P.index P.shift P.binding
  have hz := nextCoordinate_plane r n x P.shift
  refine ⟨?_,actual_inverse_eq_marker (P.highHitIndex h) _ hz hp⟩
  exact (next_hits_normalize r n x P.index P.shift P.binding).trans
    (same_shift (successor_complete_hits (P.highHitIndex h) _ hz hp) (nextShift P.shift))

/-- A new original Position, retaining the exact full family and translation. -/
def deterministicAdvance {r : Fin 12} {n : ℕ} {x : rootContact r}
    (P : Position r n x) (h : 3 ≤ multiplicity r n x) : Position r (n+1) x where
  index := nextIndex P.index
  shift := nextShift P.shift + (selected (P.highHitIndex h)).2.2
  binding := by
    have he := (original_high_hit_successor P h).1.trans
      (same_shift (successor_normalization (P.highHitIndex h)) (nextShift P.shift))
    rwa [shiftCells_add] at he

end RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
