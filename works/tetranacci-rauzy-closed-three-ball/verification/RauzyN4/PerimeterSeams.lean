import RauzyN4.PerimeterGeometry

/-! Every genuine third original lattice tile meeting a root contact is
accounted for by its perimeter circle. This is not a disk assumption. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 4000000

theorem periodicPoint_tile_iff {a : Mask} (ha : a ∈ nontrivialPeriods) {q : Z4} (hq : IsA3 q) :
    periodicPoint a ∈ translatedTile q ↔ q ∈ periodicStar a := by
  constructor
  · intro hx
    let U := insert q (periodicStar a)
    have h0 : (0 : Z4) ∈ U := Finset.mem_insert_of_mem (periodicStar_zero a)
    have hA : ∀ r ∈ U,IsA3 r := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact hq
      · exact periodicStar_a3 a r hr
    have hN : (jointSet U).Nonempty := by
      refine ⟨periodicPoint a,?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact hx
      · exact periodicStar_common_point a (Finset.mem_filter.mp ha).2.2 r hr
    have hsub := compatible_subset_star h0 (joint_implies_compatible hN) hA
    have hs : periodicStar a ⊆ periodicStar (topMask U) :=
      Finset.subset_insert _ _ |>.trans hsub
    have he : a=topMask U := periodicStars_maximal a _ ha hs
    rw [he]
    exact hsub (Finset.mem_insert_self _ _)
  · exact periodicStar_common_point a (Finset.mem_filter.mp ha).2.2 q

theorem point_root_canonical {U : Finset (Fin 12)} (hU : U ∈ pointRootFamilies) :
    rootJointSet U={periodicPoint (topMask (rootFamily U))} := by
  have hA := (Finset.mem_filter.mp hU).1
  have hN := (root_joint_nonempty_iff (allowedRootFamilies_nonempty U hA)).mpr hA
  have hc := joint_implies_compatible hN
  have hm := compatible_periodic_witness (rootFamily_zero U) hc (rootFamily_a3 U)
  ext x
  constructor
  · intro hx
    exact point_root_joint_subsingleton hU hx hm
  · rintro rfl
    exact hm

def rootSeam (r : Fin 12) : Set R4 := ⋃ j : Fin 12,⋃ (_ : j ≠ r),rootJointSet {r,j}

theorem rootSeam_eq_perimeter (r : Fin 12) : rootSeam r=rootPerimeter r := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    have hU : ({r,j} : Finset (Fin 12)).card=2 := by simp [hj,Ne.symm hj]
    have hN : (rootJointSet {r,j}).Nonempty := ⟨x,hx⟩
    have hA := (root_joint_nonempty_iff (by simp : ({r,j} : Finset (Fin 12)).Nonempty)).mp hN
    by_cases hP : ({r,j} : Finset (Fin 12)) ∈ pointRootFamilies
    · rw [point_root_canonical hP] at hx
      obtain ⟨k,hk⟩ := point_pair_on_perimeter r j hj.symm hP
      have he : x=perimeterVertex r k := by
        exact (Set.mem_singleton_iff.mp hx).trans (congrArg periodicPoint hk)
      rw [he]
      apply mem_iUnion.mpr
      refine ⟨k,?_⟩
      rw [← perimeter_left r k]
      exact (perimeterHomeomorph r k ReversingZipper.leftEnd).property
    · have hi : ({r,j} : Finset (Fin 12)) ∈ Finset.univ.image rootArcFamily := by
        rw [rootArcFamily_range]
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hA,hP⟩,hU⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hi
      have hr : r ∈ rootArcFamily i := by rw [hi]; simp
      obtain ⟨k,hk⟩ := perimeter_covers_arcs r i hr
      apply mem_iUnion.mpr
      refine ⟨k,?_⟩
      change x ∈ rootJointSet (rootArcFamily (perimeterArc r k))
      rwa [hk,hi]
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj,he⟩ := perimeter_two_roots r k
    apply mem_iUnion₂.mpr
    refine ⟨j,hj,?_⟩
    change x ∈ rootJointSet (rootArcFamily (perimeterArc r k)) at hk
    rwa [he] at hk

def fullRootSeam (r : Fin 12) : Set R4 := {x | x ∈ originalTile ∧ x ∈ translatedTile (rootAt r) ∧
  ∃ q : Z4,IsA3 q ∧ q ≠ 0 ∧ q ≠ rootAt r ∧ x ∈ translatedTile q}

theorem rootJoint_pair_mem (x : R4) (r j : Fin 12) :
    x ∈ rootJointSet {r,j} ↔ x ∈ originalTile ∧ x ∈ translatedTile (rootAt r) ∧ x ∈ translatedTile (rootAt j) := by
  simp [rootJointSet,jointSet,rootFamily,translatedTile_zero]
  tauto

theorem balanced_mask_nontrivial {q : Z4} (hq : q ∈ sixBalanced) : positiveMask q ∈ nontrivialPeriods := by
  simp only [sixBalanced,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The entire set of third-tile hits is a circle; isolated incidences are
proved absorbed, rather than silently omitted from the four arcs. -/
theorem fullRootSeam_eq_perimeter (r : Fin 12) : fullRootSeam r=rootPerimeter r := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hr,q,hq,hq0,hqr,hxq⟩
    have hn := (complete_neighbor_classification q).mp ⟨hq,hq0,⟨x,hx,hxq⟩⟩
    rw [shifts_split.1,Finset.mem_union] at hn
    rcases hn with hn|hb
    · rw [← rootAt_range] at hn
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hn
      have hne : j ≠ r := by intro h; subst j; exact hqr hj.symm
      rw [← rootSeam_eq_perimeter]
      apply mem_iUnion₂.mpr
      refine ⟨j,hne,(rootJoint_pair_mem x r j).mpr ⟨hx,hr,?_⟩⟩
      rwa [hj]
    · have hh : x ∈ originalTile ∩ translatedTile q := ⟨hx,hxq⟩
      rw [balanced_contact_eq_singleton hb] at hh
      have he : x=periodicPoint (positiveMask q) := hh
      have hr' : rootAt r ∈ periodicStar (positiveMask q) :=
        (periodicPoint_tile_iff (balanced_mask_nontrivial hb)
          (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem r))).1).mp (he ▸ hr)
      obtain ⟨k,hk⟩ := balanced_perimeter_vertices q hb r hr'
      rw [he,hk]
      apply mem_iUnion.mpr
      refine ⟨k,?_⟩
      change perimeterVertex r k ∈ perimeterPiece r k
      rw [← perimeter_left r k]
      exact (perimeterHomeomorph r k ReversingZipper.leftEnd).property
  · intro x hx
    rw [← rootSeam_eq_perimeter] at hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨hx,hr,hjK⟩ := (rootJoint_pair_mem x r j).mp hx
    have ha := eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem j))
    exact ⟨hx,hr,rootAt j,ha.1,ha.2,rootAt_injective.ne hj,hjK⟩

def fullRootSeamCircle (r : Fin 12) : Circle ≃ₜ fullRootSeam r :=
  (rootPerimeterCircle r).trans (Homeomorph.setCongr (fullRootSeam_eq_perimeter r).symm)

theorem twelve_full_root_seams_are_circles : ∀ r : Fin 12,Nonempty (Circle ≃ₜ fullRootSeam r) :=
  fun r => ⟨fullRootSeamCircle r⟩

end RauzyN4
