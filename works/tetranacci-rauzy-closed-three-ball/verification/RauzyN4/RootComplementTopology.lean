import RauzyN4.OriginalInteriorPaths
import RauzyN4.ExclusiveRootPoints

/-! Positive passage through original open tile interiors and neighborhoods
of actual exclusive seam points. This will prove global nonseparation of a
root without presuming that the root is a disk, ANR, or homology manifold. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

theorem join_from_closure_in_open {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {U A : Set X} (hU : IsOpen U) (hA : IsPathConnected A) (hAU : A ⊆ U)
    {x a : X} (hx : x ∈ closure A) (hxU : x ∈ U) (ha : a ∈ A) : JoinedIn U x a := by
  obtain ⟨V,⟨hV,hP⟩,hVU⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.mp (hU.mem_nhds hxU)
  obtain ⟨y,hyV,hyA⟩ := mem_closure_iff_nhds.mp hx V hV
  exact ((hP.joinedIn x (mem_of_mem_nhds hV) y hyV).mono hVU).trans
    ((hA.joinedIn y hyA a ha).mono hAU)

theorem a3_add {q s : Z4} (hq : IsA3 q) (hs : IsA3 s) : IsA3 (q+s) := by
  simpa only [sub_neg_eq_add] using IsA3_sub hq (IsA3_neg hs)

theorem rootAt_a3 (r : Fin 12) : IsA3 (rootAt r) :=
  (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem r))).1

theorem rootAt_ne_zero (r : Fin 12) : rootAt r ≠ 0 :=
  (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem r))).2

def planeLatticePoint (q : Z4) : stablePlane := ⟨proj q,total_P _⟩
def planeLatticeShift (q : Z4) : stablePlane ≃ₜ stablePlane := planeVectorTranslation (planeLatticePoint q)

theorem proj_on_a3 {q : Z4} (hq : IsA3 q) : proj q=latticeVec q := P_eq_self (latticeVec_mem hq)

@[simp] theorem planeLatticePoint_zero : planeLatticePoint 0=planeZero := by
  apply Subtype.ext
  exact proj_zero

@[simp] theorem planeLatticeShift_zero (q : Z4) : planeLatticeShift q planeZero=planeLatticePoint q := by
  apply Subtype.ext
  exact add_zero _

theorem planeLatticeShift_tile {q : Z4} (hq : IsA3 q) :
    planeLatticeShift q '' planeTranslate 0=planeTranslate q := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change proj q+(y:R4)-latticeVec q ∈ originalTile
    rw [proj_on_a3 hq,add_sub_cancel_left]
    change (y:R4) ∈ translatedTile 0 at hy
    rwa [translatedTile_zero] at hy
  · intro hx
    refine ⟨(planeLatticeShift q).symm x,?_,(planeLatticeShift q).apply_symm_apply x⟩
    change (x:R4)-proj q ∈ translatedTile 0
    rw [translatedTile_zero,proj_on_a3 hq]
    exact hx

theorem planeLatticeShift_interior {q : Z4} (hq : IsA3 q) :
    planeLatticeShift q '' interior (planeTranslate 0)=interior (planeTranslate q) := by
  rw [(planeLatticeShift q).image_interior,planeLatticeShift_tile hq]

theorem translate_interior_pathConnected {q : Z4} (hq : IsA3 q) :
    IsPathConnected (interior (planeTranslate q)) := by
  rw [← planeLatticeShift_interior hq]
  exact original_interior_isPathConnected.image (planeLatticeShift q).continuous

theorem translate_regular_closed {q : Z4} (hq : IsA3 q) :
    closure (interior (planeTranslate q))=planeTranslate q := by
  rw [← planeLatticeShift_interior hq,← (planeLatticeShift q).image_closure,
    original_regular_closed,planeLatticeShift_tile hq]

theorem latticePoint_interior {q : Z4} (hq : IsA3 q) :
    planeLatticePoint q ∈ interior (planeTranslate q) := by
  rw [← planeLatticeShift_interior hq]
  exact ⟨planeZero,zero_interior,planeLatticeShift_zero q⟩

def rootFree (r : Fin 12) : Set stablePlane := (planeTranslate 0 ∩ planeTranslate (rootAt r))ᶜ

theorem rootFree_isOpen (r : Fin 12) : IsOpen (rootFree r) :=
  ((planeTranslate_isClosed 0).inter (planeTranslate_isClosed (rootAt r))).isOpen_compl

theorem translate_interior_subset_rootFree (r : Fin 12) {q : Z4} (hq : IsA3 q) :
    interior (planeTranslate q) ⊆ rootFree r := by
  intro x hx hbad
  by_cases he : q=0
  · subst q
    exact Set.disjoint_left.mp (original_translates_avoid_interior (rootAt_a3 r)
      (by decide : IsA3 0) (rootAt_ne_zero r)) hbad.2 hx
  · exact Set.disjoint_left.mp (original_translates_avoid_interior
      (by decide : IsA3 0) hq (Ne.symm he)) hbad.1 hx

theorem latticePoint_in_rootFree (r : Fin 12) {q : Z4} (hq : IsA3 q) :
    planeLatticePoint q ∈ rootFree r := translate_interior_subset_rootFree r hq (latticePoint_interior hq)

theorem rootFree_join_to_latticePoint (r : Fin 12) {q : Z4} (hq : IsA3 q)
    {x : stablePlane} (hx : x ∈ planeTranslate q) (hxf : x ∈ rootFree r) :
    JoinedIn (rootFree r) x (planeLatticePoint q) := by
  letI : LocallyPathConnectedSpace stablePlane := stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  apply join_from_closure_in_open (rootFree_isOpen r) (translate_interior_pathConnected hq)
    (translate_interior_subset_rootFree r hq) _ hxf (latticePoint_interior hq)
  rwa [translate_regular_closed hq]

/-- Translation of the exact root-exclusive witness. -/
def seamWitness (q : Z4) (s : Fin 12) : stablePlane :=
  planeLatticeShift q ⟨rootExclusivePoint s,originalTile_subset_plane (rootExclusivePoint_mem s).1⟩

theorem seamWitness_mem {q : Z4} (hq : IsA3 q) (s : Fin 12) :
    seamWitness q s ∈ planeTranslate q ∩ planeTranslate (q+rootAt s) := by
  have h := rootExclusivePoint_mem s
  constructor
  · change proj q+rootExclusivePoint s-latticeVec q ∈ originalTile
    rw [proj_on_a3 hq,add_sub_cancel_left]
    exact h.1
  · change proj q+rootExclusivePoint s-latticeVec (q+rootAt s) ∈ originalTile
    rw [proj_on_a3 hq,latticeVec_add]
    have he : latticeVec q+rootExclusivePoint s-(latticeVec q+latticeVec (rootAt s))=
        rootExclusivePoint s-latticeVec (rootAt s) := by abel
    rw [he]
    exact h.2

theorem seamWitness_only_two {q p : Z4} (hq : IsA3 q) (hp : IsA3 p) (s : Fin 12)
    (hx : seamWitness q s ∈ planeTranslate p) : p=q ∨ p=q+rootAt s := by
  by_contra h
  have hnq : p ≠ q := fun he => h (Or.inl he)
  have hnr : p-q ≠ rootAt s := by intro he; apply h; right; rw [← he]; abel
  apply rootExclusivePoint_no_other s (IsA3_sub hp hq) (sub_ne_zero.mpr hnq) hnr
  change rootExclusivePoint s-latticeVec (p-q) ∈ originalTile
  change proj q+rootExclusivePoint s-latticeVec p ∈ originalTile at hx
  rw [latticeVec_sub]
  rw [proj_on_a3 hq] at hx
  have he : rootExclusivePoint s-(latticeVec p-latticeVec q)=latticeVec q+rootExclusivePoint s-latticeVec p := by abel
  rwa [he]

def SafeRootEdge (r : Fin 12) (q : Z4) (s : Fin 12) : Prop :=
  ¬(q=0 ∧ q+rootAt s=rootAt r) ∧ ¬(q=rootAt r ∧ q+rootAt s=0)

theorem seamWitness_free (r s : Fin 12) {q : Z4} (hq : IsA3 q) (hs : SafeRootEdge r q s) :
    seamWitness q s ∈ rootFree r := by
  rintro ⟨h0,hr⟩
  have hz := seamWitness_only_two hq (by decide : IsA3 0) s h0
  have ht := seamWitness_only_two hq (rootAt_a3 r) s hr
  rcases hz with hz|hz <;> rcases ht with ht|ht
  · exact rootAt_ne_zero r (ht.trans hz.symm)
  · exact hs.1 ⟨hz.symm,ht.symm⟩
  · exact hs.2 ⟨ht.symm,hz.symm⟩
  · exact rootAt_ne_zero r (ht.trans hz.symm)

/-- A graph edge is realized by ACTUAL open-complement paths on both sides
of its exact witness. Closed contacts are not silently treated as passages. -/
theorem safe_root_edge_path (r s : Fin 12) {q : Z4} (hq : IsA3 q) (hs : SafeRootEdge r q s) :
    JoinedIn (rootFree r) (planeLatticePoint q) (planeLatticePoint (q+rootAt s)) := by
  have hm := seamWitness_mem hq s
  have hf := seamWitness_free r s hq hs
  exact (rootFree_join_to_latticePoint r hq hm.1 hf).symm.trans
    (rootFree_join_to_latticePoint r (a3_add hq (rootAt_a3 s)) hm.2 hf)

end RauzyN4
