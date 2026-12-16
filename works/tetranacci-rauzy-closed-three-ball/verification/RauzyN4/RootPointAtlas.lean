import RauzyN4.StarUniqueness

/-! Exact point-versus-nonpoint classification of every original root family.
The remaining nonpoint two-root intersections are NOT yet asserted to be arcs. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem finite_forall_from_filter {α : Type*} [DecidableEq α] (S : Finset α)
    (p : α → Prop) [DecidablePred p]
    (h : (S.filter (fun x => ¬p x)).card=0) : ∀ x ∈ S,p x := by
  intro x hx
  by_contra hn
  have he : S.filter (fun x => ¬p x)=∅ := Finset.card_eq_zero.mp h
  have hm : x ∈ S.filter (fun x => ¬p x) := Finset.mem_filter.mpr ⟨hx,hn⟩
  rw [he] at hm
  simpa using hm

def HasBalancedPair (U : Finset Z4) : Prop := ∃ q ∈ U,∃ r ∈ U,q-r ∈ sixBalanced

instance hasBalancedPairDecidable (U : Finset Z4) : Decidable (HasBalancedPair U) := by
  unfold HasBalancedPair
  infer_instance

theorem joint_subsingleton_of_balanced_pair {U : Finset Z4} (hU : HasBalancedPair U) :
    (jointSet U).Subsingleton := by
  obtain ⟨q,hq,r,hr,hbal⟩ := hU
  have hmem {x : R4} (hx : x ∈ jointSet U) :
      x-latticeVec r ∈ originalTile ∩ translatedTile (q-r) := by
    refine ⟨hx r hr,?_⟩
    have ht : x-latticeVec q ∈ originalTile := hx q hq
    change (x-latticeVec r)-latticeVec (q-r) ∈ originalTile
    rw [latticeVec_sub]
    have he : (x-latticeVec r)-(latticeVec q-latticeVec r)=x-latticeVec q := by abel
    rwa [he]
  intro x hx y hy
  exact sub_left_injective (balanced_contact_subsingleton hbal (hmem hx) (hmem hy))

theorem root_point_alternative : ∀ U ∈ allowedRootFamilies,3 ≤ U.card →
    HasBalancedPair (rootFamily U) ∨
      ∃ a ∈ nontrivialPeriods,periodicStar a ⊆ rootFamily U := by
  apply finite_forall_from_filter
  decide

theorem large_root_joint_subsingleton {U : Finset (Fin 12)} (hU : U ∈ allowedRootFamilies)
    (hc : 3 ≤ U.card) : (rootJointSet U).Subsingleton := by
  rcases root_point_alternative U hU hc with hb|⟨a,ha,hs⟩
  · exact joint_subsingleton_of_balanced_pair hb
  · have sub : rootJointSet U ⊆ jointSet (periodicStar a) := by
      intro x hx q hq
      exact hx q (hs hq)
    rw [periodic_star_eq_singleton ha] at sub
    intro x hx y hy
    have hx' : x=periodicPoint a := sub hx
    have hy' : y=periodicPoint a := sub hy
    exact hx'.trans hy'.symm

def pointRootFamilies : Finset (Finset (Fin 12)) :=
  allowedRootFamilies.filter (fun U => 3 ≤ U.card ∨ HasBalancedPair (rootFamily U))

theorem pointRootFamilies_card : pointRootFamilies.card=50 := by decide

theorem pointRootFamilies_distribution :
    (pointRootFamilies.filter (fun U => U.card=2)).card=12 ∧
    (pointRootFamilies.filter (fun U => U.card=3)).card=32 ∧
    (pointRootFamilies.filter (fun U => U.card=4)).card=6 := by decide

theorem point_root_joint_subsingleton {U : Finset (Fin 12)} (hU : U ∈ pointRootFamilies) :
    (rootJointSet U).Subsingleton := by
  obtain ⟨hA,hC⟩ := Finset.mem_filter.mp hU
  rcases hC with hC|hC
  · exact large_root_joint_subsingleton hA hC
  · exact joint_subsingleton_of_balanced_pair hC

theorem allowedRootFamilies_nonempty : ∀ U ∈ allowedRootFamilies,U.Nonempty := by
  apply finite_forall_from_filter
  decide

theorem point_root_joint_singleton {U : Finset (Fin 12)} (hU : U ∈ pointRootFamilies) :
    ∃ x : R4,rootJointSet U={x} := by
  have hA := (Finset.mem_filter.mp hU).1
  obtain ⟨x,hx⟩ := (root_joint_nonempty_iff (allowedRootFamilies_nonempty U hA)).mpr hA
  refine ⟨x,?_⟩
  ext y
  constructor
  · intro hy
    exact point_root_joint_subsingleton hU hy hx
  · rintro rfl
    exact hx

def nonpointRootFamilies : Finset (Finset (Fin 12)) := allowedRootFamilies \ pointRootFamilies

theorem nonpointRootFamilies_card : nonpointRootFamilies.card=36 := by decide

theorem nonpointRootFamilies_distribution :
    (nonpointRootFamilies.filter (fun U => U.card=1)).card=12 ∧
    (nonpointRootFamilies.filter (fun U => U.card=2)).card=24 := by decide

theorem nonpoint_two_corners : ∀ U ∈ nonpointRootFamilies,
    ∃ a ∈ nontrivialPeriods,∃ c ∈ nontrivialPeriods,a ≠ c ∧
      U ⊆ rootIndices a ∧ U ⊆ rootIndices c := by
  apply finite_forall_from_filter
  decide

theorem corner_mem_rootJoint {a : Mask} (ha : a ∈ nontrivialPeriods) {U : Finset (Fin 12)}
    (hs : U ⊆ rootIndices a) : periodicPoint a ∈ rootJointSet U := by
  intro q hq
  apply periodicStar_common_point a (Finset.mem_filter.mp ha).2.2
  rcases Finset.mem_insert.mp hq with rfl|hq
  · exact periodicStar_zero a
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp (hs hi)).2

theorem nonpoint_root_joint_nontrivial {U : Finset (Fin 12)} (hU : U ∈ nonpointRootFamilies) :
    (rootJointSet U).Nontrivial := by
  obtain ⟨a,ha,c,hc,hne,haU,hcU⟩ := nonpoint_two_corners U hU
  exact ⟨periodicPoint a,corner_mem_rootJoint ha haU,
    periodicPoint c,corner_mem_rootJoint hc hcU,
    fun he => hne (nontrivial_periodicPoint_injective ha hc he)⟩

/-- Complete point/nonpoint alternative for all 86 nonempty original root
families. Nonpoint does not yet mean disk or arc. -/
theorem root_joint_singleton_iff {U : Finset (Fin 12)} (hU : U ∈ allowedRootFamilies) :
    (∃ x : R4,rootJointSet U={x}) ↔ U ∈ pointRootFamilies := by
  constructor
  · rintro ⟨x,hx⟩
    by_contra hN
    have ht := nonpoint_root_joint_nontrivial (Finset.mem_sdiff.mpr ⟨hU,hN⟩)
    rw [hx] at ht
    exact Set.not_nontrivial_singleton ht
  · exact point_root_joint_singleton

end RauzyN4
