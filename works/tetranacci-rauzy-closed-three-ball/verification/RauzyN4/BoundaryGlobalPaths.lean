import RauzyN4.IntrinsicRootCircles

/-! The complete original boundary is a compact locally path-connected
path-connected space. This is still NOT a two-manifold or sphere assertion. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

abbrev BoundaryCover := (r : Fin 12) × rootContact r

def boundaryCoverMap (x : BoundaryCover) : BoundarySpace := liftRootPoint x.1 x.2 x.2.property

theorem boundaryCoverMap_continuous : Continuous boundaryCoverMap := by
  apply continuous_sigma
  intro r
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_subtype_val

theorem boundaryCoverMap_surjective : Function.Surjective boundaryCoverMap := by
  intro x
  obtain ⟨r,hr⟩ := boundaryFace_cover x
  refine ⟨⟨r,⟨boundaryVal x,hr⟩⟩,?_⟩
  apply boundaryVal_embedding.injective
  rfl

theorem boundarySpace_compactSpace : CompactSpace BoundarySpace := by
  letI : ∀ r : Fin 12,CompactSpace (rootContact r) :=
    fun r => isCompact_iff_compactSpace.mp (rootContact_isCompact r)
  exact Function.Surjective.compactSpace boundaryCoverMap_continuous boundaryCoverMap_surjective

theorem boundarySpace_locallyPathConnectedSpace : LocallyPathConnectedSpace BoundarySpace := by
  letI : ∀ r : Fin 12,CompactSpace (rootContact r) :=
    fun r => isCompact_iff_compactSpace.mp (rootContact_isCompact r)
  letI : ∀ r : Fin 12,LocallyPathConnectedSpace (rootContact r) := rootContact_locallyPathConnectedSpace
  have hq := boundaryCoverMap_continuous.isClosedMap.isQuotientMap
    boundaryCoverMap_continuous boundaryCoverMap_surjective
  exact hq.locallyPathConnectedSpace

def rootParent : Fin 11 → Fin 12 := ![0,0,0,0,0,1,0,1,3,3,4]

theorem rootParent_lt : ∀ i : Fin 11,(rootParent i).val < i.val+1 := by decide

theorem rootParent_pair_valid : ∀ i : Fin 11,
    ({rootParent i,i.succ} : Finset (Fin 12)) ∈ allowedRootFamilies := by decide

theorem rootParent_meets (i : Fin 11) : (rootContact (rootParent i) ∩ rootContact i.succ).Nonempty := by
  have hu : ({rootParent i,i.succ} : Finset (Fin 12)).Nonempty := by simp
  obtain ⟨x,hx⟩ := (root_joint_nonempty_iff hu).mpr (rootParent_pair_valid i)
  obtain ⟨h0,hp,hi⟩ := (rootJoint_pair_mem x (rootParent i) i.succ).mp hx
  exact ⟨x,⟨h0,hp⟩,h0,hi⟩

def fullRootUnion : Set R4 := ⋃ r : Fin 12,rootContact r

theorem rootUnion_anchor_path (r : Fin 12) {x : R4} (hx : x ∈ rootContact r) :
    JoinedIn fullRootUnion (rootExclusivePoint 0) x := by
  have hAll : ∀ n : ℕ,∀ j : Fin 12,j.val=n → ∀ y ∈ rootContact j,
      JoinedIn fullRootUnion (rootExclusivePoint 0) y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj y hy
      by_cases hz : j.val=0
      · have hj0 : j=0 := Fin.ext hz
        subst j
        exact ((rootContact_isPathConnected 0).joinedIn _ (rootExclusivePoint_mem 0) y hy).mono
          (fun z hz => mem_iUnion.mpr ⟨0,hz⟩)
      · let k : Fin 11 := ⟨j.val-1,by have h:=j.isLt; omega⟩
        have hjk : j=k.succ := by apply Fin.ext; dsimp [k]; omega
        have hlt : (rootParent k).val < n := by
          have hp := rootParent_lt k
          have he : k.val+1=n := by dsimp [k]; omega
          exact hp.trans_eq he
        obtain ⟨z,hzp,hzj⟩ := rootParent_meets k
        have hp := ih (rootParent k).val hlt (rootParent k) rfl z hzp
        rw [hjk] at hy
        exact hp.trans (((rootContact_isPathConnected k.succ).joinedIn z hzj y hy).mono
          (fun a ha => mem_iUnion.mpr ⟨k.succ,ha⟩))
  exact hAll r.val r rfl x hx

theorem fullRootUnion_isPathConnected : IsPathConnected fullRootUnion := by
  refine ⟨rootExclusivePoint 0,mem_iUnion.mpr ⟨0,rootExclusivePoint_mem 0⟩,?_⟩
  intro x hx
  obtain ⟨r,hr⟩ := mem_iUnion.mp hx
  exact rootUnion_anchor_path r hr

theorem boundaryVal_range : boundaryVal '' (Set.univ : Set BoundarySpace)=fullRootUnion := by
  ext x
  constructor
  · rintro ⟨y,_,rfl⟩
    obtain ⟨r,hr⟩ := boundaryFace_cover y
    exact mem_iUnion.mpr ⟨r,hr⟩
  · intro hx
    obtain ⟨r,hr⟩ := mem_iUnion.mp hx
    exact ⟨liftRootPoint r x hr,mem_univ _,rfl⟩

theorem boundarySpace_univ_isPathConnected : IsPathConnected (Set.univ : Set BoundarySpace) := by
  apply boundaryVal_embedding.isPathConnected_iff.mpr
  rw [boundaryVal_range]
  exact fullRootUnion_isPathConnected

/-- Uniform small paths on the entire original boundary. No assertion about
small-loop fillings, punctured homology, or local manifold charts is implied. -/
theorem boundarySpace_uniform_small_paths :
    ∀ ε>0,∃ δ>0,∀ x y : BoundarySpace,dist x y<δ → JoinedIn (Metric.ball x ε) x y := by
  letI := boundarySpace_compactSpace
  letI := boundarySpace_locallyPathConnectedSpace
  exact compact_locallyPathConnected_uniform_paths

end RauzyN4
