import RauzyN4.ColouredFamilyGeometry

/-! Pairwise necessary tests for real common children and exact affine
normalization of whole finite coloured placement families. Pairwise tests
are never declared sufficient for a multiple intersection. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common
set_option maxHeartbeats 4000000

abbrev pairId (p q : Placement) : Kernel.StateId :=
  (p.1,Kernel.carryIndex (q.2-p.2),q.1)
def PairwiseCarries (L : Family) : Prop := ∀ p ∈ L,∀ q ∈ L,q.2-p.2 ∈ binaryCarries
def Viable (L : Family) : Prop := ∀ p ∈ L,∀ q ∈ L,
  q.2-p.2 ∈ binaryCarries ∧ Kernel.rank (pairId p q)=0
instance (L : Family) : Decidable (PairwiseCarries L) := by unfold PairwiseCarries; infer_instance
instance (L : Family) : Decidable (Viable L) := by unfold Viable; infer_instance

theorem pairId_state {p q : Placement} (h : q.2-p.2 ∈ binaryCarries) :
    Kernel.state (pairId p q)=(p.1,q.2-p.2,q.1) := by
  simp only [Kernel.state,pairId,Kernel.carryIndex_spec h]

theorem actual_pair_rank {L : Family} {x : R4} (hx : x ∈ realize L)
    {p q : Placement} (hp : p ∈ L) (hq : q ∈ L)
    (hcarry : q.2-p.2 ∈ binaryCarries) : Kernel.rank (pairId p q)=0 := by
  apply (Kernel.pair_nonempty_iff_rank_zero _).mp
  refine ⟨x-proj p.2,?_⟩
  rw [pairId_state hcarry]
  refine ⟨hx.2 p hp,?_⟩
  change x-proj p.2-proj (q.2-p.2) ∈ tile q.1
  rw [proj_sub]
  have he : x-proj p.2-(proj q.2-proj p.2)=x-proj q.2 := by abel
  rw [he]
  exact hx.2 q hq

theorem actual_child_viable {L T : Family} (hL : PairwiseCarries L)
    (hT : T ∈ children L) {y : R4} (hy : y ∈ realize T) : Viable T := by
  intro u hu v hv
  obtain ⟨p,hp,a,ha,he⟩ := children_origin hT hu
  obtain ⟨q,hq,b,hb,hf⟩ := children_origin hT hv
  subst u
  subst v
  let s : PairState := (p.1,q.2-p.2,q.1)
  have hchild : (y-proj (rawPlace p a).2) ∈ pairSet (pairChild s a b) := by
    refine ⟨hy.2 _ hu,?_⟩
    change y-proj (rawPlace p a).2-proj (carryNext (q.2-p.2) (edgeDigit b) (edgeDigit a)) ∈ tile (edgeTarget b)
    rw [← rawPlace_difference,proj_sub]
    have he : y-proj (rawPlace p a).2-(proj (rawPlace q b).2-proj (rawPlace p a).2)=y-proj (rawPlace q b).2 := by abel
    rw [he]
    exact hy.2 _ hv
  have hc : (rawPlace q b).2-(rawPlace p a).2 ∈ binaryCarries := by
    rw [rawPlace_difference]
    exact pair_child_carry_mem s a b (hL p hp q hq) ⟨_,hchild⟩
  exact ⟨hc,actual_pair_rank hy hu hv hc⟩

def translated (b : Z4) (L : Family) : Family := L.map (fun p => (p.1,b+p.2))
def SamePlacements (L T : Family) : Prop := L.toFinset=T.toFinset
instance (L T : Family) : Decidable (SamePlacements L T) := by unfold SamePlacements; infer_instance

theorem realize_same {L T : Family} (h : SamePlacements L T) : realize L=realize T := by
  have hh : ∀ p : Placement,p ∈ L ↔ p ∈ T := by
    intro p
    change L.toFinset=T.toFinset at h
    simpa only [List.mem_toFinset] using Iff.of_eq (congrArg (fun S : Finset Placement => p ∈ S) h)
  ext x
  simp only [realize,Set.mem_ofPred_eq,hh]

theorem realize_translated (b : Z4) (L : Family) :
    realize (translated b L)=vectorTranslate (proj b) '' realize L := by
  ext x
  constructor
  · intro hx
    refine ⟨x-proj b,⟨stable_difference hx.1 (total_P _),?_⟩,?_⟩
    · intro p hp
      have hm := hx.2 (p.1,b+p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
      change x-proj (b+p.2) ∈ tile p.1 at hm
      rw [proj_add] at hm
      have he : x-proj b-proj p.2=x-(proj b+proj p.2) := by abel
      rwa [he]
    · change proj b+(x-proj b)=x
      abel
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_,?_⟩
    · change total (proj b+y)=0
      rw [total_add,proj,total_P,hy.1,add_zero]
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      change proj b+y-proj (b+q.2) ∈ tile q.1
      rw [proj_add]
      have he : proj b+y-(proj b+proj q.2)=y-proj q.2 := by abel
      rw [he]
      exact hy.2 q hq

theorem normalize_child {L T : Family} (b : Z4)
    (h : SamePlacements L (translated b T)) :
    H '' realize L=branchAffine (integerM b) '' realize T := by
  rw [realize_same h,realize_translated,image_image]
  congr 1
  funext x
  change H (proj b+x)=proj (integerM b)+H x
  rw [H_add,proj_integerM]

theorem realize_compact (L : Family) (hn : L ≠ []) : IsCompact (realize L) := by
  cases L with
  | nil => exact (hn rfl).elim
  | cons p L =>
    have hfull : IsClosed (realize (p::L)) := by
      unfold realize
      apply stablePlane_isClosed.inter
      have he : {x : R4 | ∀ q ∈ p::L,x-proj q.2 ∈ tile q.1}=
          ⋂ q : {q : Placement // q ∈ p::L},{x : R4 | x-proj q.val.2 ∈ tile q.val.1} := by ext x; simp
      change IsClosed {x : R4 | ∀ q ∈ p::L,x-proj q.2 ∈ tile q.1}
      rw [he]
      exact isClosed_iInter (fun q => (tile_compact q.val.1).isClosed.preimage (continuous_id.sub continuous_const))
    have hc : IsCompact ((fun y : R4 => proj p.2+y) '' tile p.1) :=
      (tile_compact p.1).image (continuous_const.add continuous_id)
    apply hc.of_isClosed_subset hfull
    intro x hx
    exact ⟨x-proj p.2,hx.2 p (by simp),by abel⟩

end RauzyN4.Coloured.Common
