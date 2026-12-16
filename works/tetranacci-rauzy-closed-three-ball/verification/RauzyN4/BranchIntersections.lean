import RauzyN4.CommonPointFiniteSets

/-! Exact intersections of original synchronous children. The same inverse
image is used for every member, and one normalization is applied to the
whole union of placements. Individual pair witnesses are never merged. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common
set_option maxHeartbeats 3000000

theorem realize_append (L T : Family) : realize (L++T)=realize L ∩ realize T := by
  ext x
  simp only [realize,mem_ofPred_eq,List.mem_append,mem_inter_iff]
  aesop

/-- A family whose every occurrence comes from a child of the same source
has the original pairwise carry bound whenever it has a common point. -/
theorem actual_descendant_viable {L T : Family} (hL : PairwiseCarries L)
    (hsource : ∀ q ∈ T,∃ p ∈ L,∃ e ∈ sourceEdges p.1,rawPlace p e=q)
    {y : R4} (hy : y ∈ realize T) : Viable T := by
  intro u hu v hv
  obtain ⟨p,hp,a,ha,he⟩ := hsource u hu
  obtain ⟨q,hq,b,hb,hf⟩ := hsource v hv
  subst u
  subst v
  let s : PairState := (p.1,q.2-p.2,q.1)
  have hchild : y-proj (rawPlace p a).2 ∈ pairSet (pairChild s a b) := by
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

theorem H_image_inter (L T : Family) : H '' realize L ∩ H '' realize T=H '' realize (L++T) := by
  rw [realize_append]
  ext x
  constructor
  · rintro ⟨⟨y,hy,hxy⟩,⟨z,hz,hxz⟩⟩
    have he : y=z := H_injective_on_plane hy.1 hz.1 (hxy.trans hxz.symm)
    exact ⟨y,⟨hy,he ▸ hz⟩,hxy⟩
  · rintro ⟨y,⟨hy,hz⟩,hxy⟩
    exact ⟨⟨y,hy,hxy⟩,⟨y,hz,hxy⟩⟩

theorem branch_image_as_raw (e : Data.RowId) :
    stepMap e '' contact (Data.rowTarget e)=H '' realize (Data.rowRaw e) :=
  (normalize_child _ (Data.row_normalization e)).symm

theorem branch_intersection (e f : Data.RowId) :
    (stepMap e '' contact (Data.rowTarget e)) ∩ (stepMap f '' contact (Data.rowTarget f))=
      H '' realize (Data.rowRaw e++Data.rowRaw f) := by
  rw [branch_image_as_raw,branch_image_as_raw,H_image_inter]

theorem branch_union_viable {s : Data.StateId} {e f : Data.RowId}
    (he : e ∈ Data.outgoing s) (hf : f ∈ Data.outgoing s)
    (hN : (realize (Data.rowRaw e++Data.rowRaw f)).Nonempty) :
    Viable (Data.rowRaw e++Data.rowRaw f) := by
  obtain ⟨x,hx⟩ := hN
  apply actual_descendant_viable (Data.config_carries s) _ hx
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · exact children_origin (Data.outgoing_child s e he) hq
  · exact children_origin (Data.outgoing_child s f hf) hq

theorem branch_intersection_empty_of_not_viable {s : Data.StateId} {e f : Data.RowId}
    (he : e ∈ Data.outgoing s) (hf : f ∈ Data.outgoing s)
    (h : ¬Viable (Data.rowRaw e++Data.rowRaw f)) :
    (stepMap e '' contact (Data.rowTarget e)) ∩ (stepMap f '' contact (Data.rowTarget f))=∅ := by
  rw [branch_intersection]
  have hzero : realize (Data.rowRaw e++Data.rowRaw f)=∅ :=
    not_nonempty_iff_eq_empty.mp (fun hn => h (branch_union_viable he hf hn))
  rw [hzero,image_empty]

theorem branch_intersection_normalized (e f : Data.RowId) (t : Data.StateId) (b : Z4)
    (h : SamePlacements (Data.rowRaw e++Data.rowRaw f) (translated b (Data.config t))) :
    (stepMap e '' contact (Data.rowTarget e)) ∩ (stepMap f '' contact (Data.rowTarget f))=
      branchAffine (integerM b) '' contact t := by
  rw [branch_intersection,normalize_child b h]
  rfl

end RauzyN4.Coloured.Common
