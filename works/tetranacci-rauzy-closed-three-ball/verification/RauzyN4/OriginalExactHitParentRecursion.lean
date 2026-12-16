import RauzyN4.OriginalRootSeedIntegralH1Classification

/-! Exact one-step recursion of complete hit families, not positive-subset
recursion. Every parent origin is retained; a fine point sees no child of a
non-hit parent. This is an all-scale original-set statement and assumes no
homology value, disk recognition, or finite-germ classification. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata.Renormalization
open Faces
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- Complete membership in the supplied finite family, with all exclusions. -/
def hitFamily (L : Cells) (x : R4) : Cells := by
  classical
  exact L.filter (fun c => decide (x ∈ placed c))

@[simp] theorem mem_hitFamily (L : Cells) (x : R4) (c : Cell) :
    c ∈ hitFamily L x ↔ c ∈ L ∧ x ∈ placed c := by
  classical
  simp only [hitFamily,List.mem_filter,decide_eq_true_eq]

theorem hitFamily_subset (L : Cells) (x : R4) :
    ∀ c ∈ hitFamily L x, c ∈ L := fun c hc => ((mem_hitFamily L x c).mp hc).1

theorem point_in_hit_joint (L : Cells) (x : R4) (hx : x ∈ stablePlane) :
    x ∈ joint (hitFamily L x) :=
  ⟨hx,fun c hc => ((mem_hitFamily L x c).mp hc).2⟩

theorem exactStratum_iff_complete_hits (L A : Cells)
    (hA : ∀ c ∈ A, c ∈ L) (x : R4) :
    x ∈ exactStratum L A ↔ x ∈ stablePlane ∧ sameCells (hitFamily L x) A := by
  constructor
  · intro hx
    refine ⟨hx.1.1,Finset.ext (fun c => ?_)⟩
    simp only [List.mem_toFinset,mem_hitFamily]
    exact ⟨fun h => hx.2 c h.1 h.2,fun hc => ⟨hA c hc,hx.1.2 c hc⟩⟩
  · rintro ⟨hx,he⟩
    refine ⟨⟨hx,fun c hc => ?_⟩,fun c hc hxc => ?_⟩
    · exact ((mem_hitFamily L x c).mp ((same_mem he c).mpr hc)).2
    · exact (same_mem he c).mp ((mem_hitFamily L x c).mpr ⟨hc,hxc⟩)

theorem child_point_in_parent (c : Cell) (j : Fin 5) {y : R4}
    (hy : y ∈ placed (child c j)) : H y ∈ placed c := by
  rw [placed_children]
  exact mem_iUnion.mpr ⟨j,y,hy,rfl⟩

/-- Every hit parent has at least one hit child of the SAME inverse point. -/
theorem parent_hit_iff_child_hit (c : Cell) (y : R4) (hy : y ∈ stablePlane) :
    H y ∈ placed c ↔ ∃ j : Fin 5, y ∈ placed (child c j) := by
  constructor
  · intro hx
    rw [placed_children] at hx
    obtain ⟨j,z,hz,he⟩ := mem_iUnion.mp hx
    have hzy : z = y := H_injective_on_plane (placed_plane _ hz) hy he
    exact ⟨j,hzy ▸ hz⟩
  · rintro ⟨j,hj⟩
    exact child_point_in_parent c j hj

/-- ALL origins of the fine exact-hit family recover the coarse exact hits. -/
theorem parentFamily_complete_hits (L : Cells) (y : R4) (hy : y ∈ stablePlane) :
    sameCells (parentFamily L (hitFamily (children L) y)) (hitFamily L (H y)) := by
  apply Finset.ext
  intro c
  simp only [List.mem_toFinset,parentFamily,List.mem_filter,decide_eq_true_eq,mem_hitFamily]
  constructor
  · rintro ⟨hc,j,hj,hyp⟩
    exact ⟨hc,child_point_in_parent c j hyp⟩
  · rintro ⟨hc,hyp⟩
    obtain ⟨j,hj⟩ := (parent_hit_iff_child_hit c y hy).mp hyp
    exact ⟨hc,j,(mem_children L _).mpr ⟨c,hc,j,rfl⟩,hj⟩

/-- The entire next hit family is local to the children of the current hits.
No outside parent can supply an omitted fine hit. -/
theorem child_hits_localize (L : Cells) (y : R4) :
    sameCells (hitFamily (children L) y)
      (hitFamily (children (hitFamily L (H y))) y) := by
  apply Finset.ext
  intro d
  simp only [List.mem_toFinset,mem_hitFamily]
  constructor
  · rintro ⟨hd,hy⟩
    obtain ⟨c,hc,j,rfl⟩ := (mem_children L d).mp hd
    exact ⟨(mem_children _ _).mpr ⟨c,(mem_hitFamily _ _ _).mpr
      ⟨hc,child_point_in_parent c j hy⟩,j,rfl⟩,hy⟩
  · rintro ⟨hd,hy⟩
    obtain ⟨c,hc,j,rfl⟩ := (mem_children _ _).mp hd
    exact ⟨(mem_children _ _).mpr ⟨c,((mem_hitFamily _ _ _).mp hc).1,j,rfl⟩,hy⟩


theorem hitFamily_same {L M : Cells} (h : sameCells L M) (y : R4) :
    sameCells (hitFamily L y) (hitFamily M y) := by
  apply Finset.ext
  intro c
  simp only [List.mem_toFinset,mem_hitFamily,same_mem h]

theorem parentFamily_same_right (L : Cells) {A B : Cells} (h : sameCells A B) :
    sameCells (parentFamily L A) (parentFamily L B) := by
  apply Finset.ext
  intro c
  simp only [List.mem_toFinset,parentFamily,List.mem_filter,decide_eq_true_eq,same_mem h]

theorem hitFamily_full_of_joint (L : Cells) {y : R4} (hy : y ∈ joint L) :
    sameCells (hitFamily L y) L := by
  apply Finset.ext
  intro c
  simp only [List.mem_toFinset,mem_hitFamily]
  exact ⟨And.left,fun hc => ⟨hc,hy.2 c hc⟩⟩

/-- Exact offspring relative to the hit parents are also exact in the whole
next level, provided the coarse point is in the specified COMPLETE stratum. -/
theorem exact_child_localization (L P A : Cells) (hP : ∀ c ∈ P, c ∈ L)
    (hA : ∀ c ∈ A, c ∈ children P) (y : R4)
    (hy : H y ∈ exactStratum L P) :
    y ∈ exactStratum (children L) A ↔ y ∈ exactStratum (children P) A := by
  constructor
  · intro h
    refine ⟨h.1,fun d hd hyd => ?_⟩
    obtain ⟨c,hc,j,rfl⟩ := (mem_children P d).mp hd
    exact h.2 _ ((mem_children L _).mpr ⟨c,hP c hc,j,rfl⟩) hyd
  · intro h
    refine ⟨h.1,fun d hd hyd => ?_⟩
    obtain ⟨c,hc,j,rfl⟩ := (mem_children L d).mp hd
    have hcP := hy.2 c hc (child_point_in_parent c j hyd)
    exact h.2 _ ((mem_children P _).mpr ⟨c,hcP,j,rfl⟩) hyd

/-- A complete child stratum above a joint must meet EVERY parent origin. -/
theorem exact_children_full_origins (L A : Cells) (hA : ∀ c ∈ A, c ∈ children L)
    (y : R4) (hy : y ∈ exactStratum (children L) A)
    (hp : H y ∈ joint L) : sameCells (parentFamily L A) L := by
  have he := ((exactStratum_iff_complete_hits (children L) A hA y).mp hy).2
  exact (parentFamily_same_right L he).symm.trans
    ((parentFamily_complete_hits L y hy.1.1).trans (hitFamily_full_of_joint L hp))

end RauzyN4.Coloured.Common.Cofaces.ExactStrata.Renormalization
