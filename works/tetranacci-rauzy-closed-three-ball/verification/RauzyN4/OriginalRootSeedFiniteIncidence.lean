import RauzyN4.OriginalRootSeedDeletedHitRelation

/-! Both finite relation sides are now tied to the original seed geometry:
positive avoiding coface masks and surviving EXACT hit masks. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.SeedHit
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.Cofaces.ExactStrata.Seed
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 20000000

def positiveSeedMasks (r : Fin 12) : List ℕ := (rootClassifier r).good.map (fun g => g.1)

def liftMask (r : Fin 12) (m : ℕ) : Finset (RootCovers.Member r 0) := by
  classical
  exact Finset.univ.filter (fun c => c.val ∈ select (rootCover r).members m)

theorem mem_liftMask (r : Fin 12) (m : ℕ) (c : RootCovers.Member r 0) :
    c ∈ liftMask r m ↔ c.val ∈ select (rootCover r).members m := by
  classical
  simp [liftMask]

theorem liftMask_image (r : Fin 12) (m : ℕ) :
    (liftMask r m).image Subtype.val = maskCells r m := by
  ext c
  constructor
  · intro hc
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hc
    exact List.mem_toFinset.mpr ((mem_liftMask r m d).mp hd)
  · intro hc
    have hc' : c ∈ select (rootCover r).members m := List.mem_toFinset.mp hc
    exact Finset.mem_image.mpr ⟨⟨c,select_subset _ _ c hc'⟩,
      (mem_liftMask r m _).mpr hc',rfl⟩

theorem positive_masks_nonempty_selection (r : Fin 12) (m : ℕ)
    (hm : m ∈ positiveSeedMasks r) : select (rootCover r).members m ≠ [] := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
  intro hnil
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ g.2.1.value.nonempty
  have hm := (Faces.same_mem ((rootClassifier r).good_correct g hg)
    (c.1,g.2.2+c.2)).mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)
  rw [hnil] at hm
  exact List.not_mem_nil hm

theorem seed_label_mask_classification (r : Fin 12)
    (m : Fin (2^(rootCover r).members.length)) :
    (∃ B : RootCovers.Label r 0, labelCells B = maskCells r m.val) ↔
      m.val ∈ positiveSeedMasks r := by
  constructor
  · rintro ⟨B,hB⟩
    have hn : select (rootCover r).members m.val ≠ [] := by
      intro he
      have hz : B.val.image Subtype.val = ∅ := by simpa [labelCells,maskCells,he] using hB
      have hh := B.property.1.image Subtype.val
      rw [hz] at hh
      exact Finset.not_nonempty_empty hh
    have hp : (joint (select (rootCover r).members m.val)).Nonempty := by
      obtain ⟨y,hy⟩ := B.property.2
      refine ⟨y.val,originalTile_subset_plane y.property.1,?_⟩
      intro c hc
      have hc' : c ∈ B.val.image Subtype.val := by
        change c ∈ labelCells B
        rw [hB]
        exact List.mem_toFinset.mpr hc
      obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hc'
      have hm := hy d hd
      simpa [RootCovers.piece,he] using hm
    have hm0 : m.val ≠ 0 := by intro he; exact hn (he ▸ select_zero _)
    obtain ⟨g,hg,he,_⟩ := (rootClassifier r).mask_classified m.isLt hm0 hp
    exact List.mem_map.mpr ⟨g,hg,he⟩
  · intro hm
    obtain ⟨g,hg,he⟩ := List.mem_map.mp hm
    have hp : (joint (select (rootCover r).members m.val)).Nonempty := by
      rw [← he]; exact (rootClassifier r).positive_nonempty g hg
    have hn := positive_masks_nonempty_selection r m.val (List.mem_map.mpr ⟨g,hg,he⟩)
    obtain ⟨y,hy⟩ := hp
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ hn
    have hyr : y ∈ rootContact r := by
      rw [(rootCover r).original_cover]
      exact mem_iUnion₂.mpr ⟨c,select_subset _ _ c hc,hy.2 c hc⟩
    have hl : (liftMask r m.val).Nonempty :=
      ⟨⟨c,select_subset _ _ c hc⟩,(mem_liftMask r m.val _).mpr hc⟩
    let B : RootCovers.Label r 0 := ⟨liftMask r m.val,hl,⟨y,hyr⟩,fun d hd => by
      simpa [RootCovers.piece] using hy.2 d.val ((mem_liftMask r m.val d).mp hd)⟩
    exact ⟨B,liftMask_image r m.val⟩

def avoidingSeedMask (r : Fin 12) (p b : ℕ) : Bool :=
  decide (b ∈ positiveSeedMasks r ∧ Disjoint (maskCells r b) (maskCells r p))

theorem seed_avoiding_label_classification (r : Fin 12) (x : rootContact r)
    (p : ℕ) (hp : seedHitCells r x = maskCells r p)
    (b : Fin (2^(rootCover r).members.length)) :
    (∃ B : AvoidingLabel r x 0, labelCells B.val = maskCells r b.val) ↔
      avoidingSeedMask r p b.val = true := by
  rw [avoidingSeedMask,decide_eq_true_eq]
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨(seed_label_mask_classification r b).mp ⟨B.val,hB⟩,?_⟩
    simpa only [hB,hp] using (label_avoidance_cells r x B.val).mp B.property
  · rintro ⟨hb,hd⟩
    obtain ⟨B,hB⟩ := (seed_label_mask_classification r b).mpr hb
    refine ⟨⟨B,(label_avoidance_cells r x B).mpr ?_⟩,hB⟩
    rwa [hB,hp]

end RauzyN4.PunctureGeometry.SeedHit
