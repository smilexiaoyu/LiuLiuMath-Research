import RauzyN4.OriginalRootSeedStrata

/-! Complete initial-scale exact-hit classification for the unchanged twelve
rootContact spaces. The finite mask is identified with the image of the actual
rootHitSet, not with a positive coface or with a selected address. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.SeedHit
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.Cofaces.ExactStrata.Seed
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 20000000

def seedHitCells (r : Fin 12) (y : rootContact r) : Finset Cell :=
  (rootHitSet r 0 y).image Subtype.val

theorem mem_seedHitCells (r : Fin 12) (y : rootContact r) (c : Cell) :
    c ∈ seedHitCells r y ↔ c ∈ (rootCover r).members ∧ y.val ∈ placed c := by
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    have hx := (mem_rootHitSet_iff r 0 y d).mp hd
    exact ⟨d.property,by simpa [RootCovers.piece] using hx⟩
  · rintro ⟨hc,hx⟩
    refine Finset.mem_image.mpr ⟨⟨c,hc⟩,?_,rfl⟩
    apply (mem_rootHitSet_iff r 0 y ⟨c,hc⟩).mpr
    simpa [RootCovers.piece] using hx

theorem seedHitCells_nonempty (r : Fin 12) (y : rootContact r) :
    (seedHitCells r y).Nonempty :=
  (rootHitSet_nonempty r 0 y).image _

def seedStratum (r : Fin 12) (m : ℕ) : Set (rootContact r) :=
  {y | seedHitCells r y = (select (rootCover r).members m).toFinset}

theorem seedStratum_iff_exact (r : Fin 12) (m : ℕ)
    (hne : select (rootCover r).members m ≠ []) :
    (seedStratum r m).Nonempty ↔
      (exactStratum (rootCover r).members (select (rootCover r).members m)).Nonempty := by
  let L := (rootCover r).members
  let A := select L m
  constructor
  · rintro ⟨y,hy⟩
    have he : seedHitCells r y = A.toFinset := hy
    refine ⟨y.val,⟨originalTile_subset_plane y.property.1,?_⟩,?_⟩
    · intro c hc
      have hc' : c ∈ seedHitCells r y := by rw [he]; exact List.mem_toFinset.mpr hc
      exact ((mem_seedHitCells r y c).mp hc').2
    · intro c hc hcy
      have hc' := (mem_seedHitCells r y c).mpr ⟨hc,hcy⟩
      rw [he] at hc'
      exact List.mem_toFinset.mp hc'
  · rintro ⟨y,hy⟩
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil A hne
    have hyroot : y ∈ rootContact r := by
      rw [(rootCover r).original_cover]
      exact mem_iUnion₂.mpr ⟨c,select_subset L m c hc,hy.1.2 c hc⟩
    refine ⟨⟨y,hyroot⟩,?_⟩
    apply Finset.ext
    intro d
    rw [mem_seedHitCells,List.mem_toFinset]
    exact ⟨fun hd => hy.2 d hd.1 hd.2,
      fun hd => ⟨select_subset L m d hd,hy.1.2 d hd⟩⟩

theorem seedStratum_empty_selection (r : Fin 12) (m : ℕ)
    (he : select (rootCover r).members m = []) : seedStratum r m = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have h : seedHitCells r y = ∅ := by simpa only [seedStratum,Set.mem_setOf_eq,he,List.toFinset_nil] using hy
  have hn := seedHitCells_nonempty r y
  rw [h] at hn
  exact Finset.not_nonempty_empty hn

theorem proper_seed_hit_classification (r : Fin 12) (m : Fin 32)
    (hm : m.val < 2^(rootCover r).members.length)
    (hp : 2 ≤ (select (rootCover r).members m.val).length) :
    (seedStratum r m.val).Nonempty ↔ m.val ∈ properExactMasks r := by
  have hn : select (rootCover r).members m.val ≠ [] := by
    intro he; rw [he] at hp; simp at hp
  rw [seedStratum_iff_exact r m.val hn]
  exact ((properPlan r).sound_complete _ m.val hm hp).trans (masks_binding r m)

theorem exactMasks_split : ∀ (r : Fin 12) (m : Fin 32),
    m.val < 2^(rootCover r).members.length → (m.val ∈ exactMasks r ↔
      (select (rootCover r).members m.val).length = 1 ∨
      (2 ≤ (select (rootCover r).members m.val).length ∧ m.val ∈ properExactMasks r)) := by
  decide +kernel

theorem seed_exact_hit_classification (r : Fin 12)
    (m : Fin (2^(rootCover r).members.length)) :
    (seedStratum r m.val).Nonempty ↔ m.val ∈ exactMasks r := by
  have hb : m.val < 32 := by
    have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ (2:ℕ)) (seed_length_bound r)
    exact lt_of_lt_of_le m.isLt hp
  let k : Fin 32 := ⟨m.val,hb⟩
  have hs : m.val ∈ exactMasks r ↔
      (select (rootCover r).members m.val).length = 1 ∨
      (2 ≤ (select (rootCover r).members m.val).length ∧ m.val ∈ properExactMasks r) :=
    exactMasks_split r k m.isLt
  rw [hs]
  by_cases h1 : (select (rootCover r).members m.val).length = 1
  · apply iff_of_true _ (Or.inl h1)
    obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp h1
    have hmem : c ∈ (rootCover r).members :=
      select_subset _ _ c (by rw [hc]; simp)
    have hn : select (rootCover r).members m.val ≠ [] := by rw [hc]; simp
    rw [seedStratum_iff_exact r m.val hn,hc]
    exact all_seed_singletons_exact r c hmem
  · by_cases h2 : 2 ≤ (select (rootCover r).members m.val).length
    · simpa only [h1,h2,false_or,true_and] using proper_seed_hit_classification r k m.isLt h2
    · have h0 : (select (rootCover r).members m.val).length = 0 := by omega
      rw [seedStratum_empty_selection r m.val (List.length_eq_zero_iff.mp h0)]
      simp only [Set.not_nonempty_empty,h1,h2,false_or,false_and]

/-- The initial stage now has an effective list of precisely all complete
hit sets; this is not a claim about every deeper stage or H1 stabilization. -/
theorem seed_complete_hit_sets (r : Fin 12) :
    {S : Finset Cell | ∃ y : rootContact r, seedHitCells r y = S} =
      {S | ∃ m ∈ exactMasks r, (select (rootCover r).members m).toFinset = S} := by
  ext S
  constructor
  · rintro ⟨y,rfl⟩
    let A := (seedHitCells r y).toList
    let m := encode (rootCover r).members A
    have hsub : ∀ c ∈ A, c ∈ (rootCover r).members := by
      intro c hc
      exact ((mem_seedHitCells r y c).mp (Finset.mem_toList.mp hc)).1
    have he : (select (rootCover r).members m).toFinset = seedHitCells r y := by
      have h := select_encode_same (rootCover r).members A hsub
      simpa only [sameCells,A,m,Finset.toList_toFinset] using h.symm
    refine ⟨m,?_,he⟩
    exact (seed_exact_hit_classification r ⟨m,encode_bound _ _⟩).mp ⟨y,he.symm⟩
  · rintro ⟨m,hm,he⟩
    have hbound : m < 2^(rootCover r).members.length := by
      have h : ∀ (r : Fin 12) (m : ℕ), m ∈ exactMasks r → m < 2^(rootCover r).members.length := by
        intro r m hm
        fin_cases r <;> simp [exactMasks,rootCover,root_cover_00,root_cover_01,
          root_cover_02,root_cover_03,root_cover_04,root_cover_05,root_cover_06,
          root_cover_07,root_cover_08,root_cover_09,root_cover_10,root_cover_11] at hm ⊢ <;> omega
      exact h r m hm
    obtain ⟨y,hy⟩ := (seed_exact_hit_classification r ⟨m,hbound⟩).mpr hm
    exact ⟨y,hy.trans he⟩

end RauzyN4.PunctureGeometry.SeedHit
