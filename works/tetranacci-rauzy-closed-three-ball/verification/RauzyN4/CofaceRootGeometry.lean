import RauzyN4.CofaceRowReferences

/-! Exact initial coface cover of all twelve original roots. The entire old
retained-chart theorem is used, including its absorbed single-point exits. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.Faces
open Data OccurrenceData
set_option maxHeartbeats 4000000

def rootPair (r : Fin 12) (i j : Colour) : Family := [(i,0),(j,rootAt r)]

theorem rootChart_family (r : Fin 12) (i j : Colour) :
    Kernel.rootChart r i j=realize (rootPair r i j) := by
  ext x
  constructor
  · intro hx
    refine ⟨originalTile_subset_plane (tile_subset i hx.1),?_⟩
    intro p hp
    simp only [rootPair,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · simpa only [proj_zero,sub_zero] using hx.1
    · exact hx.2
  · intro hx
    have hi := hx.2 (i,0) (by simp [rootPair])
    have hj := hx.2 (j,rootAt r) (by simp [rootPair])
    exact ⟨by simpa only [proj_zero,sub_zero] using hi,hj⟩

theorem rootChart_placed {r : Fin 12} {i j : Colour} {c : Cell}
    (h : SamePlacements (rootPair r i j) (translated c.2 (config (parentId c.1)))) :
    Kernel.rootChart r i j=placed c := by
  rw [rootChart_family,realize_same h,realize_translated]
  rfl

structure RootCover (r : Fin 12) where
  members : Cells
  covers : ∀ i j : Colour,(r,i,j) ∈ Kernel.retainedRootCharts →
    ∃ c ∈ members,SamePlacements (rootPair r i j) (translated c.2 (config (parentId c.1)))
  no_extra : ∀ c ∈ members,∃ i j : Colour,(r,i,j) ∈ Kernel.retainedRootCharts ∧
    SamePlacements (rootPair r i j) (translated c.2 (config (parentId c.1)))

theorem RootCover.original_cover {r : Fin 12} (R : RootCover r) : rootContact r=carrier R.members := by
  rw [Kernel.original_roots_retained_coloured_cover]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    obtain ⟨j,hij,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨c,hc,he⟩ := R.covers i j hij
    rw [rootChart_placed he] at hx
    exact mem_iUnion₂.mpr ⟨c,hc,hx⟩
  · intro hx
    obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,j,hij,he⟩ := R.no_extra c hc
    rw [← rootChart_placed he] at hx
    exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨j,hij,hx⟩⟩

end RauzyN4.Coloured.Common.Cofaces.Faces
