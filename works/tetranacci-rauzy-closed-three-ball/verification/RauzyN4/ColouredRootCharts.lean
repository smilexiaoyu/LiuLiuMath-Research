import RauzyN4.ColouredSingletons

/-! Complete coloured charts on the actual twelve original root contacts. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Kernel
set_option maxHeartbeats 4000000

def rootChart (r : Fin 12) (i j : Colour) : Set R4 := pairSet (i,rootAt r,j)

theorem rootChart_state (r : Fin 12) (i j : Colour) :
    rootChart r i j=pairSet (state (rootPairId r i j)) := by
  rw [rootPairId_spec]
  rfl

theorem rootContact_shifted (r : Fin 12) :
    rootContact r=originalTile ∩ shiftedSet (rootAt r) := by
  have hA := (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem r))).1
  rw [shiftedSet_of_A3 hA]
  rfl

theorem rootChart_subset (r : Fin 12) (i j : Colour) : rootChart r i j ⊆ rootContact r := by
  intro x hx
  rw [rootContact_shifted]
  exact ⟨tile_subset i hx.1,tile_subset j hx.2⟩

theorem root_sixteen_charts (r : Fin 12) :
    rootContact r=⋃ i : Colour,⋃ j : Colour,rootChart r i j := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [rootContact_shifted] at hx
    have ha : x ∈ ⋃ i : Colour,tile i := by rw [tiles_cover]; exact hx.1
    have hb : x-proj (rootAt r) ∈ ⋃ i : Colour,tile i := by rw [tiles_cover]; exact hx.2
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact mem_iUnion₂.mpr ⟨i,j,hi,hj⟩
  · intro x hx
    obtain ⟨i,j,hy⟩ := mem_iUnion₂.mp hx
    exact rootChart_subset r i j hy

theorem rootChart_nonempty_iff (r : Fin 12) (i j : Colour) :
    (rootChart r i j).Nonempty ↔ rank (rootPairId r i j)=0 := by
  rw [rootChart_state]
  exact pair_nonempty_iff_rank_zero _

theorem rootChart_empty_iff (r : Fin 12) (i j : Colour) :
    rootChart r i j=∅ ↔ 0<rank (rootPairId r i j) := by
  rw [← not_nonempty_iff_eq_empty,rootChart_nonempty_iff,Nat.pos_iff_ne_zero]

theorem root_singleton_absorbed (r : Fin 12) (i j : Colour)
    (hs : IsSingletonState (rootPairId r i j)) :
    ∃ a b : Colour,(r,a,b) ∈ retainedRootCharts ∧ rootChart r i j ⊆ rootChart r a b := by
  obtain ⟨a,b,hab,hw,hn⟩ := root_absorption_check r i j hs
  refine ⟨a,b,hab,?_⟩
  rw [rootChart_state,pair_singleton_of_state hs]
  apply singleton_subset_iff.mpr
  have hm := witnessPoint_mem (absorptionWitness r i j)
  rw [hw,← rootChart_state] at hm
  have hp : witnessPoint (absorptionWitness r i j)=
      singletonPoint (singletonIndex (rootPairId r i j)) := congrArg rationalPoint hn
  rwa [hp] at hm

/-- Every infinite tail and all ten single-point exits are retained. -/
theorem original_roots_retained_coloured_cover (r : Fin 12) :
    rootContact r=⋃ i : Colour,⋃ j : Colour,
      ⋃ (_ : (r,i,j) ∈ retainedRootCharts),rootChart r i j := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [root_sixteen_charts] at hx
    obtain ⟨i,j,hx⟩ := mem_iUnion₂.mp hx
    have hr := (rootChart_nonempty_iff r i j).mp ⟨x,hx⟩
    by_cases hs : IsSingletonState (rootPairId r i j)
    · obtain ⟨a,b,hab,hsub⟩ := root_singleton_absorbed r i j hs
      exact mem_iUnion.mpr ⟨a,mem_iUnion₂.mpr ⟨b,hab,hsub hx⟩⟩
    · have hab : (r,i,j) ∈ retainedRootCharts := by
        simp only [retainedRootCharts,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨hr,hs⟩
      exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨j,hab,hx⟩⟩
  · intro x hx
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
    obtain ⟨j,_,hx⟩ := mem_iUnion₂.mp hxi
    exact rootChart_subset r i j hx

instance (r : Fin 12) (i j : Colour) : Decidable (rootChart r i j).Nonempty :=
  decidable_of_iff (rank (rootPairId r i j)=0) (rootChart_nonempty_iff r i j).symm

theorem actual_nonempty_root_chart_count :
    (Finset.univ.filter (fun p : Fin 12 × Colour × Colour =>
      (rootChart p.1 p.2.1 p.2.2).Nonempty)).card=46 := by
  classical
  simp_rw [rootChart_nonempty_iff]
  exact nonemptyRootCharts_count

end RauzyN4.Coloured.Kernel
