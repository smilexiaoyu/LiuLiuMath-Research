import RauzyN4.ParentContinuumGeometry
import RauzyN4.HGraphLocalPaths

/-! The thirty-eight complete original coloured parent contacts are compact
locally path connected continua. Their exact finite recursion is proved
before connectedness; no disk or loop-filling assumption is used. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.Parents
open Data FiniteData OccurrenceData ParentData
set_option maxHeartbeats 4000000

theorem K_subset_tile (p : ParentId) : K p ⊆ originalTile := by
  intro x hx
  obtain ⟨c,hc⟩ := origin_exists p
  have hm := hx.2 (c,0) hc
  simpa only [proj_zero,sub_zero] using tile_subset c hm

def connectedSystem : HConnected.Data ParentId where
  K := K
  compact := K_compact
  nonempty := K_nonempty
  plane := K_plane
  bound s x hx y hy := tile_difference_norm (K_subset_tile s hx) (K_subset_tile s hy)
  target := childParent
  label := label
  equation := K_equation
  previous := previous
  previous_lt s k := ((child_checks s).2 k).1
  joins := pieces_join

theorem original_parents_connected (p : ParentId) : IsConnected (K p) :=
  HConnected.K_connected connectedSystem p

theorem original_parents_pathConnected (p : ParentId) : IsPathConnected (K p) :=
  HConnected.K_pathConnected connectedSystem p

theorem original_parents_locallyPathConnected (p : ParentId) : LocallyPathConnectedSpace (K p) :=
  HConnected.K_locallyPathConnectedSpace connectedSystem p

/-- All points, not just selected coding endpoints, have uniform small paths
which remain in the same complete original coloured parent. -/
theorem original_parents_uniform_small_paths (p : ParentId) :
    ∀ ε>0,∃ δ>0,∀ x ∈ K p,∀ y ∈ K p,dist x y<δ →
      ∃ q : Path x y,∀ t,q t ∈ K p ∧ dist (q t) x<ε :=
  HConnected.K_uniform_small_paths connectedSystem p

/-- The full assertion is still LC0. It does not imply LC1 or an ANR. -/
theorem all_thirty_eight_original_parent_continua : ∀ p : ParentId,
    IsCompact (contact (parentId p)) ∧ IsPathConnected (contact (parentId p)) ∧
    LocallyPathConnectedSpace (contact (parentId p)) :=
  fun p => ⟨K_compact p,original_parents_pathConnected p,original_parents_locallyPathConnected p⟩

/-- Each full parent contains a proved nondegenerate original arc. -/
theorem original_parents_nontrivial (p : ParentId) : (K p).Nontrivial := by
  obtain ⟨o,ho⟩ := every_parent_has_an_arc p
  have hm (k : Fin 2) : Occurrences.endpoint o k ∈ K p := by
    have hx := (Occurrences.actualHomeomorph o (VariableZipper.endParam k)).property
    have he := Occurrences.actualHomeomorph_endpoint o k
    rw [he] at hx
    have hy := Occurrences.actual_subset_parent o hx
    rwa [ho] at hy
  exact ⟨Occurrences.endpoint o 0,hm 0,Occurrences.endpoint o 1,hm 1,Occurrences.endpoint_distinct o⟩

end RauzyN4.Coloured.Common.Parents
