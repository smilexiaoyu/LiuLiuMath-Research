import RauzyN4.LatticeDetours

/-! Nonseparation of the twelve original root contacts in the stable plane. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

theorem rootFree_anchor_path (r : Fin 12) {x : stablePlane} (hx : x ∈ rootFree r) :
    JoinedIn (rootFree r) planeZero x := by
  obtain ⟨q,hq,hxq⟩ := original_lattice_cover x x.property
  exact (rootFree_all_lattice_points r hq).trans
    (rootFree_join_to_latticePoint r hq hxq hx).symm

theorem rootFree_isPathConnected (r : Fin 12) : IsPathConnected (rootFree r) := by
  refine ⟨planeZero,?_,fun _ hx => rootFree_anchor_path r hx⟩
  simpa only [planeLatticePoint_zero] using latticePoint_in_rootFree r (by decide : IsA3 0)

theorem rootFree_eq_complement (r : Fin 12) :
    rootFree r=(Subtype.val ⁻¹' rootContact r : Set stablePlane)ᶜ := by
  ext x
  change ¬((x:R4) ∈ translatedTile 0 ∧ (x:R4) ∈ translatedTile (rootAt r)) ↔
    ¬((x:R4) ∈ originalTile ∧ (x:R4) ∈ translatedTile (rootAt r))
  rw [translatedTile_zero]

/-- Global nonseparation, not local complement simple connectedness. -/
theorem original_roots_nonseparating : ∀ r : Fin 12,
    IsPathConnected ((Subtype.val ⁻¹' rootContact r : Set stablePlane)ᶜ) := by
  intro r
  rw [← rootFree_eq_complement]
  exact rootFree_isPathConnected r

/-- Every point of the actual continuous path avoids the complete root. -/
theorem root_complement_paths (r : Fin 12) {x y : stablePlane}
    (hx : (x:R4) ∉ rootContact r) (hy : (y:R4) ∉ rootContact r) :
    ∃ p : Path x y,∀ t,(p t : R4) ∉ rootContact r :=
  (original_roots_nonseparating r).joinedIn x hx y hy

end RauzyN4
