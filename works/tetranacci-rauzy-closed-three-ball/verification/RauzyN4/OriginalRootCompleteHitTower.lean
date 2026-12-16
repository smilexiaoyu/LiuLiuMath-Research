import RauzyN4.OriginalExactHitParentRecursion

/-! The unique inverse-coordinate tower of every actual original root point.
Its full hit families, not selected address tracks, obey exact parent recovery
at every scale. All multiple addresses and periodic points are retained. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.CompleteHitTower
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.ExactStrata
open Coloured.Common.Cofaces.ExactStrata.Renormalization
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 8000000

 theorem inverse_point_exists (r : Fin 12) (n : ℕ) (x : rootContact r) :
    ∃ y ∈ carrier (level r n), (H^[n]) y = x.val := by
  exact Eq.mp (congrArg (fun A : Set R4 => x.val ∈ A)
    (original_root_all_level_cover r n)) x.property

def inversePoint (r : Fin 12) (n : ℕ) (x : rootContact r) : R4 :=
  Classical.choose (inverse_point_exists r n x)

theorem inversePoint_mem (r : Fin 12) (n : ℕ) (x : rootContact r) :
    inversePoint r n x ∈ carrier (level r n) :=
  (Classical.choose_spec (inverse_point_exists r n x)).1

theorem inversePoint_eq (r : Fin 12) (n : ℕ) (x : rootContact r) :
    (H^[n]) (inversePoint r n x) = x.val :=
  (Classical.choose_spec (inverse_point_exists r n x)).2

theorem inversePoint_plane (r : Fin 12) (n : ℕ) (x : rootContact r) :
    inversePoint r n x ∈ stablePlane := by
  obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp (inversePoint_mem r n x)
  exact placed_plane c hx

theorem inversePoint_succ (r : Fin 12) (n : ℕ) (x : rootContact r) :
    H (inversePoint r (n+1) x) = inversePoint r n x := by
  apply H_iterate_injective n (H_mem_plane _) (inversePoint_plane r n x)
  rw [← Function.iterate_succ_apply, inversePoint_eq, inversePoint_eq]

def hits (r : Fin 12) (n : ℕ) (x : rootContact r) : Cells :=
  hitFamily (level r n) (inversePoint r n x)

theorem hits_nonempty (r : Fin 12) (n : ℕ) (x : rootContact r) : hits r n x ≠ [] := by
  obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp (inversePoint_mem r n x)
  have hm : c ∈ hits r n x := (mem_hitFamily _ _ _).mpr ⟨hc,hx⟩
  intro he
  rw [he] at hm
  exact List.not_mem_nil hm

theorem hits_exact (r : Fin 12) (n : ℕ) (x : rootContact r) :
    inversePoint r n x ∈ exactStratum (level r n) (hits r n x) := by
  refine ⟨point_in_hit_joint _ _ (inversePoint_plane r n x),fun c hc hx => ?_⟩
  exact (mem_hitFamily _ _ _).mpr ⟨hc,hx⟩

theorem piece_iff_inverse_hit (r : Fin 12) (n : ℕ) (x : rootContact r)
    (c : RootCovers.Member r n) :
    x ∈ RootCovers.piece r n c ↔ c.val ∈ hits r n x := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hh := H_iterate_injective n (placed_plane _ hy) (inversePoint_plane r n x)
      (he.trans (inversePoint_eq r n x).symm)
    exact (mem_hitFamily _ _ _).mpr ⟨c.property,hh ▸ hy⟩
  · intro hc
    exact ⟨inversePoint r n x,((mem_hitFamily _ _ _).mp hc).2,inversePoint_eq r n x⟩

/-- Direct binding to the already audited actual full rootHitSet. -/
theorem hits_eq_original_hitSet (r : Fin 12) (n : ℕ) (x : rootContact r) :
    (hits r n x).toFinset = (rootHitSet r n x).image Subtype.val := by
  ext c
  simp only [List.mem_toFinset,Finset.mem_image]
  constructor
  · intro hc
    refine ⟨⟨c,(hitFamily_subset _ _ c hc)⟩,?_,rfl⟩
    simpa only [rootHitSet,Finset.mem_filter,Finset.mem_univ,true_and] using
      (piece_iff_inverse_hit r n x ⟨c,hitFamily_subset _ _ c hc⟩).mpr hc
  · rintro ⟨d,hd,rfl⟩
    apply (piece_iff_inverse_hit r n x d).mp
    simpa only [rootHitSet,Finset.mem_filter,Finset.mem_univ,true_and] using hd

theorem parent_recovers_complete_hits (r : Fin 12) (n : ℕ) (x : rootContact r) :
    sameCells (parentFamily (level r n) (hits r (n+1) x)) (hits r n x) := by
  have h := parentFamily_complete_hits (level r n) (inversePoint r (n+1) x)
    (inversePoint_plane r (n+1) x)
  rw [inversePoint_succ] at h
  exact h

theorem next_hits_only_current_children (r : Fin 12) (n : ℕ) (x : rootContact r) :
    sameCells (hits r (n+1) x)
      (hitFamily (children (hits r n x)) (inversePoint r (n+1) x)) := by
  have h := child_hits_localize (level r n) (inversePoint r (n+1) x)
  rw [inversePoint_succ] at h
  exact h

theorem every_complete_hit_has_finite_row (r : Fin 12) (n : ℕ) (x : rootContact r) :
    ∃ i : Fin 1220, ∃ b : Z4, sameCells (hits r n x) (shiftCells b (Table.row i).members) :=
  all_level_cofaces r n _ (hits_nonempty r n x) (hitFamily_subset _ _)
    ⟨inversePoint r n x,(hits_exact r n x).1⟩

end RauzyN4.PunctureGeometry.CompleteHitTower
