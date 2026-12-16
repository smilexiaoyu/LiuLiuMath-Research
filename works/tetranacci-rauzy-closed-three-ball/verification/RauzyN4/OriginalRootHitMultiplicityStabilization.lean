import RauzyN4.OriginalCompleteHitOriginSeparation
import RauzyN4.OriginalRootCompleteHitRenormalization

/-! Actual complete hit multiplicities are bounded and nondecreasing. They
therefore stabilize along EVERY original point. The eventual parent maps are
bijections of complete hit families; no H1 or germ-type stabilization follows
without a separate proof. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.CompleteHitTower
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.ExactStrata
open Coloured.Common.Cofaces.ExactStrata.Renormalization
set_option autoImplicit false
set_option maxHeartbeats 12000000

abbrev HitCell (r : Fin 12) (n : ℕ) (x : rootContact r) :=
  {c : Cell // c ∈ (hits r n x).toFinset}

theorem hitCell_origin_exists (r : Fin 12) (n : ℕ) (x : rootContact r)
    (d : HitCell r (n+1) x) :
    ∃ c : HitCell r n x, ∃ j : Fin 5, child c.val j = d.val := by
  have hd : d.val ∈ hits r (n+1) x := List.mem_toFinset.mp d.property
  have hlev := hitFamily_subset _ _ d.val hd
  obtain ⟨c,hc,j,he⟩ := (mem_children (level r n) d.val).mp hlev
  have hdy := ((mem_hitFamily _ _ _).mp hd).2
  have hcy : inversePoint r n x ∈ placed c := by
    rw [← inversePoint_succ r n x]
    exact child_point_in_parent c j (he.symm ▸ hdy)
  exact ⟨⟨c,List.mem_toFinset.mpr ((mem_hitFamily _ _ _).mpr ⟨hc,hcy⟩)⟩,j,he⟩

def origin (r : Fin 12) (n : ℕ) (x : rootContact r)
    (d : HitCell r (n+1) x) : HitCell r n x :=
  Classical.choose (hitCell_origin_exists r n x d)

theorem origin_spec (r : Fin 12) (n : ℕ) (x : rootContact r)
    (d : HitCell r (n+1) x) : ∃ j : Fin 5, child (origin r n x d).val j = d.val :=
  Classical.choose_spec (hitCell_origin_exists r n x d)

theorem origin_unique (r : Fin 12) (n : ℕ) (x : rootContact r)
    (d : HitCell r (n+1) x) (c : HitCell r n x)
    (j : Fin 5) (hj : child c.val j = d.val) : origin r n x d = c := by
  obtain ⟨k,hk⟩ := origin_spec r n x d
  apply Subtype.ext
  exact original_level_separated_origins r n _
    (hitFamily_subset _ _ _ (List.mem_toFinset.mp (origin r n x d).property)) _
    (hitFamily_subset _ _ _ (List.mem_toFinset.mp c.property)) k j (hk.trans hj.symm)

theorem origin_surjective (r : Fin 12) (n : ℕ) (x : rootContact r) :
    Function.Surjective (origin r n x) := by
  intro c
  have hc : c.val ∈ hits r n x := List.mem_toFinset.mp c.property
  have hcy := ((mem_hitFamily _ _ _).mp hc).2
  rw [← inversePoint_succ r n x] at hcy
  obtain ⟨j,hj⟩ := (parent_hit_iff_child_hit c.val (inversePoint r (n+1) x)
    (inversePoint_plane r (n+1) x)).mp hcy
  have hlev : child c.val j ∈ level r (n+1) :=
    (mem_children _ _).mpr ⟨c.val,hitFamily_subset _ _ _ hc,j,rfl⟩
  let d : HitCell r (n+1) x := ⟨child c.val j,
    List.mem_toFinset.mpr ((mem_hitFamily _ _ _).mpr ⟨hlev,hj⟩)⟩
  exact ⟨d,origin_unique r n x d c j rfl⟩

def multiplicity (r : Fin 12) (n : ℕ) (x : rootContact r) : ℕ :=
  (hits r n x).toFinset.card

theorem multiplicity_pos (r : Fin 12) (n : ℕ) (x : rootContact r) :
    0 < multiplicity r n x := by
  apply Finset.card_pos.mpr
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ (hits_nonempty r n x)
  exact ⟨c,List.mem_toFinset.mpr hc⟩

theorem multiplicity_le_six (r : Fin 12) (n : ℕ) (x : rootContact r) :
    multiplicity r n x ≤ 6 := by
  obtain ⟨i,b,he⟩ := every_complete_hit_has_finite_row r n x
  change (hits r n x).toFinset.card ≤ 6
  rw [same_shift_card he]
  exact table_member_card_bound i

theorem multiplicity_monotone (r : Fin 12) (x : rootContact r) :
    Monotone (fun n => multiplicity r n x) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := Fintype.card_le_of_surjective (origin r n x) (origin_surjective r n x)
  simpa only [HitCell,Fintype.card_coe,multiplicity] using h

/-- Stabilization time depends on the actual point; no uniform bound or
homological stabilization is smuggled into this finite-height argument. -/
theorem multiplicity_eventually_constant (r : Fin 12) (x : rootContact r) :
    ∃ N : ℕ, ∀ n ≥ N, multiplicity r n x = multiplicity r N x := by
  classical
  let S : Finset ℕ := (Finset.range 7).filter (fun k => ∃ n, multiplicity r n x = k)
  have hmem (n : ℕ) : multiplicity r n x ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have h := multiplicity_le_six r n x; omega),n,rfl⟩
  have hne : S.Nonempty := ⟨_,hmem 0⟩
  have hmax := Finset.mem_filter.mp (S.max'_mem hne)
  obtain ⟨N,hN⟩ := hmax.2
  refine ⟨N,fun n hn => Nat.le_antisymm ?_ ((multiplicity_monotone r x) hn)⟩
  rw [hN]
  exact Finset.le_max' S _ (hmem n)

/-- After that point-dependent stage every complete hit has exactly one
complete hit child (slots with identical cells are not counted twice). -/
theorem eventual_origin_bijections (r : Fin 12) (x : rootContact r) :
    ∃ N : ℕ, ∀ n ≥ N, Function.Bijective (origin r n x) := by
  obtain ⟨N,hN⟩ := multiplicity_eventually_constant r x
  refine ⟨N,fun n hn => ?_⟩
  apply (Fintype.bijective_iff_surjective_and_card (origin r n x)).mpr
  refine ⟨origin_surjective r n x,?_⟩
  simp only [HitCell,Fintype.card_coe]
  exact (hN (n+1) (by omega)).trans (hN n hn).symm

/-- Exact final statement on the OLD full rootHitSet, not a new sample set. -/
theorem original_hitSet_eventual_cardinality (r : Fin 12) (x : rootContact r) :
    ∃ N : ℕ, ∀ n ≥ N,
      (rootHitSet r n x).card = (rootHitSet r N x).card := by
  obtain ⟨N,hN⟩ := multiplicity_eventually_constant r x
  refine ⟨N,fun n hn => ?_⟩
  have h := hN n hn
  unfold multiplicity at h
  rw [hits_eq_original_hitSet,hits_eq_original_hitSet] at h
  simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using h

end RauzyN4.PunctureGeometry.CompleteHitTower
