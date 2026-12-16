import RauzyN4.NoOverlap

/-! Original no-1111 tile equals the unrestricted binary attractor.
This is proved via finite mass rigidity and compactness, not assumed.
It removes language bookkeeping from subsequent original contact equations. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 2000000

theorem binary_difference_neighbor {q : Z4} {d e : Digits}
    (hq : IsA3 q) (hn : q ≠ 0)
    (he : originalCode e-originalCode d=latticeVec q) : q ∈ eighteenShifts := by
  have hb (i : Fin 4) : -1 ≤ q i ∧ q i ≤ 1 := by
    have hh := coordinate_oscillation e d i
    have hv : originalCode e i-originalCode d i=(q i : ℝ) := congrFun he i
    rw [hv] at hh
    have hL : (-2 : ℤ)<q i := by exact_mod_cast (abs_lt.mp hh).1
    have hR : q i<(2 : ℤ) := by exact_mod_cast (abs_lt.mp hh).2
    omega
  let t : Fin 4 → Fin 3 := fun i => ⟨Int.toNat (q i+1),by have h := hb i; omega⟩
  have ht : cubeVec t=q := by
    funext i
    have h := hb i
    change (Int.toNat (q i+1) : ℤ)-1=q i
    omega
  rw [← ht]
  exact cube_classification t (ht ▸ hq) (ht ▸ hn)

theorem finite_binary_difference_rigid {q : Z4} {d e : Digits} {n : ℕ}
    (hq : IsA3 q) (hz : TailZero n d)
    (he : originalCode e-originalCode d=latticeVec q) : q=0 := by
  by_contra hn
  have hN := binary_difference_neighbor hq hn he
  have hp : originalCode e-originalCode d=P (latticeVec q) := by
    rw [P_eq_self (latticeVec_mem hq)]
    exact he
  exact no_seven_zeros hN hp n (fun k _ => hz (n+k) (by omega))

theorem finite_equal_mass_equal_counts {n m : ℕ} {d e : Digits}
    (hd : TailZero n d) (he : TailZero m e) (hv : wordValue n d=wordValue m e) :
    prefixCount n d=prefixCount m e := by
  have hq : IsA3 (prefixCount m e-prefixCount n d) := by
    change mass (prefixCount m e-prefixCount n d)=0
    rw [mass_sub,prefixCount_mass,prefixCount_mass,hv,sub_self]
  have hdiff : originalCode e-originalCode d=latticeVec (prefixCount m e-prefixCount n d) := by
    rw [finite_word_original hd,finite_word_original he,← P_sub,← latticeVec_sub,
      P_eq_self (latticeVec_mem hq)]
  exact (sub_eq_zero.mp (finite_binary_difference_rigid hq hd hdiff)).symm

theorem finite_binary_code_mem_tile {n : ℕ} {d : Digits} (hd : TailZero n d) :
    originalCode d ∈ originalTile := by
  obtain ⟨m,e,he,hz,hv⟩ := every_nat_representation (wordValue n d)
  have hc := finite_equal_mass_equal_counts hd hz hv.symm
  refine ⟨e,he,?_⟩
  rw [finite_word_original hd,finite_word_original hz,hc]

/-- ALL infinite binary series belong to the original no-1111 tile.
Only a finite normalization and a proved closed-limit argument are used. -/
theorem binary_code_mem_tile (d : Digits) : originalCode d ∈ originalTile := by
  apply originalTile_isClosed.mem_of_tendsto (truncated_codes_tendsto d)
  exact Filter.Eventually.of_forall (fun n => finite_binary_code_mem_tile (truncate_tail n d))

theorem originalTile_eq_binary_range : originalTile=range originalCode := by
  ext x
  constructor
  · rintro ⟨d,_,rfl⟩
    exact ⟨d,rfl⟩
  · rintro ⟨d,rfl⟩
    exact binary_code_mem_tile d

def digitMap (a : Bool) (x : R4) : R4 := (if a then (1 : ℝ) else 0) • v+H x

theorem binary_step_mem (a : Bool) {x : R4} (hx : x ∈ originalTile) : digitMap a x ∈ originalTile := by
  obtain ⟨d,_,rfl⟩ := hx
  rw [digitMap,← code_cons]
  exact binary_code_mem_tile _

/-- Exact two-copy equation for the unchanged original tile. -/
theorem originalTile_binary_equation :
    originalTile=digitMap false '' originalTile ∪ digitMap true '' originalTile := by
  apply Set.Subset.antisymm
  · rintro x ⟨d,_,rfl⟩
    have hs : originalCode d=digitMap (d 0) (originalCode (drop 1 d)) := by
      have hz : drop 0 d=d := by funext k; simp [drop]
      have hh := code_tail_step d 0
      rw [hz] at hh
      simpa only [Nat.zero_add,digitMap] using hh
    rw [hs]
    cases h : d 0
    · exact Or.inl ⟨_,binary_code_mem_tile _,rfl⟩
    · exact Or.inr ⟨_,binary_code_mem_tile _,rfl⟩
  · rintro x (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
    · exact binary_step_mem false hy
    · exact binary_step_mem true hy

end RauzyN4
