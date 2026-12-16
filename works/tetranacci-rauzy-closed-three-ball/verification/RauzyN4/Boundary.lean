import RauzyN4.NoOverlap
import RauzyN4.Coverage
import RauzyN4.BalancedContacts

/-! Original relative topology: nonempty interior, regular closure, and the
whole frontier as actual contacts. No 3-ball or 2-sphere assumption is made. -/
noncomputable section
open Set Pointwise Filter Topology
namespace RauzyN4
set_option maxHeartbeats 2000000

def nonzeroLattice : Set R4 := latticeVec '' {q : Z4 | IsA3 q ∧ q ≠ 0}
def otherCover : Set R4 := originalTile+nonzeroLattice

theorem nonzeroLattice_eq : nonzeroLattice=latticeSet ∩ {x : R4 | ∃ i : Fin 4,1≤|x i|} := by
  ext x
  constructor
  · rintro ⟨q,⟨hq,hn⟩,rfl⟩
    refine ⟨⟨q,hq,rfl⟩,?_⟩
    have hi : ∃ i,q i ≠ 0 := by
      by_contra hh
      push_neg at hh
      exact hn (funext hh)
    obtain ⟨i,hi⟩ := hi
    refine ⟨i,?_⟩
    change (1 : ℝ) ≤ |(q i : ℝ)|
    have hb : (1 : ℤ) ≤ |q i| := by
      by_cases hsign : 0 ≤ q i
      · rw [abs_of_nonneg hsign]; omega
      · rw [abs_of_neg (by omega : q i<0)]; omega
    exact_mod_cast hb
  · rintro ⟨⟨q,hq,rfl⟩,i,hi⟩
    refine ⟨q,⟨hq,?_⟩,rfl⟩
    intro hq0
    subst q
    norm_num [latticeVec] at hi

theorem nonzeroLattice_isClosed : IsClosed nonzeroLattice := by
  rw [nonzeroLattice_eq]
  apply latticeSet_isClosed.inter
  have hh (i : Fin 4) : IsClosed {x : R4 | 1≤|x i|} :=
    isClosed_le continuous_const (continuous_apply i).abs
  convert isClosed_iUnion_of_finite hh using 1
  ext x
  simp

theorem otherCover_isClosed : IsClosed otherCover :=
  nonzeroLattice_isClosed.add_left_of_isCompact originalTile_isCompact

theorem mem_otherCover_iff (x : R4) :
    x ∈ otherCover ↔ ∃ q : Z4,IsA3 q ∧ q ≠ 0 ∧ x ∈ translatedTile q := by
  constructor
  · rintro ⟨z,hz,l,⟨q,⟨hq,hn⟩,rfl⟩,rfl⟩
    exact ⟨q,hq,hn,by simpa [translatedTile] using hz⟩
  · rintro ⟨q,hq,hn,hx⟩
    exact ⟨x-latticeVec q,hx,latticeVec q,⟨q,⟨hq,hn⟩,rfl⟩,sub_add_cancel x _⟩

def exclusiveRegion : Set stablePlane := (Subtype.val ⁻¹' otherCover)ᶜ

theorem exclusiveRegion_isOpen : IsOpen exclusiveRegion :=
  (otherCover_isClosed.preimage continuous_subtype_val).isOpen_compl

theorem exclusiveRegion_subset_tile : exclusiveRegion ⊆ planeTranslate 0 := by
  intro x hx
  obtain ⟨q,hq,ht⟩ := original_lattice_cover x x.property
  by_cases hn : q=0
  · subst q; exact ht
  · exact (hx ((mem_otherCover_iff x).mpr ⟨q,hq,hn,ht⟩)).elim

theorem exclusiveRegion_subset_interior : exclusiveRegion ⊆ interior (planeTranslate 0) := by
  intro x hx
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (exclusiveRegion_isOpen.mem_nhds hx) exclusiveRegion_subset_tile)

theorem finite_code_interior {d : Digits} {n : ℕ} (hd : Admissible d) (hz : TailZero n d) :
    planeCode d ∈ interior (planeTranslate 0) := by
  apply exclusiveRegion_subset_interior
  intro hh
  obtain ⟨q,hq,hn,hc⟩ := (mem_otherCover_iff _).mp hh
  exact finite_code_not_translated hq hn hd hz hc

def planeZero : stablePlane := ⟨0,by simp [stablePlane,total]⟩

theorem zero_interior : planeZero ∈ interior (planeTranslate 0) := by
  have hh := finite_code_interior (d := fun _ => false) (n := 0) admissible_zero (by simp [TailZero])
  have he : planeCode (fun _ => false)=planeZero := Subtype.ext code_zero
  rwa [he] at hh

theorem original_interior_nonempty : (interior (planeTranslate 0)).Nonempty := ⟨planeZero,zero_interior⟩

theorem original_regular_closed : closure (interior (planeTranslate 0))=planeTranslate 0 := by
  apply Set.Subset.antisymm
  · exact ((planeTranslate_isClosed 0).closure_subset_iff).mpr interior_subset
  · intro x hx
    have hk : (x : R4) ∈ originalTile := by simpa only [planeTranslate,translatedTile_zero,Set.mem_setOf_eq] using hx
    obtain ⟨d,hd,he⟩ := hk
    have hh : planeCode d=x := Subtype.ext he
    rw [← hh]
    apply isClosed_closure.mem_of_tendsto (truncated_planeCodes_tendsto d)
    exact Filter.Eventually.of_forall (fun n => subset_closure
      (finite_code_interior (truncate_admissible hd n) (truncate_tail n d)))

theorem original_interior_eq_exclusiveRegion : interior (planeTranslate 0)=exclusiveRegion := by
  apply Set.Subset.antisymm
  · intro x hx hother
    obtain ⟨q,hq,hn,ht⟩ := (mem_otherCover_iff x).mp hother
    have hh := original_translates_avoid_interior hq (show IsA3 0 by decide) hn
    exact Set.disjoint_left.mp hh ht hx
  · exact exclusiveRegion_subset_interior

/-- The entire original relative boundary, not a drawn subset. -/
theorem original_frontier_eq_eighteen_contacts :
    frontier (planeTranslate 0)=⋃ q ∈ eighteenShifts,planeTranslate 0 ∩ planeTranslate q := by
  ext x
  constructor
  · intro hx
    have hk : x ∈ planeTranslate 0 := (planeTranslate_isClosed 0).frontier_subset hx
    have hnot : x ∉ interior (planeTranslate 0) := hx.2
    have hother : (x : R4) ∈ otherCover := by
      by_contra hh
      exact hnot (exclusiveRegion_subset_interior hh)
    obtain ⟨q,hq,hn,ht⟩ := (mem_otherCover_iff x).mp hother
    have hK : (x : R4) ∈ originalTile := by simpa only [planeTranslate,translatedTile_zero,Set.mem_setOf_eq] using hk
    have hq' := (complete_neighbor_classification q).mp ⟨hq,hn,⟨x,hK,ht⟩⟩
    exact mem_iUnion₂.mpr ⟨q,hq',hk,ht⟩
  · intro hx
    obtain ⟨q,hq,hk,ht⟩ := mem_iUnion₂.mp hx
    have ha := eighteen_a3_ne_zero hq
    rw [frontier,(planeTranslate_isClosed 0).closure_eq]
    refine ⟨hk,?_⟩
    have hh := original_translates_avoid_interior ha.1 (show IsA3 0 by decide) ha.2
    exact fun hi => Set.disjoint_left.mp hh ht hi

/-- Coverage and disjoint relative interiors, both proved from the addresses. -/
theorem original_lattice_tiling :
    (∀ x : R4,x ∈ stablePlane → ∃ q : Z4,IsA3 q ∧ x ∈ translatedTile q) ∧
    (∀ q r : Z4,IsA3 q → IsA3 r → q ≠ r →
      Disjoint (interior (planeTranslate q)) (interior (planeTranslate r))) :=
  ⟨original_lattice_cover,fun _ _ hq hr hn => original_translate_interiors_disjoint hq hr hn⟩

end RauzyN4
