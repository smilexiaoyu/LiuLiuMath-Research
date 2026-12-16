import RauzyN4.R148ActualStoppingLayerHit
import Mathlib.Tactic

/-! Literal safe remainders for complete stopping layers.

For every finite selection, refinement retains every whole cell contained
in its union. Removing the closed cells contained in its open interior
leaves exactly the interior of the remaining whole-cell union. Compact
sets in that open interior, with one positive buffer fixed before the
refinement threshold, enter the safe core at every sufficiently late layer.
This supplies REM, not FG, an inclusion pi1 zero map, or an open-side filling.
-/

noncomputable section
open Set Metric Topology
open scoped Classical

namespace RauzyN4.R148ActualSafeStoppingRemainders
open OriginalStopping R148ActualStoppingLayerHit R148ActualCofinalStoppingCores

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

theorem selectedLayer_isCompact (A : Finset Blocks) : IsCompact (selectedLayer A) :=
  A.isCompact_biUnion (fun b _ => whole_planeCell_isCompact b)

theorem selectedLayer_isClosed (A : Finset Blocks) : IsClosed (selectedLayer A) :=
  (selectedLayer_isCompact A).isClosed

theorem selectedLayer_mono {A C : Finset Blocks} (hAC : A ⊆ C) :
    selectedLayer A ⊆ selectedLayer C := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨b, hAC hb, hxb⟩

/-- The finite partition uses entire cells, including all boundary aliases. -/
theorem selectedLayer_partition (A J : Finset Blocks) (hJA : J ⊆ A) :
    selectedLayer A = selectedLayer (A \ J) ∪ selectedLayer J := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
    by_cases hbJ : b ∈ J
    · exact Or.inr (mem_iUnion₂.mpr ⟨b, hbJ, hxb⟩)
    · exact Or.inl (mem_iUnion₂.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbJ⟩, hxb⟩)
  · rintro (hx | hx)
    · exact selectedLayer_mono Finset.sdiff_subset hx
    · exact selectedLayer_mono hJA hx

/-- Exact REM for an arbitrary partition of one complete stopping layer. -/
theorem selected_safe_remainder_eq (q : ℕ) (A J : Finset Blocks)
    (hA : A ⊆ stoppingWords q) (hJA : J ⊆ A) :
    interior (selectedLayer A) \ selectedLayer J =
      interior (selectedLayer (A \ J)) := by
  apply Subset.antisymm
  · have hsub : interior (selectedLayer A) \ selectedLayer J ⊆
        selectedLayer (A \ J) := by
      intro x hx
      have hxA := interior_subset hx.1
      rw [selectedLayer_partition A J hJA] at hxA
      exact hxA.resolve_right hx.2
    have hopen : IsOpen (interior (selectedLayer A) \ selectedLayer J) :=
      isOpen_interior.sdiff (selectedLayer_isClosed J)
    exact (subset_interior_iff_isOpen.mpr hopen).trans (interior_mono hsub)
  · intro x hx
    refine ⟨interior_mono (selectedLayer_mono Finset.sdiff_subset) hx, ?_⟩
    intro hxJ
    obtain ⟨b, hbJ, hxb⟩ := mem_iUnion₂.mp hxJ
    have hall := all_hits_selected_of_mem_interior q (A \ J)
      (Finset.sdiff_subset.trans hA) x hx
    exact (Finset.mem_sdiff.mp (hall b (hA (hJA hbJ)) hxb)).2 hbJ

/-- All finer whole cells contained in the coarse union, without choosing
one convenient address for any point. -/
def refinedWords (A : Finset Blocks) (r : ℕ) : Finset Blocks :=
  (stoppingWords r).filter (fun b => planeCell b ⊆ selectedLayer A)

theorem refined_cover_eq (q r : ℕ) (hqr : q ≤ r) (A : Finset Blocks)
    (hA : A ⊆ stoppingWords q) : selectedLayer (refinedWords A r) = selectedLayer A := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hb).2 hxb
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
    obtain ⟨c, hc, hxc, hcb⟩ := exists_refining_stopping_cell hqr b
      ((mem_stoppingWords q b).mp (hA hb)) hxb
    refine mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, ?_⟩, hxc⟩
    intro z hz
    exact mem_iUnion₂.mpr ⟨b, hb, hcb hz⟩

def safeWords (U : Set stablePlane) (r : ℕ) : Finset Blocks :=
  (stoppingWords r).filter (fun b => planeCell b ⊆ U)

def safeCore (U : Set stablePlane) (r : ℕ) : Set stablePlane :=
  selectedLayer (safeWords U r)

theorem safeCore_subset (U : Set stablePlane) (r : ℕ) : safeCore U r ⊆ U := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
  exact (Finset.mem_filter.mp hb).2 hxb

theorem safeCore_isCompact (U : Set stablePlane) (r : ℕ) : IsCompact (safeCore U r) :=
  selectedLayer_isCompact _

theorem safeCore_monotone (U : Set stablePlane) : Monotone (safeCore U) := by
  intro q r hqr x hx
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
  obtain ⟨hbs, hbU⟩ := Finset.mem_filter.mp hb
  obtain ⟨c, hc, hxc, hcb⟩ := exists_refining_stopping_cell hqr b
    ((mem_stoppingWords q b).mp hbs) hxb
  exact mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hcb.trans hbU⟩, hxc⟩

def remainderWords (A : Finset Blocks) (r : ℕ) : Finset Blocks :=
  refinedWords A r \ safeWords (interior (selectedLayer A)) r

/-- The literal original open patch minus its CLOSED safe core equals the
interior of the union of every remaining complete descendant cell. -/
theorem actual_safe_remainder_eq (q r : ℕ) (hqr : q ≤ r) (A : Finset Blocks)
    (hA : A ⊆ stoppingWords q) :
    interior (selectedLayer A) \ safeCore (interior (selectedLayer A)) r =
      interior (selectedLayer (remainderWords A r)) := by
  have hJ : safeWords (interior (selectedLayer A)) r ⊆ refinedWords A r := by
    intro b hb
    obtain ⟨hbs, hbU⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hbs, hbU.trans interior_subset⟩
  have h := selected_safe_remainder_eq r (refinedWords A r)
    (safeWords (interior (selectedLayer A)) r) (Finset.filter_subset _ _) hJ
  rw [refined_cover_eq q r hqr A hA] at h
  exact h

/-- One positive buffer and threshold work for ALL later layers and ALL
whole cells meeting the buffer. This does not assume any simple connectivity. -/
theorem compact_open_buffer_all_aliases (U : Set stablePlane) (hU : IsOpen U)
    (hUT : U ⊆ planeTranslate 0) (K : Set stablePlane) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      thickening ρ K ⊆ interior (safeCore U r) ∧
      ∀ x ∈ thickening ρ K, ∀ b ∈ stoppingWords r,
        x ∈ planeCell b → b ∈ safeWords U r := by
  obtain ⟨δ, hδ, hbuffer⟩ := hK.exists_cthickening_subset_open hU hKU
  let ρ : ℝ := δ / 3
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : ρ < δ := by dsimp [ρ]; linarith
  have htwoρ : ρ + ρ < δ := by dsimp [ρ]; linarith
  obtain ⟨N, hmesh⟩ := eventually_whole_stopping_cell_mesh ρ hρ
  refine ⟨ρ, hρ, N, ?_⟩
  intro r hr
  have hretain : ∀ x ∈ thickening ρ K, ∀ b ∈ stoppingWords r,
      x ∈ planeCell b → b ∈ safeWords U r := by
    intro x hx b hb hxb
    obtain ⟨k, hk, hxk⟩ := mem_thickening_iff.mp hx
    refine Finset.mem_filter.mpr ⟨hb, ?_⟩
    intro z hz
    have hzx := hmesh r hr b hb z hz x hxb
    have hzk : dist z k < δ :=
      (dist_triangle z x k).trans_lt ((add_lt_add hzx hxk).trans htwoρ)
    exact hbuffer (mem_cthickening_of_dist_le z k δ K hk hzk.le)
  have hcover : thickening ρ K ⊆ safeCore U r := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_thickening_iff.mp hx
    have hxU : x ∈ U :=
      hbuffer (mem_cthickening_of_dist_le x k δ K hk (hxk.trans hρδ).le)
    have hxT := hUT hxU
    rw [stopping_layer_plane_cover r] at hxT
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hxT
    exact mem_iUnion₂.mpr ⟨b, hretain x hx b hb hxb, hxb⟩
  exact ⟨(subset_interior_iff_isOpen.mpr isOpen_thickening).trans
    (interior_mono hcover), hretain⟩

theorem compact_positive_buffer_cofinal (q : ℕ) (A : Finset Blocks)
    (hA : A ⊆ stoppingWords q) (K : Set stablePlane) (hK : IsCompact K)
    (hKB : K ⊆ interior (selectedLayer A)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      cthickening δ K ⊆ interior (safeCore (interior (selectedLayer A)) r) ∧
      ∀ x ∈ cthickening δ K, ∀ b ∈ stoppingWords r,
        x ∈ planeCell b → b ∈ safeWords (interior (selectedLayer A)) r := by
  obtain ⟨ρ, hρ, N, hN⟩ := compact_open_buffer_all_aliases
    (interior (selectedLayer A)) isOpen_interior
    (interior_subset.trans (selectedLayer_subset_tile q A hA)) K hK hKB
  have hsmall : cthickening (ρ / 2) K ⊆ thickening ρ K :=
    cthickening_subset_thickening' hρ (by linarith) K
  refine ⟨ρ / 2, half_pos hρ, N, ?_⟩
  intro r hr
  obtain ⟨hi, ha⟩ := hN r hr
  exact ⟨hsmall.trans hi, fun x hx b hb hxb => ha x (hsmall hx) b hb hxb⟩

end RauzyN4.R148ActualSafeStoppingRemainders
