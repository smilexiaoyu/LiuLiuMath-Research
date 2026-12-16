import RauzyN4.OriginalStoppingCellStars
import Mathlib.Data.Finset.Card
import Mathlib.Topology.MetricSpace.Thickening

/-! Actual cofinal interior cores of complete original stopping cells.

UNVERIFIED author candidate: this staging file has not been run through Lean.

At threshold `q`, every complete stopping word whose WHOLE `planeCell` lies
in the actual original interior is retained.  The definition does not choose
an address, quotient aliases, or replace a closed cell by its interior.
The proof uses the existing full-address stopping cover and whole-cell
contraction bound.  No simple-connectedness or port assertion is used. -/

noncomputable section
open Set Filter Topology
open scoped Classical

namespace RauzyN4.R148ActualCofinalStoppingCores
open OriginalStopping

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

/-- ALL complete stopping blocks whose entire closed cell is internal. -/
def interiorStoppingWords (q : ℕ) : Finset Blocks :=
  (stoppingWords q).filter
    (fun b => planeCell b ⊆ interior (planeTranslate 0))

/-- The literal finite union of unchanged whole cells retained above. -/
def stoppingCore (q : ℕ) : Set stablePlane :=
  ⋃ b ∈ interiorStoppingWords q, planeCell b

@[simp] theorem mem_interiorStoppingWords (q : ℕ) (b : Blocks) :
    b ∈ interiorStoppingWords q ↔
      StopsAt q b ∧ planeCell b ⊆ interior (planeTranslate 0) := by
  simp only [interiorStoppingWords, Finset.mem_filter, mem_stoppingWords]

theorem interiorStoppingWords_subset (q : ℕ) :
    interiorStoppingWords q ⊆ stoppingWords q :=
  Finset.filter_subset _ _

theorem interiorStoppingWords_finite (q : ℕ) :
    (↑(interiorStoppingWords q) : Set Blocks).Finite :=
  (interiorStoppingWords q).finite_toSet

theorem interiorStoppingWords_card_le (q : ℕ) :
    (interiorStoppingWords q).card ≤ (stoppingWords q).card :=
  Finset.card_le_card (interiorStoppingWords_subset q)

theorem mem_stoppingCore_iff (q : ℕ) (x : stablePlane) :
    x ∈ stoppingCore q ↔
      ∃ b, StopsAt q b ∧
        planeCell b ⊆ interior (planeTranslate 0) ∧ x ∈ planeCell b := by
  constructor
  · intro hx
    obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hs, hi⟩ := (mem_interiorStoppingWords q b).mp hb
    exact ⟨b, hs, hi, hx⟩
  · rintro ⟨b, hs, hi, hx⟩
    exact Set.mem_iUnion₂.mpr
      ⟨b, (mem_interiorStoppingWords q b).mpr ⟨hs, hi⟩, hx⟩

theorem whole_retained_cell_subset_core (q : ℕ) (b : Blocks)
    (hb : b ∈ interiorStoppingWords q) : planeCell b ⊆ stoppingCore q := by
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨b, hb, hx⟩

theorem stoppingCore_subset_inside (q : ℕ) :
    stoppingCore q ⊆ interior (planeTranslate 0) := by
  intro x hx
  obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.mp hx
  exact ((mem_interiorStoppingWords q b).mp hb).2 hx

/-- Compactness is for the entire actual cell in the stable-plane topology. -/
theorem whole_planeCell_isCompact (b : Blocks) : IsCompact (planeCell b) := by
  unfold planeCell
  apply _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' (cylinder_compact b)
  intro x hx
  exact ⟨⟨x, originalTile_subset_plane (cylinder_subset_tile b hx)⟩, rfl⟩

theorem stoppingCore_isCompact (q : ℕ) : IsCompact (stoppingCore q) := by
  exact (interiorStoppingWords q).isCompact_biUnion
    (fun b _ => whole_planeCell_isCompact b)

theorem stoppingCore_isClosed (q : ℕ) : IsClosed (stoppingCore q) :=
  (stoppingCore_isCompact q).isClosed

/-! Genuine complete-word refinement, with no assumed refinement relation. -/

private theorem stopsAt_of_between {q r : ℕ} {b : Blocks}
    (hb : StopsAt q b) (hqr : q ≤ r) (hrb : r ≤ (word b).length) :
    StopsAt r b := by
  refine ⟨hrb, ?_, ?_⟩
  · constructor
    · intro hnil
      have hrzero : r = 0 := by
        simpa only [hnil, word_nil, List.length_nil, Nat.le_zero] using hrb
      exact hrzero
    · intro hrzero
      have hqzero : q = 0 := by omega
      exact hb.empty_iff.mpr hqzero
  · intro hne
    exact (hb.previous_lt hne).trans_le hqr

private theorem stopsAt_append_after (r : ℕ) (b c : Blocks)
    (hbr : (word b).length < r)
    (hc : StopsAt (r - (word b).length) c) : StopsAt r (b ++ c) := by
  have hcne : c ≠ [] := by
    intro hnil
    have hz := hc.empty_iff.mp hnil
    omega
  have hbcne : b ++ c ≠ [] := by
    intro hnil
    exact hcne (List.append_eq_nil_iff.mp hnil).2
  refine ⟨?_, ?_, ?_⟩
  · rw [word_append, List.length_append]
    have hlower := hc.length_lower
    omega
  · constructor
    · intro hnil
      exact (hbcne hnil).elim
    · intro hrzero
      omega
  · intro _
    rw [List.dropLast_append_of_ne_nil hcne, word_append, List.length_append]
    have hprev := hc.previous_lt hcne
    omega

/-- Appending actual complete blocks retains the entire cylinder inclusion. -/
theorem planeCell_append_subset (b c : Blocks) :
    planeCell (b ++ c) ⊆ planeCell b := by
  intro x hx
  change (x : R4) ∈ cylinder (b ++ c) at hx
  change (x : R4) ∈ cylinder b
  obtain ⟨tail, hlegal, hcode⟩ := hx
  refine ⟨prefixRight (word c) tail, ?_, ?_⟩
  · simpa only [word_append, prefixRight_append] using hlegal
  · simpa only [word_append, prefixRight_append] using hcode

/-- Every point of a WHOLE coarse cell belongs to a WHOLE finer stopping
cell contained in that coarse cell.  The address is used only to prove
coverage; it is not used to select or remove members of either family. -/
theorem exists_refining_stopping_cell {q r : ℕ} (hqr : q ≤ r)
    (b : Blocks) (hb : StopsAt q b) {x : stablePlane}
    (hx : x ∈ planeCell b) :
    ∃ c ∈ stoppingWords r, x ∈ planeCell c ∧ planeCell c ⊆ planeCell b := by
  by_cases hrb : r ≤ (word b).length
  · exact ⟨b, (mem_stoppingWords r b).mpr (stopsAt_of_between hb hqr hrb),
      hx, Set.Subset.rfl⟩
  · have hbr : (word b).length < r := by omega
    change (x : R4) ∈ cylinder b at hx
    obtain ⟨tail, hlegal, hcode⟩ := hx
    have htail : Admissible tail := (word_admissible_iff b tail).mp hlegal
    obtain ⟨c, rest, hrest, hdecomp, hc⟩ :=
      exists_stopping_factor (r - (word b).length) tail htail
    have hstop : StopsAt r (b ++ c) := stopsAt_append_after r b c hbr hc
    refine ⟨b ++ c, (mem_stoppingWords r (b ++ c)).mpr hstop, ?_,
      planeCell_append_subset b c⟩
    change (x : R4) ∈ cylinder (b ++ c)
    refine ⟨rest, word_prefix_admissible (b ++ c) hrest, ?_⟩
    rw [word_append, prefixRight_append, ← hdecomp]
    exact hcode

/-- The full finer subfamily lying inside a given whole coarse cell. -/
def refiningStoppingWords (r : ℕ) (b : Blocks) : Finset Blocks :=
  (stoppingWords r).filter (fun c => planeCell c ⊆ planeCell b)

/-- Literal equality of whole cells and their complete finer-cell cover. -/
theorem whole_cell_refinement_cover {q r : ℕ} (hqr : q ≤ r)
    (b : Blocks) (hb : StopsAt q b) :
    planeCell b = ⋃ c ∈ refiningStoppingWords r b, planeCell c := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc, hcb⟩ := exists_refining_stopping_cell hqr b hb hx
    exact Set.mem_iUnion₂.mpr
      ⟨c, Finset.mem_filter.mpr ⟨hc, hcb⟩, hxc⟩
  · intro hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hc).2 hxc

/-- Monotonicity is proved from actual complete-word refinement. -/
theorem stoppingCore_monotone : Monotone stoppingCore := by
  intro q r hqr x hx
  obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨hs, hi⟩ := (mem_interiorStoppingWords q b).mp hb
  obtain ⟨c, hc, hxc, hcb⟩ := exists_refining_stopping_cell hqr b hs hx
  exact Set.mem_iUnion₂.mpr
    ⟨c, (mem_interiorStoppingWords r c).mpr
      ⟨(mem_stoppingWords r c).mp hc, hcb.trans hi⟩, hxc⟩

theorem stoppingCore_interior_monotone :
    Monotone (fun q => interior (stoppingCore q)) := by
  intro q r hqr
  exact interior_mono (stoppingCore_monotone hqr)

/-! Whole-cell mesh for EVERY sufficiently late stopping threshold. -/

theorem whole_planeCell_diameter_of_length_ge (n : ℕ) (b : Blocks)
    (hlen : 16 * n ≤ (word b).length) {x y : stablePlane}
    (hx : x ∈ planeCell b) (hy : y ∈ planeCell b) :
    dist x y ≤ (1 / 9 : ℝ) ^ n * 18 := by
  change (x : R4) ∈ cylinder b at hx
  change (y : R4) ∈ cylinder b at hy
  rw [cylinder_eq_affineWord_image] at hx hy
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨c, hc, hcy⟩ := hy
  change dist (x : R4) (y : R4) ≤ (1 / 9 : ℝ) ^ n * 18
  rw [← hax, ← hcy]
  exact affineWord_length_ge_diameter n (word b) hlen ha hc

theorem eventually_whole_stopping_cell_mesh (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ b ∈ stoppingWords q,
      ∀ x ∈ planeCell b, ∀ y ∈ planeCell b, dist x y < ε := by
  have hp : Tendsto (fun n : ℕ => (1 / 9 : ℝ) ^ n * 18)
      atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by norm_num : |(1 / 9 : ℝ)| < 1)
    simpa using h.mul_const 18
  obtain ⟨n, hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
  refine ⟨16 * n, ?_⟩
  intro q hq b hb x hx y hy
  have hs : StopsAt q b := (mem_stoppingWords q b).mp hb
  exact lt_of_le_of_lt
    (whole_planeCell_diameter_of_length_ge n b (hq.trans hs.length_lower) hx hy) hn

/-! Fixed positive buffers are chosen BEFORE all sufficiently late layers. -/

/-- An open thickening is covered by the core, and EVERY complete stopping
cell meeting this thickening is retained.  No finite point sample is used. -/
theorem compact_open_buffer_all_aliases (K : Set stablePlane)
    (hK : IsCompact K) (hKI : K ⊆ interior (planeTranslate 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      Metric.thickening ρ K ⊆ interior (stoppingCore q) ∧
      ∀ x ∈ Metric.thickening ρ K, ∀ b ∈ stoppingWords q,
        x ∈ planeCell b → b ∈ interiorStoppingWords q := by
  obtain ⟨δ, hδ, hbuffer⟩ :=
    hK.exists_cthickening_subset_open isOpen_interior hKI
  let ρ : ℝ := δ / 3
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : ρ < δ := by dsimp [ρ]; linarith
  have htwoρ : ρ + ρ < δ := by dsimp [ρ]; linarith
  obtain ⟨N, hmesh⟩ := eventually_whole_stopping_cell_mesh ρ hρ
  refine ⟨ρ, hρ, N, ?_⟩
  intro q hq
  have hretain : ∀ x ∈ Metric.thickening ρ K, ∀ b ∈ stoppingWords q,
      x ∈ planeCell b → b ∈ interiorStoppingWords q := by
    intro x hx b hb hxb
    obtain ⟨k, hk, hxk⟩ := Metric.mem_thickening_iff.mp hx
    apply (mem_interiorStoppingWords q b).mpr
    refine ⟨(mem_stoppingWords q b).mp hb, ?_⟩
    intro z hz
    have hzx := hmesh q hq b hb z hz x hxb
    have hzk : dist z k < δ :=
      (dist_triangle z x k).trans_lt ((add_lt_add hzx hxk).trans htwoρ)
    exact hbuffer (Metric.mem_cthickening_of_dist_le z k δ K hk hzk.le)
  have hcover : Metric.thickening ρ K ⊆ stoppingCore q := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := Metric.mem_thickening_iff.mp hx
    have hxI : x ∈ interior (planeTranslate 0) :=
      hbuffer (Metric.mem_cthickening_of_dist_le x k δ K hk (hxk.trans hρδ).le)
    have hxTile : x ∈ planeTranslate 0 := interior_subset hxI
    rw [stopping_layer_plane_cover q] at hxTile
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hxTile
    exact Set.mem_iUnion₂.mpr ⟨b, hretain x hx b hb hxb, hxb⟩
  refine ⟨?_, hretain⟩
  exact (subset_interior_iff_isOpen.mpr Metric.isOpen_thickening).trans
    (interior_mono hcover)

/-- A fixed CLOSED positive buffer lies in every sufficiently late core
interior; the same buffer also retains every incident word/alias. -/
theorem compact_positive_buffer_cofinal (K : Set stablePlane)
    (hK : IsCompact K) (hKI : K ⊆ interior (planeTranslate 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      Metric.cthickening δ K ⊆ interior (stoppingCore q) ∧
      ∀ x ∈ Metric.cthickening δ K, ∀ b ∈ stoppingWords q,
        x ∈ planeCell b → b ∈ interiorStoppingWords q := by
  obtain ⟨ρ, hρ, N, hN⟩ := compact_open_buffer_all_aliases K hK hKI
  have hsmall : Metric.cthickening (ρ / 2) K ⊆ Metric.thickening ρ K :=
    Metric.cthickening_subset_thickening' hρ (by linarith) K
  refine ⟨ρ / 2, half_pos hρ, N, ?_⟩
  intro q hq
  obtain ⟨hinterior, hretain⟩ := hN q hq
  exact ⟨hsmall.trans hinterior,
    fun x hx b hb hxb => hretain x (hsmall hx) b hb hxb⟩

theorem compact_eventually_subset_core_interior (K : Set stablePlane)
    (hK : IsCompact K) (hKI : K ⊆ interior (planeTranslate 0)) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → K ⊆ interior (stoppingCore q) := by
  obtain ⟨δ, _hδ, N, hN⟩ := compact_positive_buffer_cofinal K hK hKI
  refine ⟨N, ?_⟩
  intro q hq
  exact (Metric.self_subset_cthickening (δ := δ) K).trans (hN q hq).1

theorem compact_eventually_all_hit_aliases_retained (K : Set stablePlane)
    (hK : IsCompact K) (hKI : K ⊆ interior (planeTranslate 0)) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ x ∈ K,
      hitStar q x ⊆ interiorStoppingWords q := by
  obtain ⟨δ, _hδ, N, hN⟩ := compact_positive_buffer_cofinal K hK hKI
  refine ⟨N, ?_⟩
  intro q hq x hx b hb
  obtain ⟨hb, hxb⟩ := (mem_hitStar q x b).mp hb
  exact (hN q hq).2 x (Metric.self_subset_cthickening (δ := δ) K hx) b hb hxb

/-- Literal exhaustion of the actual original open interior. -/
theorem iUnion_stoppingCore_eq_inside :
    (⋃ q : ℕ, stoppingCore q) = interior (planeTranslate 0) := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
    exact stoppingCore_subset_inside q hq
  · intro hx
    have hsingle : ({x} : Set stablePlane) ⊆ interior (planeTranslate 0) :=
      Set.singleton_subset_iff.mpr hx
    obtain ⟨N, hN⟩ := compact_eventually_subset_core_interior
      ({x} : Set stablePlane) isCompact_singleton hsingle
    exact Set.mem_iUnion.mpr
      ⟨N, interior_subset (hN N le_rfl (Set.mem_singleton x))⟩

theorem iUnion_stoppingCore_interior_eq_inside :
    (⋃ q : ℕ, interior (stoppingCore q)) = interior (planeTranslate 0) := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
    exact stoppingCore_subset_inside q (interior_subset hq)
  · intro hx
    have hsingle : ({x} : Set stablePlane) ⊆ interior (planeTranslate 0) :=
      Set.singleton_subset_iff.mpr hx
    obtain ⟨N, hN⟩ := compact_eventually_subset_core_interior
      ({x} : Set stablePlane) isCompact_singleton hsingle
    exact Set.mem_iUnion.mpr ⟨N, hN N le_rfl (Set.mem_singleton x)⟩

/-- Each fixed full core eventually lies in the interior of every later
core, proved using its actual compactness and positive interior buffer. -/
theorem stoppingCore_eventually_inside_later (q : ℕ) :
    ∃ N : ℕ, q ≤ N ∧ ∀ r : ℕ, N ≤ r →
      stoppingCore q ⊆ interior (stoppingCore r) := by
  obtain ⟨N, hN⟩ := compact_eventually_subset_core_interior
    (stoppingCore q) (stoppingCore_isCompact q) (stoppingCore_subset_inside q)
  exact ⟨max q N, le_max_left _ _,
    fun r hr => hN r ((le_max_right q N).trans hr)⟩

end RauzyN4.R148ActualCofinalStoppingCores
