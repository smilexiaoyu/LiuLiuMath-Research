import RauzyN4.OriginalCompletionEndCapture

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.OriginalEndUniqueness
open CompletionGluing GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
open OriginalCompletionEndCapture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def CapturesAt {E : Type} [MetricSpace E] (U : Set E) (p : E)
    (c : Completion ↥U) (V : Set c.Carrier) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : ↥U, x.val ∈ Metric.ball p δ → c.inclusion x ∈ V

theorem capturesAt_mono {E : Type} [MetricSpace E] {U : Set E} {p : E}
    {c : Completion ↥U} {V W : Set c.Carrier}
    (h : CapturesAt U p c V) (hVW : V ⊆ W) : CapturesAt U p c W := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun x hx => hVW (h x hx)⟩

/-- Both original sides meet every positive ball at each original boundary point.
This is derived from the accepted actual capture producer, not assumed. -/
theorem original_side_ball_nonempty (central : Z4) (hc : IsA3 central)
    (inside : Bool) (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (ε : ℝ) (hε : 0 < ε) :
    (side central inside ∩ Metric.ball p ε).Nonempty := by
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcap, hsmall, C, hf⟩ :=
    TerminalForestCertified.original_both_sides_terminal_forest
      central hc inside p hp ε hε
  exact ⟨a, hsmall (mem_pathComponentIn_self ha)⟩

/-- Any two end neighborhoods capturing the whole sufficiently small original
side must have the same index. Compactness and manifold structure are not
needed a second time: disjointness and the original nonempty germ suffice. -/
theorem capturesAt_unique (central : Z4) (hc : IsA3 central)
    (inside : Bool) (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (U : Set stablePlane) (r : ℝ) (hr : 0 < r)
    (hcap : side central inside ∩ Metric.ball p r ⊆ U)
    (c : Completion ↥U) {ι : Type} (V : ι → Set c.Carrier)
    (hd : Pairwise (fun i j => Disjoint (V i) (V j)))
    {i j : ι} (hi : CapturesAt U p c (V i)) (hj : CapturesAt U p c (V j)) :
    i = j := by
  obtain ⟨δ, hδ, hi⟩ := hi
  obtain ⟨η, hη, hj⟩ := hj
  obtain ⟨x, hx⟩ := original_side_ball_nonempty central hc inside p hp
    (min r (min δ η)) (lt_min hr (lt_min hδ hη))
  have hxU : x ∈ U := hcap ⟨hx.1, Metric.ball_subset_ball (min_le_left _ _) hx.2⟩
  let z : ↥U := ⟨x, hxU⟩
  have hzi : c.inclusion z ∈ V i := hi z (Metric.ball_subset_ball
    ((min_le_right r (min δ η)).trans (min_le_left δ η)) hx.2)
  have hzj : c.inclusion z ∈ V j := hj z (Metric.ball_subset_ball
    ((min_le_right r (min δ η)).trans (min_le_right δ η)) hx.2)
  by_contra hij
  exact Set.disjoint_left.mp (hd hij) hzi hzj

/-- A unique end index for the entire original side germ, chosen before ALL
small loops and all further sufficiently small connected captures. -/
theorem original_unique_end (central : Z4) (hc : IsA3 central)
    (inside : Bool) (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (U : Set stablePlane) (hU : U ⊆ side central inside)
    (r : ℝ) (hr : 0 < r) (hcap : side central inside ∩ Metric.ball p r ⊆ U)
    (c : Completion ↥U) (ι : Type) (V : ι → Set c.Carrier)
    (hV : ∀ i, IsOpen (V i)) (hd : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hb : c.coreᶜ ⊆ ⋃ i, V i) : ∃! i : ι, CapturesAt U p c (V i) := by
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcatch, hsmall, hsub, i, hi, C, hf⟩ :=
    original_end_capture central hc inside p hp U hU r hr hcap c ι V hV hd hb 1 zero_lt_one
  have hcapture : CapturesAt U p c (V i) := by
    refine ⟨δ, hδ, ?_⟩
    intro x hx
    exact hi ⟨x.val, hcatch ⟨hU x.property, hx⟩⟩
  exact ⟨i, hcapture, fun j hj => capturesAt_unique central hc inside p hp
    U r hr hcap c V hd hj hcapture⟩

/-- Shrinking the neighborhoods with the same component labels cannot change
the selected end. This is actual inclusion compatibility, not a fresh choice. -/
theorem refined_end_same_index (central : Z4) (hc : IsA3 central)
    (inside : Bool) (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (U : Set stablePlane) (r : ℝ) (hr : 0 < r)
    (hcap : side central inside ∩ Metric.ball p r ⊆ U)
    (c : Completion ↥U) {ι : Type} (V W : ι → Set c.Carrier)
    (hd : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hWV : ∀ i, W i ⊆ V i) {i j : ι}
    (hi : CapturesAt U p c (W i)) (hj : CapturesAt U p c (V j)) : i = j :=
  capturesAt_unique central hc inside p hp U r hr hcap c V hd
    (capturesAt_mono hi (hWV i)) hj

end RauzyN4.OriginalEndUniqueness
