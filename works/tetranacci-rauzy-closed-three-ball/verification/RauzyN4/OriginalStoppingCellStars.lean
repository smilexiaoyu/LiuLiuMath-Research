import RauzyN4.OriginalStoppingCylinderBounds

/-! Actual all-source finite stars of complete stopping cells.

Every member is an entire unchanged original cell.  At each fixed layer,
a genuine neighborhood of any point avoids every cell that misses it.
All cells containing a nearby point are retained, including address aliases.
No connectedness or portal soundness is inferred from this finite star. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace RauzyN4.OriginalStopping
set_option autoImplicit false

theorem planeCell_isClosed (b : Blocks) : IsClosed (planeCell b) := by
  rw [← planeCell_regular_closed b]
  exact isClosed_closure

def hitStar (n : ℕ) (x : stablePlane) : Finset Blocks :=
  (stoppingWords n).filter (fun b => x ∈ planeCell b)

@[simp] theorem mem_hitStar (n : ℕ) (x : stablePlane) (b : Blocks) :
    b ∈ hitStar n x ↔ b ∈ stoppingWords n ∧ x ∈ planeCell b := by
  simp only [hitStar, Finset.mem_filter]

theorem hitStar_nonempty (n : ℕ) {x : stablePlane}
    (hx : x ∈ planeTranslate 0) : (hitStar n x).Nonempty := by
  rw [stopping_layer_plane_cover n] at hx
  obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨b, (mem_hitStar n x b).mpr ⟨hb, hx⟩⟩

theorem stopping_layer_all_sources_near_point (n : ℕ) (x : stablePlane) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : stablePlane, dist y x < δ →
      ∀ b ∈ stoppingWords n, y ∈ planeCell b → x ∈ planeCell b := by
  have h : ∀ᶠ y in 𝓝 x,
      ∀ b ∈ stoppingWords n, y ∈ planeCell b → x ∈ planeCell b := by
    apply (Filter.eventually_all_finset (stoppingWords n)).mpr
    intro b _hb
    by_cases hx : x ∈ planeCell b
    · exact Filter.Eventually.of_forall (fun _ _ => hx)
    · have hn : (planeCell b)ᶜ ∈ 𝓝 x :=
        (planeCell_isClosed b).isOpen_compl.mem_nhds hx
      exact Filter.Eventually.mono hn (fun _ hy hb => (hy hb).elim)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨δ, hδ, fun y hy => h hy⟩

theorem hitStar_covers_nearby_original_points (n : ℕ) (x : stablePlane) :
    ∃ δ : ℝ, 0 < δ ∧
      planeTranslate 0 ∩ Metric.ball x δ ⊆
        ⋃ b ∈ hitStar n x, planeCell b := by
  obtain ⟨δ, hδ, h⟩ := stopping_layer_all_sources_near_point n x
  refine ⟨δ, hδ, ?_⟩
  rintro y ⟨hy, hyd⟩
  rw [stopping_layer_plane_cover n] at hy
  obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
  exact Set.mem_iUnion₂.mpr ⟨b, (mem_hitStar n x b).mpr
    ⟨hb, h y hyd b hb hyb⟩, hyb⟩

theorem hitStar_union_subset_closedBall (n : ℕ) (x : stablePlane) :
    (⋃ b ∈ hitStar (16*n) x, planeCell b) ⊆
      Metric.closedBall x ((1/9 : ℝ)^n*18) := by
  intro y hy
  obtain ⟨b, hb, hy⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨hb, hx⟩ := (mem_hitStar (16*n) x b).mp hb
  exact planeCell_subset_closedBall_of_stopsAt n b
    ((mem_stoppingWords (16*n) b).mp hb) hx hy

theorem small_hitStar_neighborhoods (x : stablePlane) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (planeTranslate 0 ∩ Metric.ball x δ ⊆
        ⋃ b ∈ hitStar (16*n) x, planeCell b) ∧
      ((⋃ b ∈ hitStar (16*n) x, planeCell b) ⊆ Metric.ball x ε) ∧
      (∀ y : stablePlane, dist y x < δ → ∀ b ∈ stoppingWords (16*n),
        y ∈ planeCell b → b ∈ hitStar (16*n) x) := by
  obtain ⟨n, hn⟩ := stopping_layer_planeCell_uniform_diameter ε hε
  obtain ⟨δ, hδ, hd⟩ := stopping_layer_all_sources_near_point (16*n) x
  refine ⟨n, δ, hδ, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hyd⟩
    rw [stopping_layer_plane_cover (16*n)] at hy
    obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨b, (mem_hitStar (16*n) x b).mpr
      ⟨hb, hd y hyd b hb hyb⟩, hyb⟩
  · intro y hy
    obtain ⟨b, hb, hy⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨hb, hx⟩ := (mem_hitStar (16*n) x b).mp hb
    exact hn b hb y hy x hx
  · intro y hy b hb hyb
    exact (mem_hitStar (16*n) x b).mpr ⟨hb, hd y hy b hb hyb⟩

end RauzyN4.OriginalStopping
