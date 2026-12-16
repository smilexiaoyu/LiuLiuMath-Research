import RauzyN4.OriginalStoppingCylinders

/-! Quantitative bounds for complete original stopping cylinders.

The metric throughout is the fixed original `R4` metric.  The only
contraction input is `H_block_norm`; no auxiliary norm or contraction
constant is introduced here. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.OriginalStopping
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

/- The recursive affine action is compatible with list concatenation. -/
theorem affineWord_append (p q : PairWord) (x : R4) :
    affineWord (p ++ q) x = affineWord p (affineWord q x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
      simp only [List.cons_append, affineWord, ih]

/- Any word containing at least `16*n` letters has the `n`-block diameter
   bound: split after the first `16*n` letters, and let the remaining suffix
   act on the two original-tile points. -/
theorem affineWord_length_ge_diameter
    (n : ℕ) (w : PairWord) (hw : 16*n ≤ w.length)
    {a b : R4} (ha : a ∈ originalTile) (hb : b ∈ originalTile) :
    dist (affineWord w a) (affineWord w b) ≤ (1/9 : ℝ)^n*18 := by
  let p : PairWord := w.take (16*n)
  let q : PairWord := w.drop (16*n)
  have hsplit : p ++ q = w := by
    exact List.take_append_drop (16*n) w
  have hp : p.length = 16*n := by
    simp [p, List.length_take, Nat.min_eq_left hw]
  have hqa : affineWord q a ∈ originalTile := affineWord_mem ha q
  have hqb : affineWord q b ∈ originalTile := affineWord_mem hb q
  rw [← hsplit, affineWord_append, affineWord_append, dist_eq_norm, affineWord_difference, hp]
  exact
    (H_block_norm n
      (stable_difference (originalTile_subset_plane hqa)
        (originalTile_subset_plane hqb))).trans
      (mul_le_mul_of_nonneg_left (tile_difference_norm hqa hqb) (by positivity))

/- The bound specialized to one complete stopping cylinder. -/
theorem cylinder_diameter_of_stopsAt
    (n : ℕ) (blocks : Blocks) (hs : StopsAt (16*n) blocks)
    {x y : R4} (hx : x ∈ cylinder blocks) (hy : y ∈ cylinder blocks) :
    dist x y ≤ (1/9 : ℝ)^n*18 := by
  rw [cylinder_eq_affineWord_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact affineWord_length_ge_diameter n (word blocks) hs.length_lower ha hb

/- The same bound in the actual stable-plane topology, for `planeCell`,
   whose points are subtype points rather than bare `R4` points. -/
theorem planeCell_diameter_of_stopsAt
    (n : ℕ) (blocks : Blocks) (hs : StopsAt (16*n) blocks)
    {x y : stablePlane} (hx : x ∈ planeCell blocks) (hy : y ∈ planeCell blocks) :
    dist x y ≤ (1/9 : ℝ)^n*18 := by
  change (x : R4) ∈ cylinder blocks at hx
  change (y : R4) ∈ cylinder blocks at hy
  change dist (x : R4) (y : R4) ≤ (1/9 : ℝ)^n*18
  exact cylinder_diameter_of_stopsAt n blocks hs hx hy

/- Every finite stopping layer is uniformly small after choosing enough
   complete blocks. -/
theorem stopping_layer_cylinder_uniform_diameter
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ blocks ∈ stoppingWords (16*n),
      ∀ x ∈ cylinder blocks, ∀ y ∈ cylinder blocks,
        dist x y < ε := by
  have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by norm_num : |(1/9 : ℝ)| < 1)
    simpa using h.mul_const 18
  obtain ⟨n, hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
  refine ⟨n, ?_⟩
  intro blocks hblocks x hx y hy
  have hs : StopsAt (16*n) blocks :=
    (mem_stoppingWords (16*n) blocks).mp hblocks
  exact lt_of_le_of_lt (cylinder_diameter_of_stopsAt n blocks hs hx hy) hn

theorem stopping_layer_planeCell_uniform_diameter
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ blocks ∈ stoppingWords (16*n),
      ∀ x ∈ planeCell blocks, ∀ y ∈ planeCell blocks,
        dist x y < ε := by
  have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by norm_num : |(1/9 : ℝ)| < 1)
    simpa using h.mul_const 18
  obtain ⟨n, hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
  refine ⟨n, ?_⟩
  intro blocks hblocks x hx y hy
  have hs : StopsAt (16*n) blocks :=
    (mem_stoppingWords (16*n) blocks).mp hblocks
  exact lt_of_le_of_lt (planeCell_diameter_of_stopsAt n blocks hs hx hy) hn

/- A cell containing a chosen point lies in the corresponding closed ball. -/
theorem cylinder_subset_closedBall_of_stopsAt
    (n : ℕ) (blocks : Blocks) (hs : StopsAt (16*n) blocks)
    {x : R4} (hx : x ∈ cylinder blocks) :
    cylinder blocks ⊆ Metric.closedBall x ((1/9 : ℝ)^n*18) := by
  intro y hy
  exact Metric.mem_closedBall'.mpr (cylinder_diameter_of_stopsAt n blocks hs hx hy)

theorem planeCell_subset_closedBall_of_stopsAt
    (n : ℕ) (blocks : Blocks) (hs : StopsAt (16*n) blocks)
    {x : stablePlane} (hx : x ∈ planeCell blocks) :
    planeCell blocks ⊆ Metric.closedBall x ((1/9 : ℝ)^n*18) := by
  intro y hy
  apply Metric.mem_closedBall'.mpr
  exact planeCell_diameter_of_stopsAt n blocks hs hx hy

/- If two complete cells meet and the first contains `x`, the entire second
   cell is enclosed by the radius-two bound.  This is only a metric enclosure
   statement; it asserts no interior portal or overlap type. -/
theorem planeCell_overlap_subset_closedBall_of_stopsAt
    (n : ℕ) (blocks₁ blocks₂ : Blocks)
    (hs₁ : StopsAt (16*n) blocks₁) (hs₂ : StopsAt (16*n) blocks₂)
    {x : stablePlane} (hx : x ∈ planeCell blocks₁)
    (hoverlap : (planeCell blocks₁ ∩ planeCell blocks₂).Nonempty) :
    planeCell blocks₂ ⊆
      Metric.closedBall x (2*((1/9 : ℝ)^n*18)) := by
  obtain ⟨z, hz₁, hz₂⟩ := hoverlap
  intro y hy
  apply Metric.mem_closedBall'.mpr
  calc
    dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
    _ ≤ ((1/9 : ℝ)^n*18) + ((1/9 : ℝ)^n*18) :=
      add_le_add
        (planeCell_diameter_of_stopsAt n blocks₁ hs₁ hx hz₁)
        (planeCell_diameter_of_stopsAt n blocks₂ hs₂ hz₂ hy)
    _ = 2*((1/9 : ℝ)^n*18) := by ring

end RauzyN4.OriginalStopping
