import RauzyN4.OriginalRootPunctureAvoidingCofaceCover

/-! A single finite original coface scale covers every compact subset of an
unchanged punctured root, while every selected complete envelope avoids the
deleted point. This is the compact carrier input needed for eventual kernel
killing; it does not yet construct refinement maps or prove injectivity. -/
noncomputable section
open Set Filter Topology Metric
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
set_option maxHeartbeats 8000000

structure CompactAvoidingCofaceCover {r : Fin 12} {x : rootContact r}
    (K : Set (Puncture r x)) where
  depth : ℕ
  labels : Finset (RootCovers.Label r (16 * depth))
  cover : K ⊆ ⋃ B ∈ labels, punctureOpenLabel r x (16 * depth) B
  avoid : ∀ B ∈ labels, x ∉ RootCovers.envelope r (16 * depth) B

namespace CompactAvoidingCofaceCover
variable {r : Fin 12} {x : rootContact r} {K : Set (Puncture r x)}

abbrev Vertex (D : CompactAvoidingCofaceCover K) := {B // B ∈ D.labels}

def openSet (D : CompactAvoidingCofaceCover K) (B : D.Vertex) :
    Set (Puncture r x) := punctureOpenLabel r x (16 * D.depth) B.val

def envelope (D : CompactAvoidingCofaceCover K) (B : D.Vertex) :
    Set (Puncture r x) := punctureEnvelope r x (16 * D.depth) B.val

theorem openSet_isOpen (D : CompactAvoidingCofaceCover K) (B : D.Vertex) :
    IsOpen (D.openSet B) := punctureOpenLabel_isOpen r x _ B.val

theorem covers (D : CompactAvoidingCofaceCover K) {y : Puncture r x}
    (hy : y ∈ K) : ∃ B : D.Vertex, y ∈ D.openSet B := by
  obtain ⟨B,hB,hyB⟩ := Set.mem_iUnion₂.mp (D.cover hy)
  exact ⟨⟨B,hB⟩,hyB⟩

theorem openSet_subset_envelope (D : CompactAvoidingCofaceCover K)
    (B : D.Vertex) : D.openSet B ⊆ D.envelope B :=
  punctureOpenLabel_subset_envelope r x _ B.val

theorem envelope_avoids_deleted (D : CompactAvoidingCofaceCover K)
    (B : D.Vertex) : x ∉ RootCovers.envelope r (16 * D.depth) B.val :=
  D.avoid B.val B.property

end CompactAvoidingCofaceCover

theorem rootPuncture_compact_uniform_avoidance
    {r : Fin 12} {x : rootContact r}
    (K : Set (Puncture r x)) (hK : IsCompact K) :
    ∃ ε > 0, ∀ y ∈ K, ε ≤ dist y.val x := by
  by_cases hne : K.Nonempty
  · let f : Puncture r x → ℝ := fun y => dist y.val x
    have hf : Continuous f := continuous_subtype_val.dist continuous_const
    obtain ⟨y0,hy0,hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    have hpos : 0 < f y0 := dist_pos.mpr y0.property
    refine ⟨f y0 / 2, div_pos hpos (by norm_num), ?_⟩
    intro y hy
    have hle : f y0 ≤ f y := hmin hy
    dsimp [f] at hle ⊢
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy
    exact False.elim (hne ⟨y,hy⟩)

theorem rootPuncture_compact_avoiding_coface_cover
    {r : Fin 12} {x : rootContact r}
    (K : Set (Puncture r x)) (hK : IsCompact K) :
    Nonempty (CompactAvoidingCofaceCover K) := by
  classical
  obtain ⟨ε,hε,hmargin⟩ := rootPuncture_compact_uniform_avoidance K hK
  have htend : Tendsto (fun m : ℕ => 36 * (1/9 : ℝ)^m)
      atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by norm_num : |(1/9 : ℝ)| < 1)
    simpa [mul_comm] using h.mul_const 36
  obtain ⟨m,hm⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  let U : RootCovers.Label r (16*m) → Set (Puncture r x) :=
    fun B => punctureOpenLabel r x (16*m) B
  have hopen : ∀ B, IsOpen (U B) :=
    fun B => punctureOpenLabel_isOpen r x _ B
  have hcoverAll : (Set.univ : Set (Puncture r x)) ⊆ ⋃ B, U B := by
    intro y _
    obtain ⟨B,hB⟩ := RauzyN4.Coface.labels_cover
      (RootCovers.piece r (16*m)) (RootCovers.piece_cover r (16*m)) y.val
    exact Set.mem_iUnion.mpr ⟨B,hB⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover U hopen
    ((Set.subset_univ K).trans hcoverAll)
  let T' : Finset (RootCovers.Label r (16*m)) :=
    T.filter (fun B => ∃ y ∈ K,
      y.val ∈ RootCovers.openLabel r (16*m) B)
  refine ⟨⟨m,T',?_,?_⟩⟩
  · intro y hy
    have hyT := hT hy
    obtain ⟨B,hBT,hyB⟩ := Set.mem_iUnion₂.mp hyT
    apply Set.mem_iUnion₂.mpr
    refine ⟨B,?_,hyB⟩
    simp only [T', Finset.mem_filter]
    exact ⟨hBT,⟨y,hy,hyB⟩⟩
  · intro B hB hxB
    have hB' : B ∈ T.filter (fun B => ∃ y ∈ K,
        y.val ∈ RootCovers.openLabel r (16*m) B) := by
      simpa only [T'] using hB
    obtain ⟨hBT,y,hyK,hyB⟩ := Finset.mem_filter.mp hB'
    have hyE : y.val ∈ RootCovers.envelope r (16*m) B :=
      RootCovers.open_in_envelope r (16*m) B hyB
    have hd := RootCovers.envelope_diameter r m B hyE hxB
    have hlower := hmargin y hyK
    linarith

noncomputable def compactAvoidingCofaceCover
    {r : Fin 12} {x : rootContact r}
    (K : Set (Puncture r x)) (hK : IsCompact K) :
    CompactAvoidingCofaceCover K :=
  Classical.choice (rootPuncture_compact_avoiding_coface_cover K hK)

theorem compactAvoidingCofaceCover_covers
    {r : Fin 12} {x : rootContact r}
    (K : Set (Puncture r x)) (hK : IsCompact K) {y : Puncture r x}
    (hy : y ∈ K) :
    ∃ B : (compactAvoidingCofaceCover K hK).Vertex,
      y ∈ (compactAvoidingCofaceCover K hK).openSet B :=
  (compactAvoidingCofaceCover K hK).covers hy

end RauzyN4.PunctureGeometry
