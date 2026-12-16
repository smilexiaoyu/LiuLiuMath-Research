import RauzyN4.R148ClosedSideFrontierDeformation
import RauzyN4.FiniteClosedPasting
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic

/-! Global NDR data for the literal frontier in EACH entire actual closed side.

The global time map is constructed by closed pasting, using CH's actual
local frontier deformation where a metric cutoff is supported and identity
on the far closed piece. Every original frontier point stays fixed. The
control function has exactly the original frontier as its zero set.

No cofibration/HEP theorem, collar, open-side avoidance, frontier 1LC,
fundamental-group vanishing, tameness or three-ball conclusion is asserted. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148ClosedSideFrontierNDR

open R148ActualEuclideanBoundarySphere R148ClosedSideFrontierDeformation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-- Nonemptiness of the literal frontier, from the actual full sphere map. -/
theorem actualBoundary_nonempty : euclideanBoundary.Nonempty := by
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty
    (E := Space3) (x := (0 : Space3)) (r := (1 : ℝ))).mpr zero_le_one
  refine ⟨boundaryEmbedding ⟨x, hx⟩, ?_⟩
  rw [← boundaryEmbedding_range]
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Compactness supplies a CLOSED positive distance neighborhood wholly
inside an actual ambient open neighborhood of the entire frontier. -/
theorem exists_closed_distance_neighborhood (U : Set Space3) (hU : IsOpen U)
    (hSU : euclideanBoundary ⊆ U) :
    ∃ r : ℝ, 0 < r ∧
      {x : Space3 | Metric.infDist x euclideanBoundary ≤ r} ⊆ U := by
  obtain ⟨δ, hδ, hthick⟩ :=
    euclideanBoundary_isCompact.exists_cthickening_subset_open hU hSU
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro x hx
  have hd : Metric.infDist x euclideanBoundary < δ :=
    lt_of_le_of_lt hx (half_lt_self hδ)
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff actualBoundary_nonempty).mp hd
  exact hthick (Metric.mem_cthickening_of_dist_le x y δ euclideanBoundary hy hxy.le)

/-- The actual metric control, with no unspecified zero-set function. -/
def boundaryControl (K : Set Space3) (r : ℝ) (hr : 0 < r) : C(K, unitInterval) where
  toFun x := ⟨min 1 (Metric.infDist (x : Space3) euclideanBoundary / r),
    ⟨le_min zero_le_one (div_nonneg Metric.infDist_nonneg hr.le), min_le_left _ _⟩⟩
  continuous_toFun := by fun_prop

theorem boundaryControl_zero_iff (K : Set Space3) (r : ℝ) (hr : 0 < r) (x : K) :
    boundaryControl K r hr x = 0 ↔ (x : Space3) ∈ euclideanBoundary := by
  constructor
  · intro he
    have he' := congrArg (fun z : unitInterval => (z : ℝ)) he
    change min 1 (Metric.infDist (x : Space3) euclideanBoundary / r) = 0 at he'
    have hq : Metric.infDist (x : Space3) euclideanBoundary / r = 0 := by
      rcases min_eq_iff.mp he' with ⟨hbad, _⟩ | ⟨hq, _⟩
      · norm_num at hbad
      · exact hq
    have hd : Metric.infDist (x : Space3) euclideanBoundary = 0 :=
      (div_eq_zero_iff.mp hq).resolve_right hr.ne'
    exact (euclideanBoundary_isClosed.mem_iff_infDist_zero actualBoundary_nonempty).mpr hd
  · intro hx
    apply Subtype.ext
    change min 1 (Metric.infDist (x : Space3) euclideanBoundary / r) = 0
    rw [Metric.infDist_zero_of_mem hx]
    norm_num

theorem boundaryControl_lt_one_iff (K : Set Space3) (r : ℝ) (hr : 0 < r) (x : K) :
    (boundaryControl K r hr x : ℝ) < 1 ↔
      Metric.infDist (x : Space3) euclideanBoundary < r := by
  change min 1 (Metric.infDist (x : Space3) euclideanBoundary / r) < 1 ↔ _
  simp only [min_lt_iff, lt_irrefl, false_or, div_lt_one hr]

/-- A literal continuous cutoff: one on the inner closed distance region,
zero on the far closed region. -/
def boundaryCutoff (K : Set Space3) (r₁ r₂ : ℝ) (h12 : r₁ < r₂) :
    C(K, unitInterval) where
  toFun x := ⟨max 0 (min 1 ((r₂ - Metric.infDist (x : Space3) euclideanBoundary) /
      (r₂ - r₁))),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  continuous_toFun := by fun_prop

theorem boundaryCutoff_one_of_infDist_le (K : Set Space3) (r₁ r₂ : ℝ)
    (h12 : r₁ < r₂) (x : K)
    (hx : Metric.infDist (x : Space3) euclideanBoundary ≤ r₁) :
    boundaryCutoff K r₁ r₂ h12 x = 1 := by
  have hden : 0 < r₂ - r₁ := sub_pos.mpr h12
  have hq : 1 ≤ (r₂ - Metric.infDist (x : Space3) euclideanBoundary) / (r₂ - r₁) :=
    (le_div_iff₀ hden).mpr (by linarith)
  apply Subtype.ext
  change max 0 (min 1 ((r₂ - Metric.infDist (x : Space3) euclideanBoundary) /
    (r₂ - r₁))) = 1
  rw [min_eq_left hq]
  norm_num

theorem boundaryCutoff_zero_of_infDist_ge (K : Set Space3) (r₁ r₂ : ℝ)
    (h12 : r₁ < r₂) (x : K)
    (hx : r₂ ≤ Metric.infDist (x : Space3) euclideanBoundary) :
    boundaryCutoff K r₁ r₂ h12 x = 0 := by
  have hq : (r₂ - Metric.infDist (x : Space3) euclideanBoundary) / (r₂ - r₁) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr h12).le
  apply Subtype.ext
  change max 0 (min 1 ((r₂ - Metric.infDist (x : Space3) euclideanBoundary) /
    (r₂ - r₁))) = 0
  exact max_eq_left ((min_le_right _ _).trans hq)

/-- Global pair NDR data on the ENTIRE literal side. This definition claims
the NDR laws themselves; it contains no cofibration or collar implication. -/
structure ClosedSideFrontierNDR (K : Set Space3) where
  boundary_subset : euclideanBoundary ⊆ K
  innerRadius : ℝ
  outerRadius : ℝ
  innerRadius_pos : 0 < innerRadius
  radii_lt : innerRadius < outerRadius
  control : C(K, unitInterval)
  control_formula : ∀ x : K, (control x : ℝ) =
    min 1 (Metric.infDist (x : Space3) euclideanBoundary / innerRadius)
  homotopy : C(unitInterval × K, K)
  control_zero_iff : ∀ x : K, control x = 0 ↔ (x : Space3) ∈ euclideanBoundary
  starts_at_identity : ∀ x : K, homotopy (0, x) = x
  fixes_whole_boundary : ∀ (t : unitInterval) (s : euclideanBoundary),
    homotopy (t, ⟨s.val, boundary_subset s.property⟩) = ⟨s.val, boundary_subset s.property⟩
  ends_in_boundary : ∀ x : K, (control x : ℝ) < 1 →
    (homotopy (1, x) : Space3) ∈ euclideanBoundary
  stationary_far : ∀ (t : unitInterval) (x : K),
    outerRadius ≤ Metric.infDist (x : Space3) euclideanBoundary → homotopy (t, x) = x

/-- The actual CH deformation is made global by an explicit supported
cutoff and pasting on a TWO-CLOSED-SET cover of all time × entire side. -/
theorem exists_closedSideFrontierNDR (K : Set Space3)
    (F : FrontierNeighborhoodDeformation K) : Nonempty (ClosedSideFrontierNDR K) := by
  obtain ⟨r₂, hr₂, hnear⟩ :=
    exists_closed_distance_neighborhood F.neighborhood F.isOpen_neighborhood F.contains_boundary
  let r₁ : ℝ := r₂ / 2
  have hr₁ : 0 < r₁ := half_pos hr₂
  have h12 : r₁ < r₂ := half_lt_self hr₂
  let d : C(K, ℝ) := ⟨fun x => Metric.infDist (x : Space3) euclideanBoundary,
    (Metric.continuous_infDist_pt euclideanBoundary).comp continuous_subtype_val⟩
  let u : C(K, unitInterval) := boundaryControl K r₁ hr₁
  let η : C(K, unitInterval) := boundaryCutoff K r₁ r₂ h12
  have hη1 (x : K) (hx : d x ≤ r₁) : η x = 1 :=
    boundaryCutoff_one_of_infDist_le K r₁ r₂ h12 x hx
  have hη0 (x : K) (hx : r₂ ≤ d x) : η x = 0 :=
    boundaryCutoff_zero_of_infDist_ge K r₁ r₂ h12 x hx
  let A : Set (unitInterval × K) := {z | d z.2 ≤ r₂}
  let B : Set (unitInterval × K) := {z | r₂ ≤ d z.2}
  have hA : IsClosed A := isClosed_le (d.continuous.comp continuous_snd) continuous_const
  have hB : IsClosed B := isClosed_le continuous_const (d.continuous.comp continuous_snd)
  have hAU (z : unitInterval × K) (hz : z ∈ A) : (z.2 : Space3) ∈ F.neighborhood :=
    hnear hz
  let scaledTime : C(unitInterval × K, unitInterval) :=
    { toFun := fun z => ⟨(z.1 : ℝ) * (η z.2 : ℝ),
        unitInterval.mul_mem z.1.property (η z.2).property⟩
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (η.continuous.comp continuous_snd))).subtype_mk _ }
  let toLocal : C(A, unitInterval × ↥(K ∩ F.neighborhood)) :=
    { toFun := fun z =>
        (scaledTime z.val, ⟨z.val.2.val, ⟨z.val.2.property, hAU z.val z.property⟩⟩)
      continuous_toFun := (scaledTime.continuous.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _) }
  let near : C(A, K) := F.homotopy.comp toLocal
  let far : C(B, K) := ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
  have overlap (z : unitInterval × K) (hzA : z ∈ A) (hzB : z ∈ B) :
      near ⟨z, hzA⟩ = far ⟨z, hzB⟩ := by
    change F.homotopy (z.1 * η z.2,
      ⟨z.2.val, ⟨z.2.property, hAU z hzA⟩⟩) = z.2
    rw [hη0 z.2 hzB, mul_zero]
    exact F.starts_at_inclusion ⟨z.2.val, ⟨z.2.property, hAU z hzA⟩⟩
  let pieces : Bool → Set (unitInterval × K)
    | false => A
    | true => B
  have hpieces : ∀ b, IsClosed (pieces b) := by
    intro b
    cases b
    · exact hA
    · exact hB
  have hcover : (⋃ b, pieces b) = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro z
    rcases le_total (d z.2) r₂ with hz | hz
    · exact Set.mem_iUnion.mpr ⟨false, hz⟩
    · exact Set.mem_iUnion.mpr ⟨true, hz⟩
  let maps : ∀ b, C(pieces b, K)
    | false => near
    | true => far
  have agree : ∀ b c z (hb : z ∈ pieces b) (hc : z ∈ pieces c),
      maps b ⟨z, hb⟩ = maps c ⟨z, hc⟩ := by
    intro b c z hb hc
    cases b <;> cases c
    · rfl
    · exact overlap z hb hc
    · exact (overlap z hc hb).symm
    · rfl
  let G : C(unitInterval × K, K) := ClosedPasting.paste pieces hpieces hcover maps agree
  have near_on (z : unitInterval × K) (hz : z ∈ A) : G z = near ⟨z, hz⟩ :=
    ClosedPasting.paste_on pieces hpieces hcover maps agree false ⟨z, hz⟩
  have far_on (z : unitInterval × K) (hz : z ∈ B) : G z = far ⟨z, hz⟩ :=
    ClosedPasting.paste_on pieces hpieces hcover maps agree true ⟨z, hz⟩
  refine ⟨{ boundary_subset := F.boundary_subset
            innerRadius := r₁
            outerRadius := r₂
            innerRadius_pos := hr₁
            radii_lt := h12
            control := u
            control_formula := fun _ => rfl
            homotopy := G
            control_zero_iff := boundaryControl_zero_iff K r₁ hr₁
            starts_at_identity := ?_
            fixes_whole_boundary := ?_
            ends_in_boundary := ?_
            stationary_far := ?_ }⟩
  · intro x
    by_cases hx : d x ≤ r₂
    · rw [near_on (0, x) hx]
      change F.homotopy (0 * η x, ⟨x.val, ⟨x.property, hAU (0, x) hx⟩⟩) = x
      rw [zero_mul]
      exact F.starts_at_inclusion ⟨x.val, ⟨x.property, hAU (0, x) hx⟩⟩
    · have hxB : r₂ ≤ d x := (not_le.mp hx).le
      exact far_on (0, x) hxB
  · intro t s
    let x : K := ⟨s.val, F.boundary_subset s.property⟩
    have hx : d x ≤ r₂ := by
      change Metric.infDist (s : Space3) euclideanBoundary ≤ r₂
      rw [Metric.infDist_zero_of_mem s.property]
      exact hr₂.le
    change G (t, x) = x
    rw [near_on (t, x) hx]
    change F.homotopy (t * η x,
      ⟨s.val, ⟨F.boundary_subset s.property, hAU (t, x) hx⟩⟩) = x
    exact F.fixes_whole_boundary (t * η x) s
  · intro x hx
    have hd : d x < r₁ := (boundaryControl_lt_one_iff K r₁ hr₁ x).mp hx
    have hxA : d x ≤ r₂ := hd.le.trans h12.le
    rw [near_on (1, x) hxA]
    change (F.homotopy (1 * η x, ⟨x.val, ⟨x.property, hAU (1, x) hxA⟩⟩) : Space3)
      ∈ euclideanBoundary
    rw [hη1 x hd.le, mul_one]
    rw [F.ends_at_boundary]
    exact (F.boundary_retraction ⟨x.val, hAU (1, x) hxA⟩).property
  · intro t x hx
    exact far_on (t, x) hx

/-- Global NDR data on the ENTIRE literal compact original closed side. -/
def euclideanTile_frontierNDR : ClosedSideFrontierNDR euclideanTile :=
  Classical.choice (exists_closedSideFrontierNDR euclideanTile euclideanTile_frontierDeformation)

/-- Global NDR data on the ENTIRE literal noncompact closed exterior side. -/
def closureOutside_frontierNDR : ClosedSideFrontierNDR (closure euclideanOutside) :=
  Classical.choice (exists_closedSideFrontierNDR (closure euclideanOutside)
    closureOutside_frontierDeformation)

theorem actual_closed_side_frontier_NDRs :
    Nonempty (ClosedSideFrontierNDR euclideanTile) ∧
      Nonempty (ClosedSideFrontierNDR (closure euclideanOutside)) :=
  ⟨⟨euclideanTile_frontierNDR⟩, ⟨closureOutside_frontierNDR⟩⟩

end RauzyN4.R148ClosedSideFrontierNDR
