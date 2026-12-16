import RauzyN4.R148ActualSecondMacroPairAmbientRetracts
import RauzyN4.R148ClosedSideFrontierDeformation
import RauzyN4.R148ClosedNDRMayerVietoris
import RauzyN4.FiniteClosedPasting
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic

/-! Actual root2 NDR in the FIRST complete second-macro new cell.

AUTHOR CANDIDATE: the author has not run Lean/lake/build/audit.
Root owns native compilation and independent checks.

The distance control has exactly the ENTIRE actual root2 seam as zero set.
A supported time cutoff and two-CLOSED-set pasting globalize the genuine
local deformation supplied by actual ambient neighborhood retractions.
No homotopy, NDR, contractibility, or nullhomotopy is a caller assumption.
This concerns the two whole new cells, not the full 24-piece old latching,
an arbitrary open cut, a local epsilon ball, or actual_local_core_maps_zero.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualSecondMacroPairNDR

open R148ActualEuclideanBoundarySphere
open R148EUActualSecondPairAmbientRetracts
open R148ClosedNDRMayerVietoris
open R148ClosedSideFrontierDeformation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

abbrev Space3 := R148ActualEuclideanBoundarySphere.Space3

/-- One CLOSED distance neighborhood of the actual compact whole seam
lies inside an actual open neighborhood, before any time parameter appears. -/
theorem exists_closed_seam_distance_neighborhood (U : Set Space3) (hU : IsOpen U)
    (hSU : pairEuclideanSeam ⊆ U) :
    ∃ r : ℝ, 0 < r ∧
      {x : Space3 | Metric.infDist x pairEuclideanSeam ≤ r} ⊆ U := by
  obtain ⟨δ, hδ, hthick⟩ :=
    pairEuclideanSeam_isCompact.exists_cthickening_subset_open hU hSU
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro x hx
  have hd : Metric.infDist x pairEuclideanSeam < δ :=
    lt_of_le_of_lt hx (half_lt_self hδ)
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff pairEuclideanSeam_nonempty).mp hd
  exact hthick
    (Metric.mem_cthickening_of_dist_le x y δ pairEuclideanSeam hy hxy.le)

/-- Actual whole-seam metric control on the SAME entire first new cell. -/
def seamControl (r : ℝ) (hr : 0 < r) : C(pairEuclideanCell 0, unitInterval) where
  toFun x := ⟨min 1 (Metric.infDist (x : Space3) pairEuclideanSeam / r),
    ⟨le_min zero_le_one (div_nonneg Metric.infDist_nonneg hr.le), min_le_left _ _⟩⟩
  continuous_toFun := by fun_prop

theorem seamControl_zero_iff (r : ℝ) (hr : 0 < r) (x : pairEuclideanCell 0) :
    seamControl r hr x = 0 ↔ (x : Space3) ∈ pairEuclideanSeam := by
  constructor
  · intro he
    have he' := congrArg (fun z : unitInterval => (z : ℝ)) he
    change min 1 (Metric.infDist (x : Space3) pairEuclideanSeam / r) = 0 at he'
    have hq : Metric.infDist (x : Space3) pairEuclideanSeam / r = 0 := by
      rcases min_eq_iff.mp he' with ⟨hbad, _⟩ | ⟨hq, _⟩
      · norm_num at hbad
      · exact hq
    have hd : Metric.infDist (x : Space3) pairEuclideanSeam = 0 :=
      (div_eq_zero_iff.mp hq).resolve_right hr.ne'
    exact (pairEuclideanSeam_isClosed.mem_iff_infDist_zero
      pairEuclideanSeam_nonempty).mpr hd
  · intro hx
    apply Subtype.ext
    change min 1 (Metric.infDist (x : Space3) pairEuclideanSeam / r) = 0
    rw [Metric.infDist_zero_of_mem hx]
    norm_num

theorem seamControl_lt_one_iff (r : ℝ) (hr : 0 < r) (x : pairEuclideanCell 0) :
    (seamControl r hr x : ℝ) < 1 ↔
      Metric.infDist (x : Space3) pairEuclideanSeam < r := by
  change min 1 (Metric.infDist (x : Space3) pairEuclideanSeam / r) < 1 ↔ _
  simp only [min_lt_iff, lt_irrefl, false_or, div_lt_one hr]

/-- One on the inner closed distance region, zero on the far closed region. -/
def seamCutoff (r₁ r₂ : ℝ) (h12 : r₁ < r₂) :
    C(pairEuclideanCell 0, unitInterval) where
  toFun x := ⟨max 0 (min 1 ((r₂ - Metric.infDist (x : Space3) pairEuclideanSeam) /
      (r₂ - r₁))),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  continuous_toFun := by fun_prop

theorem seamCutoff_one_of_infDist_le (r₁ r₂ : ℝ) (h12 : r₁ < r₂)
    (x : pairEuclideanCell 0) (hx : Metric.infDist (x : Space3) pairEuclideanSeam ≤ r₁) :
    seamCutoff r₁ r₂ h12 x = 1 := by
  have hden : 0 < r₂ - r₁ := sub_pos.mpr h12
  have hq : 1 ≤ (r₂ - Metric.infDist (x : Space3) pairEuclideanSeam) / (r₂ - r₁) :=
    (le_div_iff₀ hden).mpr (by linarith)
  apply Subtype.ext
  change max 0 (min 1 ((r₂ - Metric.infDist (x : Space3) pairEuclideanSeam) /
    (r₂ - r₁))) = 1
  rw [min_eq_left hq]
  norm_num

theorem seamCutoff_zero_of_infDist_ge (r₁ r₂ : ℝ) (h12 : r₁ < r₂)
    (x : pairEuclideanCell 0) (hx : r₂ ≤ Metric.infDist (x : Space3) pairEuclideanSeam) :
    seamCutoff r₁ r₂ h12 x = 0 := by
  have hq : (r₂ - Metric.infDist (x : Space3) pairEuclideanSeam) / (r₂ - r₁) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr h12).le
  apply Subtype.ext
  change max 0 (min 1 ((r₂ - Metric.infDist (x : Space3) pairEuclideanSeam) /
    (r₂ - r₁))) = 0
  exact max_eq_left ((min_le_right _ _).trans hq)

/-- The two ACTUAL ambient neighborhood retractions give a whole-seam
local deformation; the supported cutoff then constructs standard NDR on
the SAME entire cell.  No deformation or NDR is an input to this theorem. -/
theorem actualSecondPairNDR_nonempty :
    Nonempty (ClosedNDRData (pairEuclideanCell 0) (pairEuclideanCell 1)) := by
  let K : Set Space3 := pairEuclideanCell 0
  have hSK : pairEuclideanSeam ⊆ K := inter_subset_left
  obtain ⟨V, hV, hSV, rS, hrS⟩ := pairEuclideanSeam_neighborhoodRetraction
  have hSV' : pairEuclideanSeam ⊆ V := fun x hx => hSV ⟨x, hx⟩
  obtain ⟨N, hN, hKN, rK, hrK⟩ := pairEuclideanCell_neighborhoodRetraction 0
  have hSN : pairEuclideanSeam ⊆ N := fun x hx => hKN ⟨x, hSK hx⟩
  obtain ⟨U, hU, hSU, hUV, hsegments⟩ :=
    exists_open_segment_neighborhood pairEuclideanSeam V hV hSV' rS hrS N hN hSN
  let toV : C(U, V) :=
    ⟨fun x => ⟨x.val, hUV x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let b : C(U, pairEuclideanSeam) := rS.comp toV
  have hb (s : pairEuclideanSeam) : b ⟨s.val, hSU s.property⟩ = s := hrS s
  let L : C(unitInterval × ↥(K ∩ U), N) :=
    { toFun := fun z =>
        ⟨(1 - (z.1 : ℝ)) • (z.2 : Space3) +
          (z.1 : ℝ) • (b ⟨z.2.val, z.2.property.2⟩ : Space3),
          hsegments z.1 ⟨z.2.val, z.2.property.2⟩⟩
      continuous_toFun := by
        have ht : Continuous (fun z : unitInterval × ↥(K ∩ U) => (z.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hx : Continuous (fun z : unitInterval × ↥(K ∩ U) => (z.2 : Space3)) :=
          continuous_subtype_val.comp continuous_snd
        have hb' : Continuous (fun z : unitInterval × ↥(K ∩ U) =>
            (b ⟨z.2.val, z.2.property.2⟩ : Space3)) :=
          continuous_subtype_val.comp (b.continuous.comp
            ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
        exact (((continuous_const.sub ht).smul hx).add (ht.smul hb')).subtype_mk _ }
  let H : C(unitInterval × ↥(K ∩ U), K) := rK.comp L
  have Hzero (x : ↥(K ∩ U)) : H (0, x) = ⟨x.val, x.property.1⟩ := by
    have hL : L (0, x) = (⟨x.val, hKN ⟨x.val, x.property.1⟩⟩ : N) := by
      apply Subtype.ext
      simp [L]
    change rK (L (0, x)) = ⟨x.val, x.property.1⟩
    rw [hL]
    exact hrK ⟨x.val, x.property.1⟩
  have Hone (x : ↥(K ∩ U)) : (H (1, x) : Space3) ∈ pairEuclideanSeam := by
    let s : pairEuclideanSeam := b ⟨x.val, x.property.2⟩
    have hL : L (1, x) = (⟨s.val, hKN ⟨s.val, hSK s.property⟩⟩ : N) := by
      apply Subtype.ext
      simp [L, s]
    change (rK (L (1, x)) : Space3) ∈ pairEuclideanSeam
    have hfix : rK (⟨s.val, hKN ⟨s.val, hSK s.property⟩⟩ : N) =
        (⟨s.val, hSK s.property⟩ : K) := hrK ⟨s.val, hSK s.property⟩
    have hval : (rK (L (1, x)) : Space3) = s.val :=
      congrArg (fun k : K => (k : Space3)) ((congrArg rK hL).trans hfix)
    exact hval.symm ▸ s.property
  have Hfixed (t : unitInterval) (s : pairEuclideanSeam) :
      H (t, ⟨s.val, ⟨hSK s.property, hSU s.property⟩⟩) =
        ⟨s.val, hSK s.property⟩ := by
    have hL : L (t, ⟨s.val, ⟨hSK s.property, hSU s.property⟩⟩) =
        (⟨s.val, hKN ⟨s.val, hSK s.property⟩⟩ : N) := by
      apply Subtype.ext
      change (1 - (t : ℝ)) • (s : Space3) +
        (t : ℝ) • (b ⟨s.val, hSU s.property⟩ : Space3) = (s : Space3)
      rw [hb s, ← add_smul, sub_add_cancel, one_smul]
    change rK (L (t, ⟨s.val, ⟨hSK s.property, hSU s.property⟩⟩)) =
      ⟨s.val, hSK s.property⟩
    rw [hL]
    exact hrK ⟨s.val, hSK s.property⟩
  obtain ⟨r₂, hr₂, hnear⟩ := exists_closed_seam_distance_neighborhood U hU hSU
  let r₁ : ℝ := r₂ / 2
  have hr₁ : 0 < r₁ := half_pos hr₂
  have h12 : r₁ < r₂ := half_lt_self hr₂
  let d : C(K, ℝ) := ⟨fun x => Metric.infDist (x : Space3) pairEuclideanSeam,
    (Metric.continuous_infDist_pt pairEuclideanSeam).comp continuous_subtype_val⟩
  let u : C(K, unitInterval) := seamControl r₁ hr₁
  let η : C(K, unitInterval) := seamCutoff r₁ r₂ h12
  have hη1 (x : K) (hx : d x ≤ r₁) : η x = 1 :=
    seamCutoff_one_of_infDist_le r₁ r₂ h12 x hx
  have hη0 (x : K) (hx : r₂ ≤ d x) : η x = 0 :=
    seamCutoff_zero_of_infDist_ge r₁ r₂ h12 x hx
  let A : Set (unitInterval × K) := {z | d z.2 ≤ r₂}
  let B : Set (unitInterval × K) := {z | r₂ ≤ d z.2}
  have hA : IsClosed A := isClosed_le (d.continuous.comp continuous_snd) continuous_const
  have hB : IsClosed B := isClosed_le continuous_const (d.continuous.comp continuous_snd)
  have hAU (z : unitInterval × K) (hz : z ∈ A) : (z.2 : Space3) ∈ U := hnear hz
  let scaledTime : C(unitInterval × K, unitInterval) :=
    { toFun := fun z => ⟨(z.1 : ℝ) * (η z.2 : ℝ),
        unitInterval.mul_mem z.1.property (η z.2).property⟩
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (η.continuous.comp continuous_snd))).subtype_mk _ }
  let toLocal : C(A, unitInterval × ↥(K ∩ U)) :=
    { toFun := fun z =>
        (scaledTime z.val, ⟨z.val.2.val, ⟨z.val.2.property, hAU z.val z.property⟩⟩)
      continuous_toFun := (scaledTime.continuous.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _) }
  let near : C(A, K) := H.comp toLocal
  let far : C(B, K) := ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
  have overlap (z : unitInterval × K) (hzA : z ∈ A) (hzB : z ∈ B) :
      near ⟨z, hzA⟩ = far ⟨z, hzB⟩ := by
    change H (z.1 * η z.2, ⟨z.2.val, ⟨z.2.property, hAU z hzA⟩⟩) = z.2
    rw [hη0 z.2 hzB, mul_zero]
    exact Hzero ⟨z.2.val, ⟨z.2.property, hAU z hzA⟩⟩
  let pieces : Bool → Set (unitInterval × K)
    | false => A
    | true => B
  have hpieces : ∀ q, IsClosed (pieces q) := by
    intro q
    cases q
    · exact hA
    · exact hB
  have hcover : (⋃ q, pieces q) = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro z
    rcases le_total (d z.2) r₂ with hz | hz
    · exact Set.mem_iUnion.mpr ⟨false, hz⟩
    · exact Set.mem_iUnion.mpr ⟨true, hz⟩
  let maps : ∀ q, C(pieces q, K)
    | false => near
    | true => far
  have agree : ∀ q c z (hq : z ∈ pieces q) (hc : z ∈ pieces c),
      maps q ⟨z, hq⟩ = maps c ⟨z, hc⟩ := by
    intro q c z hq hc
    cases q <;> cases c
    · rfl
    · exact overlap z hq hc
    · exact (overlap z hc hq).symm
    · rfl
  let G : C(unitInterval × K, K) := ClosedPasting.paste pieces hpieces hcover maps agree
  have near_on (z : unitInterval × K) (hz : z ∈ A) : G z = near ⟨z, hz⟩ :=
    ClosedPasting.paste_on pieces hpieces hcover maps agree false ⟨z, hz⟩
  have far_on (z : unitInterval × K) (hz : z ∈ B) : G z = far ⟨z, hz⟩ :=
    ClosedPasting.paste_on pieces hpieces hcover maps agree true ⟨z, hz⟩
  refine ⟨{ control := u
            deform := G
            control_zero_iff := ?_
            deform_zero := ?_
            deform_fixed := ?_
            deform_one := ?_ }⟩
  · intro x
    exact (seamControl_zero_iff r₁ hr₁ x).trans
      ⟨fun hs => hs.2, fun hx => ⟨x.property, hx⟩⟩
  · intro x
    by_cases hx : d x ≤ r₂
    · rw [near_on (0, x) hx]
      change H (0 * η x, ⟨x.val, ⟨x.property, hAU (0, x) hx⟩⟩) = x
      rw [zero_mul]
      exact Hzero ⟨x.val, ⟨x.property, hAU (0, x) hx⟩⟩
    · have hxB : r₂ ≤ d x := (not_le.mp hx).le
      exact far_on (0, x) hxB
  · intro x hx t
    let s : pairEuclideanSeam := ⟨x.val, ⟨x.property, hx⟩⟩
    have hxA : d x ≤ r₂ := by
      change Metric.infDist (s : Space3) pairEuclideanSeam ≤ r₂
      rw [Metric.infDist_zero_of_mem s.property]
      exact hr₂.le
    rw [near_on (t, x) hxA]
    change H (t * η x, ⟨s.val, ⟨hSK s.property, hAU (t, x) hxA⟩⟩) = x
    exact Hfixed (t * η x) s
  · intro x hx
    have hd : d x < r₁ := (seamControl_lt_one_iff r₁ hr₁ x).mp hx
    have hxA : d x ≤ r₂ := hd.le.trans h12.le
    rw [near_on (1, x) hxA]
    change (H (1 * η x, ⟨x.val, ⟨x.property, hAU (1, x) hxA⟩⟩) : Space3)
      ∈ pairEuclideanCell 1
    rw [hη1 x hd.le, mul_one]
    exact (Hone ⟨x.val, ⟨x.property, hAU (1, x) hxA⟩⟩).2

/-- The genuine one-sided NDR for the ORIGINAL complete root2 inclusion
`pairEuclideanCell 0 ∩ pairEuclideanCell 1 → pairEuclideanCell 0`.
Its entire deformation takes values in the same first whole new cell. -/
def actualSecondPairNDR :
    ClosedNDRData (pairEuclideanCell 0) (pairEuclideanCell 1) :=
  Classical.choice actualSecondPairNDR_nonempty

end RauzyN4.R148ActualSecondMacroPairNDR
