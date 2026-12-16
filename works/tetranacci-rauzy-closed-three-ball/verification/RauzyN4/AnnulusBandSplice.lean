import RauzyN4.PinnedLoopCompatible
import Mathlib.Topology.Homotopy.Basic

/-!
Actual middle-band deletion for a parametrized singular annulus.  The new
continuous map is constructed explicitly, keeps the late end pointwise,
and has no new double values.  If an identified pair of level circles is
the entire old fiber over its image, that whole double circle disappears.

This is a surgery lemma, not an annulus-embedding theorem.  It does not
assume or assert that arbitrary double circles already have these level
coordinates, nor that the new map has a normal PL crossing structure.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusBandSplice

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v
variable {S : Type u} {X : Type v} [TopologicalSpace S] [TopologicalSpace X]

private def leftTime (a t : I) : I :=
  ⟨(a : ℝ) * (t : ℝ), mul_nonneg a.2.1 t.2.1,
    (mul_le_mul_of_nonneg_left t.2.2 a.2.1).trans (by simpa using a.2.2)⟩

private def rightTime (b t : I) : I :=
  ⟨(b : ℝ) + (1 - (b : ℝ)) * (t : ℝ), by
    constructor
    · exact add_nonneg b.2.1 (mul_nonneg (sub_nonneg.mpr b.2.2) t.2.1)
    · nlinarith [b.2.1, b.2.2, t.2.1, t.2.2]⟩

@[simp] private theorem leftTime_zero (a : I) : leftTime a 0 = 0 := by
  apply Subtype.ext
  simp [leftTime]

@[simp] private theorem leftTime_one (a : I) : leftTime a 1 = a := by
  apply Subtype.ext
  simp [leftTime]

@[simp] private theorem rightTime_zero (b : I) : rightTime b 0 = b := by
  apply Subtype.ext
  simp [rightTime]

@[simp] private theorem rightTime_one (b : I) : rightTime b 1 = 1 := by
  apply Subtype.ext
  simp [rightTime]

private def levelMap (H : C(I × S, X)) (t : I) : C(S, X) :=
  ⟨fun z => H (t, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

private def firstPiece (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z)) :
    ContinuousMap.Homotopy ((levelMap H 0).comp (φ.symm : C(S, S)))
      (levelMap H b) where
  toFun q := H (leftTime a q.1, φ.symm q.2)
  continuous_toFun := H.continuous.comp
    (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (φ.symm.continuous.comp continuous_snd))
  map_zero_left z := by simp [levelMap]
  map_one_left z := by simpa [levelMap] using hpair z

private def secondPiece (H : C(I × S, X)) (b : I) :
    ContinuousMap.Homotopy (levelMap H b) (levelMap H 1) where
  toFun q := H (rightTime b q.1, q.2)
  continuous_toFun := H.continuous.comp
    (((continuous_const.add
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk
      continuous_snd)
  map_zero_left z := by simp [levelMap]
  map_one_left z := by simp [levelMap]

/-- The actual map obtained by discarding the middle band. -/
def spliceMap (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z)) : C(I × S, X) :=
  ((firstPiece H a b φ hpair).trans (secondPiece H b)).toContinuousMap

/-- The retained old source point corresponding to each new source point.
The lower circle represents the seam; the upper circle is omitted. -/
def spliceLift (a b : I) (φ : S ≃ₜ S) (q : I × S) : I × S :=
  if h : (q.1 : ℝ) ≤ 1 / 2 then
    (leftTime a ⟨2 * q.1,
      (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨q.1.2.1, h⟩⟩, φ.symm q.2)
  else
    (rightTime b ⟨2 * q.1 - 1,
      unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, q.1.2.2⟩⟩, q.2)

theorem spliceMap_apply (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z)) (q : I × S) :
    spliceMap H a b φ hpair q = H (spliceLift a b φ q) := by
  change ((firstPiece H a b φ hpair).trans (secondPiece H b)) q = _
  rw [ContinuousMap.Homotopy.trans_apply]
  unfold spliceLift
  split_ifs <;> rfl

@[simp] theorem spliceMap_zero (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z)) (z : S) :
    spliceMap H a b φ hpair (0, z) = H (0, φ.symm z) := by
  exact ((firstPiece H a b φ hpair).trans (secondPiece H b)).apply_zero z

@[simp] theorem spliceMap_one (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z)) (z : S) :
    spliceMap H a b φ hpair (1, z) = H (1, z) := by
  exact ((firstPiece H a b φ hpair).trans (secondPiece H b)).apply_one z

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem spliceLift_half (a b : I) (φ : S ≃ₜ S) (z : S) :
    spliceLift a b φ (half, z) = (a, φ.symm z) := by
  simp only [spliceLift, half, le_refl, ↓reduceDIte]
  apply Prod.ext
  · apply Subtype.ext
    simp [leftTime]
  · rfl

@[simp] theorem spliceLift_zero (a b : I) (φ : S ≃ₜ S) (z : S) :
    spliceLift a b φ (0, z) = (0, φ.symm z) := by
  simp [spliceLift, leftTime]

@[simp] theorem spliceLift_one (a b : I) (φ : S ≃ₜ S) (z : S) :
    spliceLift a b φ (1, z) = (1, z) := by
  norm_num [spliceLift, rightTime]

theorem spliceLift_injective (a b : I) (φ : S ≃ₜ S)
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1) :
    Function.Injective (spliceLift a b φ) := by
  intro p q hpq
  have hfst := congrArg (fun r : I × S => (r.1 : ℝ)) hpq
  have hsnd := congrArg (fun r : I × S => r.2) hpq
  by_cases hp : (p.1 : ℝ) ≤ 1 / 2 <;>
    by_cases hq : (q.1 : ℝ) ≤ 1 / 2
  · simp only [spliceLift, dif_pos hp, dif_pos hq, leftTime] at hfst hsnd
    apply Prod.ext
    · apply Subtype.ext
      nlinarith
    · exact φ.symm.injective hsnd
  · simp only [spliceLift, dif_pos hp, dif_neg hq, leftTime, rightTime] at hfst hsnd
    have hl : (a : ℝ) * (2 * (p.1 : ℝ)) ≤ a := by
      nlinarith
    have hr : (b : ℝ) < b + (1 - (b : ℝ)) * (2 * (q.1 : ℝ) - 1) := by
      have := mul_pos (sub_pos.mpr hb) (show 0 < 2 * (q.1 : ℝ) - 1 by linarith)
      linarith
    linarith
  · simp only [spliceLift, dif_neg hp, dif_pos hq, leftTime, rightTime] at hfst hsnd
    have hl : (a : ℝ) * (2 * (q.1 : ℝ)) ≤ a := by
      nlinarith
    have hr : (b : ℝ) < b + (1 - (b : ℝ)) * (2 * (p.1 : ℝ) - 1) := by
      have := mul_pos (sub_pos.mpr hb) (show 0 < 2 * (p.1 : ℝ) - 1 by linarith)
      linarith
    linarith
  · simp only [spliceLift, dif_neg hp, dif_neg hq, rightTime] at hfst hsnd
    apply Prod.ext
    · apply Subtype.ext
      nlinarith
    · exact hsnd

theorem spliceLift_ne_upper (a b : I) (φ : S ≃ₜ S)
    (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (q : I × S) (z : S) : spliceLift a b φ q ≠ (b, z) := by
  intro heq
  have hfst := congrArg (fun r : I × S => (r.1 : ℝ)) heq
  by_cases hq : (q.1 : ℝ) ≤ 1 / 2
  · simp only [spliceLift, dif_pos hq, leftTime] at hfst
    have : (a : ℝ) * (2 * (q.1 : ℝ)) ≤ a := by nlinarith [a.2.1]
    linarith
  · simp only [spliceLift, dif_neg hq, rightTime] at hfst
    have := mul_pos (sub_pos.mpr hb) (show 0 < 2 * (q.1 : ℝ) - 1 by linarith)
    linarith

/-- New interior points are represented by old interior points, and the
two boundary levels are exactly preserved. -/
theorem spliceLift_boundary_iff (a b : I) (φ : S ≃ₜ S)
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (q : I × S) :
    (spliceLift a b φ q).1 = 0 ∨ (spliceLift a b φ q).1 = 1 ↔
      q.1 = 0 ∨ q.1 = 1 := by
  constructor
  · rintro (hzero | hone)
    · have heq : spliceLift a b φ q =
          spliceLift a b φ (0, φ (spliceLift a b φ q).2) := by
        rw [spliceLift_zero, φ.symm_apply_apply]
        exact Prod.ext hzero rfl
      exact Or.inl (congrArg Prod.fst (spliceLift_injective a b φ ha hab hb heq))
    · have heq : spliceLift a b φ q =
          spliceLift a b φ (1, (spliceLift a b φ q).2) := by
        rw [spliceLift_one]
        exact Prod.ext hone rfl
      exact Or.inr (congrArg Prod.fst (spliceLift_injective a b φ ha hab hb heq))
  · rcases q with ⟨t, z⟩
    rintro (rfl | rfl) <;> simp

/-- Exact relative-boundary control survives the actual surgery. -/
theorem spliceMap_boundary_iff (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (B : Set X) (hB : ∀ q : I × S, H q ∈ B ↔ q.1 = 0 ∨ q.1 = 1)
    (q : I × S) :
    spliceMap H a b φ hpair q ∈ B ↔ q.1 = 0 ∨ q.1 = 1 := by
  rw [spliceMap_apply, hB]
  exact spliceLift_boundary_iff a b φ ha hab hb q

/-- The surgery cannot create a new double value. -/
theorem doublePointSet_splice_subset (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1) :
    doublePointSet (spliceMap H a b φ hpair) univ ⊆ doublePointSet H univ := by
  rintro y ⟨p, _, q, _, hpq, hpy, hqy⟩
  refine ⟨spliceLift a b φ p, mem_univ _, spliceLift a b φ q, mem_univ _, ?_, ?_, ?_⟩
  · exact fun heq => hpq (spliceLift_injective a b φ ha hab hb heq)
  · exact (spliceMap_apply H a b φ hpair p).symm.trans hpy
  · exact (spliceMap_apply H a b φ hpair q).symm.trans hqy

/-- A whole identified double circle disappears when it has exactly the
two prescribed old sheets and no additional preimages. -/
theorem seam_not_mem_doublePointSet_splice (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (z : S)
    (hfiber : ∀ q : I × S, H q = H (b, z) →
      q = (a, φ.symm z) ∨ q = (b, z)) :
    H (b, z) ∉ doublePointSet (spliceMap H a b φ hpair) univ := by
  have hsingle : ∀ q : I × S, spliceMap H a b φ hpair q = H (b, z) →
      q = (half, z) := by
    intro q hq
    have hold : H (spliceLift a b φ q) = H (b, z) :=
      (spliceMap_apply H a b φ hpair q).symm.trans hq
    rcases hfiber _ hold with hlow | hupp
    · apply spliceLift_injective a b φ ha hab hb
      exact hlow.trans (spliceLift_half a b φ z).symm
    · exact False.elim (spliceLift_ne_upper a b φ hab hb q z hupp)
  rintro ⟨p, _, q, _, hpq, hpy, hqy⟩
  exact hpq ((hsingle p hpy).trans (hsingle q hqy).symm)

theorem doublePointSet_splice_subset_sdiff_seam (H : C(I × S, X)) (a b : I)
    (φ : S ≃ₜ S) (hpair : ∀ z, H (a, φ.symm z) = H (b, z))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (hfiber : ∀ z, ∀ q : I × S, H q = H (b, z) →
      q = (a, φ.symm z) ∨ q = (b, z)) :
    doublePointSet (spliceMap H a b φ hpair) univ ⊆
      doublePointSet H univ \ Set.range (fun z => H (b, z)) := by
  intro y hy
  refine ⟨doublePointSet_splice_subset H a b φ hpair ha hab hb hy, ?_⟩
  rintro ⟨z, rfl⟩
  exact seam_not_mem_doublePointSet_splice H a b φ hpair ha hab hb z (hfiber z) hy

theorem doublePointSet_splice_ssubset [Nonempty S] (H : C(I × S, X)) (a b : I)
    (φ : S ≃ₜ S) (hpair : ∀ z, H (a, φ.symm z) = H (b, z))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (hfiber : ∀ z, ∀ q : I × S, H q = H (b, z) →
      q = (a, φ.symm z) ∨ q = (b, z)) :
    doublePointSet (spliceMap H a b φ hpair) univ ⊂ doublePointSet H univ := by
  refine ⟨doublePointSet_splice_subset H a b φ hpair ha hab hb, ?_⟩
  intro hreverse
  let z : S := Classical.choice ‹Nonempty S›
  have hmem : H (b, z) ∈ doublePointSet H univ := by
    refine ⟨(a, φ.symm z), mem_univ _, (b, z), mem_univ _, ?_, hpair z, rfl⟩
    intro heq
    have heq' := congrArg (fun r : I × S => (r.1 : ℝ)) heq
    exact (ne_of_lt hab) heq'
  exact seam_not_mem_doublePointSet_splice H a b φ hpair ha hab hb z (hfiber z)
    (hreverse hmem)

end RauzyN4.AnnulusBandSplice
