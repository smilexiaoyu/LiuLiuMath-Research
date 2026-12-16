import RauzyN4.AnnulusBandSpliceLocal

/-!
The surviving double values of the actual middle-band deletion are open
and closed in the old double-value set.  Openness is proved from the
explicit retained region, its actual inverse lift, compactness of the
original annulus, and the two-sheet bound.  No openness or new normal
structure is supplied as an extra conclusion-shaped hypothesis.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusBandSplice

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

def retainedRegion (a b : I) : Set (I × S) :=
  {q | (q.1 : ℝ) ≤ a ∨ (b : ℝ) < q.1}

theorem spliceLift_mem_retainedRegion (a b : I) (φ : S ≃ₜ S)
    (hb : (b : ℝ) < 1) (q : I × S) :
    spliceLift a b φ q ∈ retainedRegion a b := by
  by_cases hq : (q.1 : ℝ) ≤ 1 / 2
  · left
    simp only [spliceLift, dif_pos hq]
    change (a : ℝ) * (2 * (q.1 : ℝ)) ≤ a
    nlinarith [a.2.1]
  · right
    simp only [spliceLift, dif_neg hq]
    change (b : ℝ) < b + (1 - (b : ℝ)) * (2 * (q.1 : ℝ) - 1)
    have hprod := mul_pos (sub_pos.mpr hb)
      (show 0 < 2 * (q.1 : ℝ) - 1 by linarith)
    linarith

/-- Every retained old point has a concrete new source point. -/
theorem exists_spliceLift_eq_of_mem_retainedRegion (a b : I) (φ : S ≃ₜ S)
    (ha : 0 < (a : ℝ)) (hb : (b : ℝ) < 1)
    (q : I × S) (hq : q ∈ retainedRegion a b) :
    ∃ p : I × S, spliceLift a b φ p = q := by
  rcases hq with hlow | hupp
  · have hden : 0 < 2 * (a : ℝ) := by positivity
    have hlo : 0 ≤ (q.1 : ℝ) / (2 * (a : ℝ)) :=
      div_nonneg q.1.2.1 hden.le
    have hhi : (q.1 : ℝ) / (2 * (a : ℝ)) ≤ 1 / 2 :=
      (div_le_iff₀ hden).2 (by nlinarith)
    let t : I := ⟨(q.1 : ℝ) / (2 * (a : ℝ)), hlo, by linarith⟩
    refine ⟨(t, φ q.2), ?_⟩
    have ht : (t : ℝ) ≤ 1 / 2 := hhi
    simp only [spliceLift, dif_pos ht]
    apply Prod.ext
    · apply Subtype.ext
      change (a : ℝ) * (2 * ((q.1 : ℝ) / (2 * (a : ℝ)))) = (q.1 : ℝ)
      field_simp [ne_of_gt ha]
    · exact φ.symm_apply_apply q.2
  · have hden : 0 < 1 - (b : ℝ) := sub_pos.mpr hb
    let u : ℝ := ((q.1 : ℝ) - b) / (1 - (b : ℝ))
    have hu0 : 0 < u := div_pos (sub_pos.mpr hupp) hden
    have hu1 : u ≤ 1 := (div_le_iff₀ hden).2 (by linarith [q.1.2.2])
    let t : I := ⟨(u + 1) / 2, by constructor <;> linarith⟩
    have ht : ¬ (t : ℝ) ≤ 1 / 2 := by change ¬ (u + 1) / 2 ≤ 1 / 2; linarith
    refine ⟨(t, q.2), ?_⟩
    simp only [spliceLift, dif_neg ht]
    apply Prod.ext
    · apply Subtype.ext
      change (b : ℝ) + (1 - (b : ℝ)) * (2 * ((u + 1) / 2) - 1) = (q.1 : ℝ)
      dsimp [u]
      field_simp [ne_of_gt hden]
      <;> ring
    · rfl

theorem retainedRegion_mem_nhds_of_not_mem_seam
    (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z))
    (q : I × S) (hq : q ∈ retainedRegion a b)
    (hnot : H q ∉ Set.range (fun z => H (b, z))) :
    retainedRegion a b ∈ 𝓝 q := by
  have hne : (q.1 : ℝ) ≠ a := by
    intro ht
    apply hnot
    refine ⟨φ q.2, ?_⟩
    change H (b, φ q.2) = H q
    rw [← hpair (φ q.2), φ.symm_apply_apply]
    exact congrArg H (Prod.ext (Subtype.ext ht).symm rfl)
  let V : Set (I × S) := {p | (p.1 : ℝ) < a ∨ (b : ℝ) < p.1}
  have hVo : IsOpen V :=
    (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).union
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))
  have hqV : q ∈ V := hq.elim (fun h => Or.inl (lt_of_le_of_ne h hne)) Or.inr
  exact Filter.mem_of_superset (hVo.mem_nhds hqV)
    (fun p hp => hp.elim (fun h => Or.inl h.le) Or.inr)

variable [CompactSpace S] [T2Space X]

/-- Openness of the actual surviving double set is derived from the
explicit splice, not requested as a normality assumption. -/
theorem doublePointSet_splice_mem_nhdsWithin
    (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (hcard : ∀ y, (univ ∩ H ⁻¹' {y}).encard ≤ 2)
    (hfiber : ∀ z, ∀ q : I × S, H q = H (b, z) →
      q = (a, φ.symm z) ∨ q = (b, z)) :
    ∀ y ∈ doublePointSet (spliceMap H a b φ hpair) univ,
      doublePointSet (spliceMap H a b φ hpair) univ ∈
        𝓝[doublePointSet H univ] y := by
  apply doublePointSet_mem_nhdsWithin_of_pullback
    (P := univ) (Q := univ) (O := retainedRegion a b)
    (S := Set.range (fun z => H (b, z)))
    (r := spliceLift a b φ) isCompact_univ H.continuous.continuousOn hcard
  · exact fun _ _ => mem_univ _
  · exact fun q _ => (spliceMap_apply H a b φ hpair q).symm
  · exact (spliceLift_injective a b φ ha hab hb).injOn
  · exact fun q _ => spliceLift_mem_retainedRegion a b φ hb q
  · intro q hq hnot
    exact mem_nhdsWithin_of_mem_nhds
      (retainedRegion_mem_nhds_of_not_mem_seam H a b φ hpair q hq hnot)
  · intro q hq _
    obtain ⟨p, hp⟩ := exists_spliceLift_eq_of_mem_retainedRegion a b φ ha hb q hq
    exact ⟨p, mem_univ _, hp⟩
  · exact (isCompact_range (H.continuous.comp
      (continuous_const.prodMk continuous_id))).isClosed
  · exact disjoint_left.mpr (fun _ hy hseam =>
      (doublePointSet_splice_subset_sdiff_seam H a b φ hpair ha hab hb hfiber hy).2 hseam)

/-- The actual surviving singular values form a clopen subset of the
old singular values.  This is the topological input needed for finite
branch descent, stronger than strict set inclusion alone. -/
theorem isClopen_preimage_doublePointSet_splice
    (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (hloc : IsLocallyInjective H)
    (hcard : ∀ y, (univ ∩ H ⁻¹' {y}).encard ≤ 2)
    (hfiber : ∀ z, ∀ q : I × S, H q = H (b, z) →
      q = (a, φ.symm z) ∨ q = (b, z))
    (hrest : IsClosed (doublePointSet H univ \ Set.range (fun z => H (b, z)))) :
    IsClopen (((↑) : doublePointSet H univ → X) ⁻¹'
      doublePointSet (spliceMap H a b φ hpair) univ) := by
  have hnew := splice_isLocallyInjective H a b φ hpair ha hab hb hloc hfiber hrest
  have hnew' : IsLocallyInjective
      (univ.domRestrict (spliceMap H a b φ hpair)) := by
    intro q
    obtain ⟨U, hU, hq, hinj⟩ := hnew q.val
    refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hq, ?_⟩
    intro p hp r hr heq
    exact Subtype.ext (hinj hp hr heq)
  have hc := isCompact_doublePointSet_of_isLocallyInjective isCompact_univ
    (spliceMap H a b φ hpair).continuous.continuousOn hnew'
  refine ⟨hc.isClosed.preimage continuous_subtype_val, ?_⟩
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact preimage_coe_mem_nhds_subtype.mpr
    (doublePointSet_splice_mem_nhdsWithin H a b φ hpair ha hab hb hcard hfiber y hy)

end RauzyN4.AnnulusBandSplice
