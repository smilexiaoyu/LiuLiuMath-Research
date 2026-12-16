import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic

/-!
An actual global open collar can be restricted to an arbitrary open set.
Distance to the complement of its open source preimage supplies a continuous
positive width.  No containment of the whole original zero section in the
open set is assumed.  All maps and their open-embedding proofs are built.
-/

noncomputable section
open Set Metric Topology
open scoped ContinuousMap

namespace RauzyN4.BingOpenBicollarRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem exists_positive_source_width
    {S X : Type*} [MetricSpace S] [TopologicalSpace X]
    (e : S → X) (c : S × ℝ → X) (hc : Continuous c)
    (hzero : ∀ s, c (s, 0) = e s) {U : Set X} (hU : IsOpen U) :
    ∃ w : C(↥(e ⁻¹' U), ℝ), (∀ s, 0 < w s) ∧
      ∀ (s : ↥(e ⁻¹' U)) (t : ↥(Ioo (-1 : ℝ) 1)), c (s, w s * (t : ℝ)) ∈ U := by
  classical
  let O : Set (S × ℝ) := c ⁻¹' U
  have hO : IsOpen O := hU.preimage hc
  have hbase (s : ↥(e ⁻¹' U)) : ((s : S), (0 : ℝ)) ∈ O := by
    change c ((s : S), 0) ∈ U
    rw [hzero]
    exact s.property
  by_cases hne : Oᶜ.Nonempty
  · let w : C(↥(e ⁻¹' U), ℝ) :=
      ⟨fun s => infDist ((s : S), (0 : ℝ)) Oᶜ / 2,
        ((continuous_infDist_pt Oᶜ).comp
          (continuous_subtype_val.prodMk continuous_const)).div_const 2⟩
    have hw (s : ↥(e ⁻¹' U)) : 0 < w s := by
      have hp : 0 < infDist ((s : S), (0 : ℝ)) Oᶜ :=
        (hO.isClosed_compl.notMem_iff_infDist_pos hne).mp (not_not.mpr (hbase s))
      exact div_pos hp (by norm_num)
    refine ⟨w, hw, ?_⟩
    intro s t
    by_contra hout
    have hmem : ((s : S), w s * (t : ℝ)) ∈ Oᶜ := hout
    have hle : infDist ((s : S), (0 : ℝ)) Oᶜ ≤
        dist (((s : S), (0 : ℝ)) : S × ℝ) ((s : S), w s * (t : ℝ)) :=
      infDist_le_dist_of_mem hmem
    have habs : |(t : ℝ)| < 1 := abs_lt.mpr t.property
    have hprod : |w s * (t : ℝ)| < w s := by
      rw [abs_mul, abs_of_pos (hw s)]
      simpa only [mul_one] using mul_lt_mul_of_pos_left habs (hw s)
    have hd : dist (((s : S), (0 : ℝ)) : S × ℝ)
        ((s : S), w s * (t : ℝ)) < w s := by
      simpa only [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg,
        max_eq_right (abs_nonneg (w s * (t : ℝ)))] using hprod
    have hp := hw s
    change 0 < infDist ((s : S), (0 : ℝ)) Oᶜ / 2 at hp
    change dist (((s : S), (0 : ℝ)) : S × ℝ)
      ((s : S), w s * (t : ℝ)) < infDist ((s : S), (0 : ℝ)) Oᶜ / 2 at hd
    linarith
  · refine ⟨ContinuousMap.const _ 1, fun _ => by norm_num, ?_⟩
    intro s t
    by_contra hout
    exact hne ⟨((s : S), (1 : ℝ) * (t : ℝ)), hout⟩

private theorem exists_open_restriction
    {S X : Type*} [MetricSpace S] [TopologicalSpace X]
    (e : S → X) (c : S × ℝ → X) (hc : IsOpenEmbedding c)
    (hzero : ∀ s, c (s, 0) = e s) {U : Set X} (hU : IsOpen U) :
    ∃ rho : ↥(e ⁻¹' U) × ℝ → ↥U,
      IsOpenEmbedding rho ∧ (∀ s, (rho (s, 0) : X) = e s) ∧
      range (fun z => (rho z : X)) ⊆ range c := by
  classical
  have he : Continuous e := by
    have heq : (fun s => c (s, (0 : ℝ))) = e := funext hzero
    rw [← heq]
    exact hc.continuous.comp (continuous_id.prodMk continuous_const)
  let L : Set S := e ⁻¹' U
  have hL : IsOpen L := hU.preimage he
  obtain ⟨w, hw, hwidth⟩ := exists_positive_source_width e c hc.continuous hzero hU
  let scale : (L × ℝ) ≃ₜ (L × ℝ) :=
    { toFun := fun p => (p.1, w p.1 * p.2)
      invFun := fun p => (p.1, p.2 / w p.1)
      left_inv := by
        intro p
        apply Prod.ext
        · rfl
        · change (w p.1 * p.2) / w p.1 = p.2
          field_simp [(hw p.1).ne']
      right_inv := by
        intro p
        apply Prod.ext
        · rfl
        · change w p.1 * (p.2 / w p.1) = p.2
          field_simp [(hw p.1).ne']
      continuous_toFun := continuous_fst.prodMk
        ((w.continuous.comp continuous_fst).mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.div (w.continuous.comp continuous_fst) fun p => (hw p.1).ne') }
  let j : L × ↥(Ioo (-1 : ℝ) 1) → L × ℝ := Prod.map id Subtype.val
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  let inclusion : L × ℝ → S × ℝ := Prod.map Subtype.val id
  have hinclusion : IsOpenEmbedding inclusion :=
    hL.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let k : L × ↥(Ioo (-1 : ℝ) 1) → S × ℝ := inclusion ∘ scale ∘ j
  have hk : IsOpenEmbedding k := hinclusion.comp (scale.isOpenEmbedding.comp hj)
  have hinside (p : L × ↥(Ioo (-1 : ℝ) 1)) : c (k p) ∈ U := hwidth p.1 p.2
  let raw : L × ↥(Ioo (-1 : ℝ) 1) → ↥U := fun p => ⟨c (k p), hinside p⟩
  have hraw : IsOpenEmbedding raw :=
    IsOpenEmbedding.of_isEmbedding_isOpenMap
      ((hc.comp hk).isEmbedding.codRestrict U _)
      ((hc.comp hk).isOpenMap.codRestrict _)
  let psi : (L × ℝ) ≃ₜ (L × ↥(Ioo (-1 : ℝ) 1)) :=
    (Homeomorph.refl L).prodCongr (orderIsoIooNegOneOne ℝ).toHomeomorph
  refine ⟨raw ∘ psi, hraw.comp psi.isOpenEmbedding, ?_, ?_⟩
  · intro s
    have hpsi : psi (s, 0) = (s, ⟨0, by norm_num⟩) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change ((orderIsoIooNegOneOne ℝ 0 : Ioo (-1 : ℝ) 1) : ℝ) = 0
        rw [orderIsoIooNegOneOne]
        change (0 : ℝ) / (1 + |(0 : ℝ)|) = 0
        norm_num
    change c (k (psi (s, 0))) = e s
    rw [hpsi]
    change c ((s : S), w s * 0) = e s
    rw [mul_zero, hzero]
  · rintro x ⟨z, rfl⟩
    exact ⟨k (psi z), rfl⟩

/-- Restrict a genuine global open bicollar to an arbitrary ambient open
set.  The new whole source is the literal intersection S intersect U;
its complete product with the real line embeds openly into U, agrees
pointwise with the original zero section, and stays in the original
collar image.  No assumption S subset U is made. -/
theorem exists_open_bicollar_on_intersection
    {X : Type*} [MetricSpace X] (S U : Set X) (hU : IsOpen U)
    (c : ↥S × ℝ → X) (hc : IsOpenEmbedding c)
    (hzero : ∀ s : ↥S, c (s, 0) = (s : X)) :
    ∃ rho : ↥(S ∩ U) × ℝ → ↥U,
      IsOpenEmbedding rho ∧
      (∀ s : ↥(S ∩ U), (rho (s, 0) : X) = (s : X)) ∧
      range (fun z => (rho z : X)) ⊆ range c := by
  classical
  obtain ⟨g, hg, hzeroG, hrange⟩ :=
    exists_open_restriction (Subtype.val : S → X) c hc hzero hU
  let source : ↥(S ∩ U) ≃ₜ ↥((Subtype.val : S → X) ⁻¹' U) :=
    { toFun := fun s => ⟨⟨s, s.property.1⟩, s.property.2⟩
      invFun := fun s => ⟨(s.val : X), s.val.property, s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let product := source.prodCongr (Homeomorph.refl ℝ)
  refine ⟨g ∘ product, hg.comp product.isOpenEmbedding, ?_, ?_⟩
  · intro s
    exact hzeroG (source s)
  · rintro x ⟨z, rfl⟩
    exact hrange ⟨product z, rfl⟩

end RauzyN4.BingOpenBicollarRestriction
