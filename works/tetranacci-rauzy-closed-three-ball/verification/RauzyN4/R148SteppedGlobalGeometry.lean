import RauzyN4.BingRelativeFaceGeometry
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Pi.Interval
import Mathlib.Topology.Compactness.LocallyFinite
set_option Elab.async false

/- BEGIN R148SteppedSurfaceOnto -/
section OriginR148SteppedSurfaceOnto
/-!
Every affine line in the Perron direction meets the actual closed-facet
stepped surface. A backward scan through unit cubes decreases the original
integer-base height by at least the minimum of the four positive weights.
At a simultaneous crossing one maximizing coordinate is processed at a
time; both incident closed cubes contain the exact crossing point.
-/

noncomputable section

open Set

namespace RauzyN4.R148SteppedSurfaceOnto

open R148SteppedSurfaceProjection Coloured

set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem perron_coordinate_pos (i : Fin 4) : 0 < perron i := by
  have hb : 0 < b := b_pos
  fin_cases i <;> norm_num [perron] <;> positivity

private def linePoint (y : R4) (t : ℝ) : R4 := y + t • perron

private def InClosedCube (z : Z4) (x : R4) : Prop :=
  ∀ k, (z k : ℝ) ≤ x k ∧ x k ≤ (z k : ℝ) + 1

private def previous (z : Z4) (i : Fin 4) : Z4 :=
  fun k => z k - if k = i then 1 else 0

private theorem height_previous (z : Z4) (i : Fin 4) :
    height (previous z i) = height z - R148SteppedSurfaceProjection.weight i := by
  calc
    height (previous z i) =
        ∑ k : Fin 4, (R148SteppedSurfaceProjection.weight k * (z k : ℝ) - if k = i then R148SteppedSurfaceProjection.weight i else 0) := by
      rw [height_eq_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i
      · subst k
        simp [previous, mul_sub]
      · simp [previous, hk]
    _ = height z - R148SteppedSurfaceProjection.weight i := by
      simp [Finset.sum_sub_distrib, height_eq_sum]

private theorem line_scan (y : R4) (c : ℝ) (hc : 0 < c)
    (small : ∀ k, c ≤ R148SteppedSurfaceProjection.weight k) (n : ℕ) :
    ∀ (z : Z4) (t : ℝ), 0 ≤ height z → height z < (n : ℝ) * c →
      InClosedCube z (linePoint y t) → ∃ s : ℝ, linePoint y s ∈ surface := by
  classical
  induction n with
  | zero =>
    intro z t hz hn _
    exact False.elim ((not_lt_of_ge hz) (by simpa only [Nat.cast_zero, zero_mul] using hn))
  | succ n ih =>
    intro z t hz hn inCube
    let entry (k : Fin 4) : ℝ := ((z k : ℝ) - y k) / perron k
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      entry Finset.univ_nonempty
    let s : ℝ := entry i
    have hs : s ≤ t := by
      apply (div_le_iff₀ (perron_coordinate_pos i)).mpr
      have hzi := (inCube i).1
      change (z i : ℝ) ≤ y i + t * perron i at hzi
      linarith
    have inHere : InClosedCube z (linePoint y s) := by
      intro k
      constructor
      · have bound : ((z k : ℝ) - y k) / perron k ≤ s := hi k (Finset.mem_univ k)
        have h := (div_le_iff₀ (perron_coordinate_pos k)).mp bound
        change (z k : ℝ) ≤ y k + s * perron k
        linarith
      · apply le_trans _ (inCube k).2
        change y k + s * perron k ≤ y k + t * perron k
        linarith [mul_le_mul_of_nonneg_right hs (perron_coordinate_pos k).le]
    have hit : linePoint y s i = (z i : ℝ) := by
      change y i + (((z i : ℝ) - y i) / perron i) * perron i = (z i : ℝ)
      rw [div_mul_cancel₀ _ (perron_coordinate_pos i).ne']
      ring
    by_cases low : height z < R148SteppedSurfaceProjection.weight i
    · exact ⟨s, z, i, ⟨hz, low⟩, inHere, hit⟩
    · have prevNonneg : 0 ≤ height (previous z i) := by
        rw [height_previous]
        exact sub_nonneg.mpr (le_of_not_gt low)
      have prevBound : height (previous z i) < (n : ℝ) * c := by
        rw [height_previous]
        rw [Nat.cast_succ, add_mul, one_mul] at hn
        linarith [small i]
      apply ih (previous z i) s prevNonneg prevBound
      intro k
      by_cases hk : k = i
      · subst k
        rw [hit]
        simp [previous] <;> linarith
      · simpa [previous, hk] using inHere k

/-- The weighted-floor scan on every actual Perron fiber. -/
theorem exists_perron_translate_mem_surface (y : R4) :
    ∃ t : ℝ, y + t • perron ∈ surface := by
  classical
  let enter (k : Fin 4) : ℝ := -y k / perron k
  obtain ⟨i, _, maxAt⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    enter Finset.univ_nonempty
  let t := enter i
  have nonnegative (k : Fin 4) : 0 ≤ linePoint y t k := by
    have h : -y k / perron k ≤ t := maxAt k (Finset.mem_univ k)
    have hh := (div_le_iff₀ (perron_coordinate_pos k)).mp h
    change 0 ≤ y k + t * perron k
    linarith
  let z : Z4 := fun k => ⌊linePoint y t k⌋
  have nonnegativeZ (k : Fin 4) : 0 ≤ z k := Int.floor_nonneg.mpr (nonnegative k)
  have hz : 0 ≤ height z := by
    rw [height_eq_sum]
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (weight_pos k).le (by exact_mod_cast nonnegativeZ k)
  have inside : InClosedCube z (linePoint y t) := fun k =>
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  obtain ⟨j, _, minAt⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4))
    R148SteppedSurfaceProjection.weight Finset.univ_nonempty
  obtain ⟨n, hn⟩ := exists_nat_gt (height z / R148SteppedSurfaceProjection.weight j)
  exact line_scan y (R148SteppedSurfaceProjection.weight j) (weight_pos j) (fun k => minAt k (Finset.mem_univ k))
    n z t hz ((div_lt_iff₀ (weight_pos j)).mp hn) inside

/-- The original projected stepped surface covers the whole original stable plane. -/
theorem projection_image_surface : P '' surface = stablePlane := by
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩
    exact total_P x
  · intro hy
    obtain ⟨t, hit⟩ := exists_perron_translate_mem_surface y
    refine ⟨y + t • perron, hit, ?_⟩
    rw [P_add, P_smul, P_perron, smul_zero, add_zero, P_eq_self hy]

end RauzyN4.R148SteppedSurfaceOnto
end
end OriginR148SteppedSurfaceOnto
/- END R148SteppedSurfaceOnto -/


/- BEGIN R148SteppedSurfaceHomeomorph -/
section OriginR148SteppedSurfaceHomeomorph
/-!
The inverse projection has a global Lipschitz bound. If two lifted points
had a larger separation in the Perron direction than the projected errors
allow, all four coordinate differences would have the same strict sign.
The original incomparability theorem rules that out.
-/

noncomputable section

open Set

namespace RauzyN4.R148SteppedSurfaceHomeomorph

open R148SteppedSurfaceProjection R148SteppedSurfaceOnto

set_option autoImplicit false
set_option maxHeartbeats 2200000

private theorem total_difference_upper {x y : R4} (hx : x ∈ surface) (hy : y ∈ surface)
    {m : ℝ} (hm : 0 < m) (hmin : ∀ k, m ≤ perron k) :
    (total x - total y) * m ≤ ‖P x - P y‖ := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≤ y k := by
    by_contra! h
    exact surface_not_strictly_below hy hx h
  have coordinate : (P x - P y) k =
      (x k - y k) - (total x - total y) * perron k := by
    simp only [P, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have bound : -((P x - P y) k) ≤ ‖P x - P y‖ :=
    (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (P x - P y) k)
  by_cases hd : 0 ≤ total x - total y
  · have p := mul_le_mul_of_nonneg_left (hmin k) hd
    linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) hm.le).trans (norm_nonneg _)

theorem surface_dist_le_projected :
    ∃ K : NNReal, ∀ x ∈ surface, ∀ y ∈ surface, dist x y ≤ (K : ℝ) * dist (P x) (P y) := by
  classical
  obtain ⟨i, _, minimum⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4))
    perron Finset.univ_nonempty
  let m := perron i
  have hm : 0 < m := perron_coordinate_pos i
  have hmin (k : Fin 4) : m ≤ perron k := minimum k (Finset.mem_univ k)
  let K : NNReal := ⟨1 + ‖perron‖ / m, by positivity⟩
  refine ⟨K, ?_⟩
  intro x hx y hy
  have upper := (le_div_iff₀ hm).mpr (total_difference_upper hx hy hm hmin)
  have rev := (le_div_iff₀ hm).mpr (total_difference_upper hy hx hm hmin)
  rw [norm_sub_rev (P y) (P x)] at rev
  have absBound : |total x - total y| ≤ ‖P x - P y‖ / m :=
    abs_le.mpr ⟨by linarith, upper⟩
  have decomp : x - y = (P x - P y) + (total x - total y) • perron := by
    funext k
    simp only [P, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, dist_eq_norm, decomp]
  calc
    ‖(P x - P y) + (total x - total y) • perron‖ ≤
        ‖P x - P y‖ + |total x - total y| * ‖perron‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_add_le (P x - P y) ((total x - total y) • perron)
    _ ≤ ‖P x - P y‖ + (‖P x - P y‖ / m) * ‖perron‖ := by
      linarith [mul_le_mul_of_nonneg_right absBound (norm_nonneg perron)]
    _ = (K : ℝ) * ‖P x - P y‖ := by
      change ‖P x - P y‖ + (‖P x - P y‖ / m) * ‖perron‖ =
        (1 + ‖perron‖ / m) * ‖P x - P y‖
      ring

def onSurface (x : surface) : stablePlane := ⟨P x.val, total_P x.val⟩

theorem onSurface_bijective : Function.Bijective onSurface := by
  constructor
  · intro x y e
    exact Subtype.ext (projection_injOn_surface x.property y.property (congrArg Subtype.val e))
  · intro y
    obtain ⟨x, hx, heq⟩ := projection_image_surface.symm.subset y.property
    exact ⟨⟨x, hx⟩, Subtype.ext heq⟩

def projectionEquiv : surface ≃ stablePlane := Equiv.ofBijective onSurface onSurface_bijective

theorem projectionEquiv_symm_value (y : stablePlane) :
    P (projectionEquiv.symm y).val = y.val :=
  congrArg Subtype.val (projectionEquiv.apply_symm_apply y)

theorem inverse_lipschitz : ∃ K : NNReal, LipschitzWith K projectionEquiv.symm := by
  obtain ⟨K, bound⟩ := surface_dist_le_projected
  refine ⟨K, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  change dist (projectionEquiv.symm x).val (projectionEquiv.symm y).val ≤
    (K : ℝ) * dist x.val y.val
  simpa only [projectionEquiv_symm_value] using
    bound (projectionEquiv.symm x).val (projectionEquiv.symm x).property
      (projectionEquiv.symm y).val (projectionEquiv.symm y).property

def projectionHomeomorph : surface ≃ₜ stablePlane where
  toEquiv := projectionEquiv
  continuous_toFun := (continuous_P.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := inverse_lipschitz.choose_spec.continuous

theorem projectionHomeomorph_apply (x : surface) :
    (projectionHomeomorph x).val = P x.val := rfl

theorem onSurface_isProperMap : IsProperMap onSurface :=
  projectionHomeomorph.isProperMap

theorem onSurface_isCompact_preimage {K : Set stablePlane} (hK : IsCompact K) :
    IsCompact (onSurface ⁻¹' K) :=
  onSurface_isProperMap.isCompact_preimage hK

end RauzyN4.R148SteppedSurfaceHomeomorph
end
end OriginR148SteppedSurfaceHomeomorph
/- END R148SteppedSurfaceHomeomorph -/


/- BEGIN R148SteppedSurfaceLocallyFinite -/
section OriginR148SteppedSurfaceLocallyFinite
/-!
The unit facets form a locally finite family in their original ambient
space. The family of actual projected valid facets covers the stable
plane and is locally finite there. In particular each compact set meets
only finitely many addresses, even when it meets edges or vertices.
-/

noncomputable section

open Set

namespace RauzyN4.R148SteppedSurfaceLocallyFinite

open Coloured R148SteppedSurfaceProjection R148SteppedSurfaceHomeomorph

set_option autoImplicit false
set_option maxHeartbeats 1800000

private def nearbyAddresses (y : R4) : Finset (Z4 × Fin 4) :=
  (Finset.Icc (fun k : Fin 4 => ⌊y k⌋ - 2) (fun k : Fin 4 => ⌊y k⌋ + 2)).product
    Finset.univ

private theorem mem_nearbyAddresses {x y : R4} {z : Z4} {i : Fin 4}
    (hf : x ∈ facet z i) (hb : x ∈ Metric.ball y 1) : (z, i) ∈ nearbyAddresses y := by
  have hd : ‖x - y‖ < 1 := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hb
  have hcoord (k : Fin 4) : |x k - y k| < 1 := by
    have bound : |x k - y k| ≤ ‖x - y‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) k
    exact bound.trans_lt hd
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
  · intro k
    have h : (⌊y k⌋ : ℝ) - 2 ≤ (z k : ℝ) := by
      linarith [(abs_lt.mp (hcoord k)).1, Int.floor_le (y k), (hf.1 k).2]
    exact_mod_cast h
  · intro k
    have h : (z k : ℝ) ≤ (⌊y k⌋ : ℝ) + 2 := by
      linarith [(abs_lt.mp (hcoord k)).2, Int.lt_floor_add_one (y k), (hf.1 k).1]
    exact_mod_cast h

theorem facets_locallyFinite : LocallyFinite (fun a : Z4 × Fin 4 => facet a.1 a.2) := by
  intro y
  refine ⟨Metric.ball y 1, Metric.ball_mem_nhds y zero_lt_one, ?_⟩
  apply (nearbyAddresses y).finite_toSet.subset
  rintro ⟨z, i⟩ ⟨x, hf, hb⟩
  exact mem_nearbyAddresses hf hb

theorem isClosed_facet (z : Z4) (i : Fin 4) : IsClosed (facet z i) := by
  have h (k : Fin 4) :
      IsClosed {x : R4 | (z k : ℝ) ≤ x k ∧ x k ≤ (z k : ℝ) + 1} :=
    (isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_le (continuous_apply k) continuous_const)
  have coord : IsClosed {x : R4 | x i = (z i : ℝ)} :=
    isClosed_eq (continuous_apply i) continuous_const
  convert (isClosed_iInter h).inter coord using 1
  ext x
  simp [facet]

def validCarrier (a : Z4 × Fin 4) : Set R4 :=
  {x | ValidFacet a.1 a.2 ∧ x ∈ facet a.1 a.2}

theorem validCarrier_locallyFinite : LocallyFinite validCarrier :=
  facets_locallyFinite.subset (fun _ _ hx => hx.2)

theorem isClosed_validCarrier (a : Z4 × Fin 4) : IsClosed (validCarrier a) := by
  by_cases h : ValidFacet a.1 a.2
  · simpa [validCarrier, h] using isClosed_facet a.1 a.2
  · simp [validCarrier, h]

theorem surface_eq_iUnion_validCarrier : surface = ⋃ a, validCarrier a := by
  ext x
  constructor
  · rintro ⟨z, i, hz, hx⟩
    exact mem_iUnion.mpr ⟨(z, i), hz, hx⟩
  · intro hx
    obtain ⟨⟨z, i⟩, hz, hf⟩ := mem_iUnion.mp hx
    exact ⟨z, i, hz, hf⟩

theorem isClosed_surface : IsClosed surface := by
  rw [surface_eq_iUnion_validCarrier]
  exact validCarrier_locallyFinite.isClosed_iUnion isClosed_validCarrier

/-- The original projected facets, with invalid addresses assigned the empty set. -/
def projectedCarrier (a : Z4 × Fin 4) : Set stablePlane :=
  onSurface '' ((Subtype.val : surface → R4) ⁻¹' validCarrier a)

theorem projectedCarrier_eq_preimage (a : Z4 × Fin 4) :
    projectedCarrier a = (fun y : stablePlane => (projectionHomeomorph.symm y).val) ⁻¹'
      validCarrier a := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (projectionHomeomorph.symm (projectionHomeomorph x)).val ∈ validCarrier a
    rw [projectionHomeomorph.symm_apply_apply]
    exact hx
  · intro hy
    exact ⟨projectionHomeomorph.symm y, hy, projectionHomeomorph.apply_symm_apply y⟩

theorem projectedCarrier_locallyFinite : LocallyFinite projectedCarrier := by
  have he : projectedCarrier = fun a =>
      (fun y : stablePlane => (projectionHomeomorph.symm y).val) ⁻¹' validCarrier a :=
    funext projectedCarrier_eq_preimage
  rw [he]
  exact validCarrier_locallyFinite.preimage_continuous
    (continuous_subtype_val.comp projectionHomeomorph.symm.continuous)

theorem isClosed_projectedCarrier (a : Z4 × Fin 4) : IsClosed (projectedCarrier a) := by
  rw [projectedCarrier_eq_preimage]
  exact (isClosed_validCarrier a).preimage
    (continuous_subtype_val.comp projectionHomeomorph.symm.continuous)

theorem iUnion_projectedCarrier : (⋃ a, projectedCarrier a) = univ := by
  apply eq_univ_of_forall
  intro y
  let x := projectionHomeomorph.symm y
  obtain ⟨z, i, hv, hf⟩ := x.property
  exact mem_iUnion.mpr ⟨(z, i), x, ⟨hv, hf⟩, projectionHomeomorph.apply_symm_apply y⟩

theorem finite_projected_addresses_meeting {K : Set stablePlane} (hK : IsCompact K) :
    {a | (projectedCarrier a ∩ K).Nonempty}.Finite :=
  projectedCarrier_locallyFinite.finite_nonempty_inter_compact hK

end RauzyN4.R148SteppedSurfaceLocallyFinite
end
end OriginR148SteppedSurfaceLocallyFinite
/- END R148SteppedSurfaceLocallyFinite -/


/- BEGIN R148SteppedSurfaceAffineFacets -/
section OriginR148SteppedSurfaceAffineFacets
/-!
On each original projected facet the inverse projection is the
restriction of an explicit affine function, including on the entire
closed rim shared with adjacent facets.
-/

noncomputable section

open Set

namespace RauzyN4.R148SteppedSurfaceAffineFacets

open Coloured R148SteppedSurfaceProjection R148SteppedSurfaceOnto
open R148SteppedSurfaceHomeomorph R148SteppedSurfaceLocallyFinite

set_option autoImplicit false

def facetSection (z : Z4) (i : Fin 4) (y : R4) : R4 :=
  y + (((z i : ℝ) - y i) / perron i) • perron

theorem facetSection_affine (z : Z4) (i : Fin 4) (a b : ℝ) (hab : a + b = 1)
    (u v : R4) :
    facetSection z i (a • u + b • v) = a • facetSection z i u + b • facetSection z i v := by
  have hb : b = 1 - a := by linarith
  rw [hb]
  funext k
  simp only [facetSection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem projection_facetSection (z : Z4) (i : Fin 4) {y : R4} (hy : y ∈ stablePlane) :
    P (facetSection z i y) = y := by
  rw [facetSection, P_add, P_smul, P_perron, smul_zero, add_zero, P_eq_self hy]

theorem facetSection_projection {z : Z4} {i : Fin 4} {x : R4} (hx : x ∈ facet z i) :
    facetSection z i (P x) = x := by
  have offset : ((z i : ℝ) - P x i) / perron i = total x := by
    apply (div_eq_iff (perron_coordinate_pos i).ne').mpr
    change (z i : ℝ) - (x i - total x * perron i) = total x * perron i
    linarith [hx.2]
  rw [facetSection, offset]
  change (x - total x • perron) + total x • perron = x
  exact sub_add_cancel _ _

theorem global_inverse_eq_facetSection {z : Z4} {i : Fin 4} {y : stablePlane}
    (hy : y ∈ projectedCarrier (z, i)) :
    (projectionHomeomorph.symm y).val = facetSection z i y.val := by
  have h := (projectedCarrier_eq_preimage (z, i)).subset hy
  have hf : (projectionHomeomorph.symm y).val ∈ facet z i := h.2
  have eqn : P (projectionHomeomorph.symm y).val = y.val :=
    congrArg Subtype.val (projectionHomeomorph.apply_symm_apply y)
  simpa only [eqn] using (facetSection_projection hf).symm

theorem facetSections_agree_on_intersection {z w : Z4} {i j : Fin 4} {y : stablePlane}
    (hz : y ∈ projectedCarrier (z, i)) (hw : y ∈ projectedCarrier (w, j)) :
    facetSection z i y.val = facetSection w j y.val :=
  (global_inverse_eq_facetSection hz).symm.trans (global_inverse_eq_facetSection hw)

end RauzyN4.R148SteppedSurfaceAffineFacets
end
end OriginR148SteppedSurfaceAffineFacets
/- END R148SteppedSurfaceAffineFacets -/
