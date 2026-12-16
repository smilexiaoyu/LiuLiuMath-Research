import RauzyN4.AnnulusSpliceNormal

/-!
Normal crossing transport for the actual annular splice in a charted
three-manifold.  All fiber comparisons are made inside the chosen chart
source.  No raw high-dimensional ambient map is asserted to have a
three-dimensional normal crossing.
-/

noncomputable section
open Set Topology Classical Filter
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularChartedSplice

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open AnnulusBandSplicePL AnnulusSpliceNormal

variable {S M F : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The splice identities use only the values of the target map.
Their topological versions deliberately carry no normed target
instance inherited from the ambient PL construction. -/
theorem splice_eq_comp_retained_topological (B : Set S) (f : S × ℝ → M)
    (a b : ℝ) (ψ : S → S) (p : S × ℝ) :
    splice B f a b ψ p = f (retainedInput B a b ψ p) := by
  simp only [splice, retainedInput, Set.piecewise, Function.comp_apply]
  split_ifs <;> rfl

theorem splice_zero_topological {B : Set S} (f : S × ℝ → M)
    (a b : ℝ) (ψ : S → S) {z : S} (hz : z ∈ B) :
    splice B f a b ψ (z, 0) = f (ψ z, 0) := by
  rw [splice_eq_comp_retained_topological,
    retainedInput_lower a b ψ (show (z, (0 : ℝ)) ∈ B ×ˢ Icc (0 : ℝ) 1 from
      ⟨hz, le_rfl, zero_le_one⟩) (by norm_num)]
  simp only [lowerInput, mul_zero]

theorem splice_one_topological {B : Set S} (f : S × ℝ → M)
    (a b : ℝ) (ψ : S → S) (z : S) :
    splice B f a b ψ (z, 1) = f (z, 1) := by
  rw [splice_eq_comp_retained_topological,
    retainedInput_upper a b ψ (show (1 / 2 : ℝ) < 1 by norm_num)]
  have ht : (2 * (1 - b)) * 1 + (2 * b - 1) = 1 := by ring
  change f (z, (2 * (1 - b)) * 1 + (2 * b - 1)) = f (z, 1)
  rw [ht]

theorem splice_image_zero_topological {B : Set S} (f : S × ℝ → M)
    (a b : ℝ) {ψ : S → S} (hψ : BijOn ψ B B) :
    splice B f a b ψ '' (B ×ˢ {(0 : ℝ)}) = f '' (B ×ˢ {(0 : ℝ)}) := by
  ext y
  constructor
  · rintro ⟨⟨z, t⟩, ⟨hz, rfl⟩, rfl⟩
    exact ⟨(ψ z, 0), ⟨hψ.mapsTo hz, rfl⟩,
      (splice_zero_topological f a b ψ hz).symm⟩
  · rintro ⟨⟨z, t⟩, ⟨hz, rfl⟩, rfl⟩
    obtain ⟨w, hw, hzw⟩ := hψ.surjOn hz
    refine ⟨(w, 0), ⟨hw, rfl⟩, ?_⟩
    rw [splice_zero_topological f a b ψ hw, hzw]

theorem splice_at_half_topological
    {B : Set S} {f : S × ℝ → M} {ψ : S → S} {a b : ℝ}
    (hpair : ∀ z ∈ B, f (ψ z, a) = f (z, b))
    {p : S × ℝ} (hp : p ∈ B ×ˢ Icc (0 : ℝ) 1) (ht : p.2 = 1 / 2) :
    splice B f a b ψ p = f (p.1, b) := by
  rw [splice_eq_comp_retained_topological, retainedInput_lower a b ψ hp ht.le]
  change f (ψ p.1, (2 * a) * p.2) = f (p.1, b)
  rw [ht, show (2 * a) * (1 / 2) = a by ring]
  exact hpair p.1 hp.1

theorem splice_double_avoids_upper_topological
    {B : Set S} {f : S × ℝ → M} {ψ : S → S}
    (hψ : IsPLHomeomorphOn ψ B B) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hfiber : ∀ z ∈ B, ∀ x ∈ B ×ˢ Icc (0 : ℝ) 1, f x = f (z, b) →
      x = (ψ z, a) ∨ x = (z, b)) {y : M}
    (hy : y ∈ doublePointSet (splice B f a b ψ) (B ×ˢ Icc (0 : ℝ) 1)) :
    y ∉ f '' (B ×ˢ {b}) := by
  rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, hzy⟩
  have htb : t = b := ht
  subst t
  obtain ⟨p, hp, q, hq, hpq, hpy, hqy⟩ := hy
  have hmap := retainedInput_mapsTo hψ.bijOn.mapsTo
    (show a ∈ Icc (0 : ℝ) 1 from ⟨ha.le, (hab.trans hb).le⟩)
    (show b ∈ Icc (0 : ℝ) 1 from ⟨(ha.trans hab).le, hb.le⟩)
  have hsingle : ∀ w ∈ B ×ˢ Icc (0 : ℝ) 1,
      splice B f a b ψ w = y → retainedInput B a b ψ w = (ψ z, a) := by
    intro w hw hwy
    have hfy : f (retainedInput B a b ψ w) = f (z, b) :=
      (splice_eq_comp_retained_topological B f a b ψ w).symm.trans (hwy.trans hzy.symm)
    rcases hfiber z hz _ (hmap hw) hfy with hlow | hupp
    · exact hlow
    · exact (retainedInput_ne_upper ψ ha hab hb hw z hupp).elim
  exact hpq (retainedInput_injOn hψ.bijOn.injOn ha hab hb hp hq
    ((hsingle p hp hpy).trans (hsingle q hq hqy).symm))

theorem normalCrossing_precomp_in_chart
    {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set U} {Q : Set V} {φ : V → U} (hφ : IsPLHomeomorphOn φ Q P)
    {f : U → M} {e : OpenPartialHomeomorph M F} {y : M} {Bd : Set F}
    (hcross : HasPLNormalDoubleCrossingAt (e ∘ f) (P ∩ f ⁻¹' e.source) Bd (e y)) :
    HasPLNormalDoubleCrossingAt (e ∘ (f ∘ φ))
      (Q ∩ (f ∘ φ) ⁻¹' e.source) Bd (e y) := by
  have hbij : BijOn φ (Q ∩ (f ∘ φ) ⁻¹' e.source) (P ∩ f ⁻¹' e.source) := by
    refine ⟨fun x hx => ⟨hφ.bijOn.mapsTo hx.1, hx.2⟩,
      hφ.bijOn.injOn.mono inter_subset_left, ?_⟩
    rintro z ⟨hzP, hze⟩
    obtain ⟨x, hxQ, rfl⟩ := hφ.bijOn.surjOn hzP
    exact ⟨x, ⟨hxQ, hze⟩, rfl⟩
  exact hcross.precomp_bijOn_of_isPLHomeomorphOn hφ hbij
    inter_subset_left inter_subset_left (fun x hx hxe => ⟨hx, hxe.2⟩)

theorem normalCrossing_congr_in_chart
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {P : Set U} {f g : U → M} (hfg : EqOn f g P)
    {e : OpenPartialHomeomorph M F} {y : M} {Bd : Set F}
    (hcross : HasPLNormalDoubleCrossingAt (e ∘ f) (P ∩ f ⁻¹' e.source) Bd (e y)) :
    HasPLNormalDoubleCrossingAt (e ∘ g) (P ∩ g ⁻¹' e.source) Bd (e y) := by
  have hsrc : P ∩ f ⁻¹' e.source = P ∩ g ⁻¹' e.source := by
    ext x
    exact and_congr_right fun hx => by
      change f x ∈ e.source ↔ g x ∈ e.source
      rw [hfg hx]
  have h := hcross.congr_source (fun x hx => congrArg e (hfg hx.1))
  rwa [hsrc] at h

private theorem exists_cutoffs_avoiding_pair {u v : ℝ}
    (hu : u ≠ 1 / 2) (hv : v ≠ 1 / 2) :
    ∃ c d : ℝ, 0 ≤ c ∧ c < 1 / 2 ∧ 1 / 2 < d ∧ d ≤ 1 ∧
      (u < c ∨ d < u) ∧ (v < c ∨ d < v) := by
  let m : ℝ := min (1 / 4) (min |u - 1 / 2| |v - 1 / 2|)
  have hmpos : 0 < m := lt_min (by norm_num)
    (lt_min (abs_pos.mpr (sub_ne_zero.mpr hu)) (abs_pos.mpr (sub_ne_zero.mpr hv)))
  have hmquarter : m ≤ 1 / 4 := min_le_left _ _
  have hmu : m ≤ |u - 1 / 2| := (min_le_right _ _).trans (min_le_left _ _)
  have hmv : m ≤ |v - 1 / 2| := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨1 / 2 - m / 2, 1 / 2 + m / 2, by linarith, by linarith,
    by linarith, by linarith, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hu with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hmu
      exact Or.inl (by linarith)
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hmu
      exact Or.inr (by linarith)
  · rcases lt_or_gt_of_ne hv with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hmv
      exact Or.inl (by linarith)
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hmv
      exact Or.inr (by linarith)

theorem exists_cutoffs_avoiding_actual_fiber
    {B : Set S} (hB : IsPolyhedron B) {f : S × ℝ → M}
    {ψ : S → S} (hψ : IsPLHomeomorphOn ψ B B) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hpair : ∀ z ∈ B, f (ψ z, a) = f (z, b))
    {y : M}
    (hy : y ∈ doublePointSet (splice B f a b ψ) (B ×ˢ Icc (0 : ℝ) 1))
    (hnotupper : y ∉ f '' (B ×ˢ {b}))
    (hcard : ((B ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' {y}).encard ≤ 2) :
    ∃ c d : ℝ, 0 ≤ c ∧ c < 1 / 2 ∧ 1 / 2 < d ∧ d ≤ 1 ∧
      y ∉ f '' (B ×ˢ Icc ((2 * a) * c) ((2 * (1 - b)) * d + (2 * b - 1))) := by
  obtain ⟨p, hp, q, hq, hpq, hpy, hqy⟩ := hy
  let ρ := retainedInput B a b ψ
  have hpnot : p.2 ≠ 1 / 2 := by
    intro ht
    exact hnotupper ⟨(p.1, b), ⟨hp.1, rfl⟩, (splice_at_half_topological hpair hp ht).symm.trans hpy⟩
  have hqnot : q.2 ≠ 1 / 2 := by
    intro ht
    exact hnotupper ⟨(q.1, b), ⟨hq.1, rfl⟩, (splice_at_half_topological hpair hq ht).symm.trans hqy⟩
  obtain ⟨c, d, hc0, hc, hd, hd1, hpout, hqout⟩ := exists_cutoffs_avoiding_pair hpnot hqnot
  let l := (2 * a) * c
  let r := (2 * (1 - b)) * d + (2 * b - 1)
  have hout : ∀ w ∈ B ×ˢ Icc (0 : ℝ) 1,
      (w.2 < c ∨ d < w.2) → (ρ w).2 < l ∨ r < (ρ w).2 := by
    intro w hw hwo
    rcases hwo with hlow | hupp
    · rw [show ρ w = lowerInput a ψ w from retainedInput_lower a b ψ hw (hlow.trans hc).le]
      exact Or.inl (mul_lt_mul_of_pos_left hlow (by positivity))
    · rw [show ρ w = upperInput b w from retainedInput_upper a b ψ (hd.trans hupp)]
      have hmul := mul_lt_mul_of_pos_left hupp
        (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hb))
      apply Or.inr
      dsimp only [r, upperInput]
      linarith
  have hrpout := hout p hp hpout
  have hrqout := hout q hq hqout
  have hmap := retainedInput_mapsTo hψ.bijOn.mapsTo
    (show a ∈ Icc (0 : ℝ) 1 from ⟨ha.le, (hab.trans hb).le⟩)
    (show b ∈ Icc (0 : ℝ) 1 from ⟨(ha.trans hab).le, hb.le⟩)
  have hρpq : ρ p ≠ ρ q := fun heq => hpq (retainedInput_injOn hψ.bijOn.injOn ha hab hb hp hq heq)
  have hfp : f (ρ p) = y := (splice_eq_comp_retained_topological B f a b ψ p).symm.trans hpy
  have hfq : f (ρ q) = y := (splice_eq_comp_retained_topological B f a b ψ q).symm.trans hqy
  have hfib := fiber_eq_pair_of_encard_le_two f (B ×ˢ Icc (0 : ℝ) 1)
    (hmap hp) (hmap hq) hρpq hfp hfq hcard
  have hl0 : 0 ≤ l := mul_nonneg (by positivity) hc0
  have hr1 : r ≤ 1 := by
    dsimp [r]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hd1)]
  have havoid : y ∉ f '' (B ×ˢ Icc l r) := by
    rintro ⟨x, hx, hxy⟩
    have hxP : x ∈ B ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hx.1, hl0.trans hx.2.1, hx.2.2.trans hr1⟩
    have hxfib : x ∈ (B ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' {y} := ⟨hxP, hxy⟩
    rw [hfib] at hxfib
    rcases hxfib with hxp | hxq
    · rw [hxp] at hx
      rcases hrpout with hleft | hright <;> linarith [hx.2.1, hx.2.2]
    · rw [hxq] at hx
      rcases hrqout with hleft | hright <;> linarith [hx.2.1, hx.2.2]
  exact ⟨c, d, hc0, hc, hd, hd1, havoid⟩


/-- Work entirely inside the actual target chart.  The closed middle
image is compact in the manifold, and its complement is pulled back by
the chart inverse before any equality of coordinate fibers is used. -/
theorem normalCrossing_in_chart_of_avoids_middle
    {B : Set S} (hB : IsPolyhedron B) {f : S × ℝ → M}
    (hf : ContinuousOn f (B ×ˢ Icc (0 : ℝ) 1))
    {ψ : S → S} (hψ : IsPLHomeomorphOn ψ B B) {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hc0 : 0 ≤ c) (hc : c < 1 / 2) (hd : (1 / 2 : ℝ) < d) (hd1 : d ≤ 1)
    (hk : ContinuousOn (splice B f a b ψ) (B ×ˢ Icc (0 : ℝ) 1))
    {e : OpenPartialHomeomorph M F} {y : M} (hye : y ∈ e.source) {Bd : Set F}
    (hy : y ∉ f '' (B ×ˢ Icc ((2 * a) * c) ((2 * (1 - b)) * d + (2 * b - 1))))
    (hcross : HasPLNormalDoubleCrossingAt (e ∘ f)
      ((B ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' e.source) Bd (e y)) :
    HasPLNormalDoubleCrossingAt (e ∘ splice B f a b ψ)
      ((B ×ˢ Icc (0 : ℝ) 1) ∩ (splice B f a b ψ) ⁻¹' e.source) Bd (e y) := by
  let P : Set (S × ℝ) := B ×ˢ Icc (0 : ℝ) 1
  let Q : Set (S × ℝ) := (B ×ˢ Icc (0 : ℝ) c) ∪ (B ×ˢ Icc d 1)
  let l := (2 * a) * c
  let r := (2 * (1 - b)) * d + (2 * b - 1)
  let T : Set (S × ℝ) := (B ×ˢ Icc (0 : ℝ) l) ∪ (B ×ˢ Icc r 1)
  let Mid : Set (S × ℝ) := B ×ˢ Icc l r
  let k := splice B f a b ψ
  let ρ := retainedInput B a b ψ
  have hl0 : 0 ≤ l := mul_nonneg (by positivity) hc0
  have hla : l < a := by dsimp [l]; nlinarith [mul_pos ha (sub_pos.mpr hc)]
  have hbr : b < r := by dsimp [r]; nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hd)]
  have hr1 : r ≤ 1 := by
    dsimp [r]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hd1)]
  have hQP : Q ⊆ P := by
    rintro p (hp | hp)
    · exact ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
    · exact ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
  have hTP : T ⊆ P := by
    rintro p (hp | hp)
    · exact ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
    · exact ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
  have hMP : Mid ⊆ P := fun p hp => ⟨hp.1, hl0.trans hp.2.1, hp.2.2.trans hr1⟩
  have hMcompact : IsCompact (f '' Mid) :=
    (hB.isCompact.prod isCompact_Icc).image_of_continuousOn (hf.mono hMP)
  have hs : ContinuousAt e.symm (e y) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hye))
  have havoidM : (f '' Mid)ᶜ ∈ 𝓝 (e.symm (e y)) := by
    rw [e.left_inv hye]
    exact hMcompact.isClosed.isOpen_compl.mem_nhds hy
  have havoid : ∀ᶠ z in 𝓝 (e y), z ∈ e.target ∧ e.symm z ∉ f '' Mid :=
    Filter.inter_mem (e.open_target.mem_nhds (e.map_source hye))
      (hs.preimage_mem_nhds havoidM)
  let Pe : Set (S × ℝ) := P ∩ f ⁻¹' e.source
  let Te : Set (S × ℝ) := T ∩ f ⁻¹' e.source
  let Qe : Set (S × ℝ) := Q ∩ k ⁻¹' e.source
  let Pke : Set (S × ℝ) := P ∩ k ⁻¹' e.source
  have hold : ∀ᶠ z in 𝓝 (e y), Pe ∩ (e ∘ f) ⁻¹' {z} = Te ∩ (e ∘ f) ⁻¹' {z} := by
    filter_upwards [havoid] with z hz
    apply Subset.antisymm
    · rintro p ⟨⟨hp, hpe⟩, hpz⟩
      have hfp : f p = e.symm z :=
        (e.left_inv hpe).symm.trans (congrArg e.symm hpz)
      refine ⟨⟨?_, hpe⟩, hpz⟩
      by_cases hpl : p.2 ≤ l
      · exact Or.inl ⟨hp.1, hp.2.1, hpl⟩
      · by_cases hpr : r ≤ p.2
        · exact Or.inr ⟨hp.1, hpr, hp.2.2⟩
        · exact (hz.2 ⟨p, ⟨hp.1, (not_le.mp hpl).le, (not_le.mp hpr).le⟩, hfp⟩).elim
    · rintro p ⟨⟨hp, hpe⟩, hpz⟩
      exact ⟨⟨hTP hp, hpe⟩, hpz⟩
  have hρ : IsPLHomeomorphOn ρ Q T :=
    retainedInput_isPLHomeomorphOn_outerBands hB hψ ha hab hb hc0 hc hd hd1
  have hkeq (p : S × ℝ) : k p = f (ρ p) := splice_eq_comp_retained_topological B f a b ψ p
  have hρe : BijOn ρ Qe Te := by
    refine ⟨?_, hρ.bijOn.injOn.mono inter_subset_left, ?_⟩
    · rintro p ⟨hpQ, hpe⟩
      refine ⟨hρ.bijOn.mapsTo hpQ, ?_⟩
      change f (ρ p) ∈ e.source
      change k p ∈ e.source at hpe
      exact (hkeq p) ▸ hpe
    · rintro z ⟨hzT, hze⟩
      obtain ⟨p, hpQ, hpz⟩ := hρ.bijOn.surjOn hzT
      refine ⟨p, ⟨hpQ, ?_⟩, hpz⟩
      rw [mem_preimage, hkeq, hpz]
      exact hze
  have hfTe : ContinuousOn (e ∘ f) Te :=
    e.continuousOn.comp (hf.mono (inter_subset_left.trans hTP)) (fun p hp => hp.2)
  have hcT := hcross.of_eventually_eq_fiber hfTe hold
  have hcQ : HasPLNormalDoubleCrossingAt ((e ∘ f) ∘ ρ) Qe Bd (e y) :=
    hcT.precomp_bijOn_of_isPLHomeomorphOn hρ hρe inter_subset_left inter_subset_left
      (fun p hpQ hpTe => ⟨hpQ, by
        change k p ∈ e.source
        rw [hkeq]
        exact hpTe.2⟩)
  have hband : ∀ p ∈ P, c ≤ p.2 → p.2 ≤ d → ρ p ∈ Mid := by
    intro p hp hpc hpd
    by_cases hhalf : p.2 ≤ 1 / 2
    · rw [show ρ p = lowerInput a ψ p from retainedInput_lower a b ψ hp hhalf]
      refine ⟨hψ.bijOn.mapsTo hp.1, ?_⟩
      change l ≤ (2 * a) * p.2 ∧ (2 * a) * p.2 ≤ r
      constructor
      · exact mul_le_mul_of_nonneg_left hpc (by positivity)
      · have : (2 * a) * p.2 ≤ a := by nlinarith
        linarith
    · rw [show ρ p = upperInput b p from retainedInput_upper a b ψ (not_le.mp hhalf)]
      refine ⟨hp.1, ?_⟩
      change l ≤ (2 * (1 - b)) * p.2 + (2 * b - 1) ∧
        (2 * (1 - b)) * p.2 + (2 * b - 1) ≤ r
      constructor
      · have : b ≤ (2 * (1 - b)) * p.2 + (2 * b - 1) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hb.le)
            (show 0 ≤ 2 * p.2 - 1 by linarith)]
        linarith
      · dsimp [r]
        nlinarith [mul_nonneg
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hb.le))
          (sub_nonneg.mpr hpd)]
  have hnew : ∀ᶠ z in 𝓝 (e y), Qe ∩ ((e ∘ f) ∘ ρ) ⁻¹' {z} =
      Pke ∩ (e ∘ k) ⁻¹' {z} := by
    filter_upwards [havoid] with z hz
    apply Subset.antisymm
    · rintro p ⟨⟨hpQ, hpe⟩, hpz⟩
      refine ⟨⟨hQP hpQ, hpe⟩, ?_⟩
      exact (congrArg e (hkeq p)).trans hpz
    · rintro p ⟨⟨hp, hpe⟩, hpz⟩
      have hkp : f (ρ p) = e.symm z := (hkeq p).symm.trans
        ((e.left_inv hpe).symm.trans (congrArg e.symm hpz))
      refine ⟨⟨?_, hpe⟩, (congrArg e (hkeq p)).symm.trans hpz⟩
      by_cases hpc : p.2 ≤ c
      · exact Or.inl ⟨hp.1, hp.2.1, hpc⟩
      · by_cases hpd : d ≤ p.2
        · exact Or.inr ⟨hp.1, hpd, hp.2.2⟩
        · exact (hz.2 ⟨ρ p, hband p hp (not_le.mp hpc).le (not_le.mp hpd).le, hkp⟩).elim
  have hkPe : ContinuousOn (e ∘ k) Pke :=
    e.continuousOn.comp (hk.mono inter_subset_left) (fun p hp => hp.2)
  exact hcQ.of_eventually_eq_fiber hkPe hnew

/-- The actual two-sheet and pairing data internally produce the
cutoff bands.  Every remaining normal crossing is then inherited in
its original actual three-dimensional chart. -/
theorem normalCrossing_in_chart_of_exact_pair
    {B : Set S} (hB : IsPolyhedron B) {f : S × ℝ → M}
    (hf : ContinuousOn f (B ×ˢ Icc (0 : ℝ) 1))
    {ψ : S → S} (hψ : IsPLHomeomorphOn ψ B B) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hpair : ∀ z ∈ B, f (ψ z, a) = f (z, b))
    (hfiber : ∀ z ∈ B, ∀ x ∈ B ×ˢ Icc (0 : ℝ) 1, f x = f (z, b) →
      x = (ψ z, a) ∨ x = (z, b))
    (hk : ContinuousOn (splice B f a b ψ) (B ×ˢ Icc (0 : ℝ) 1))
    {e : OpenPartialHomeomorph M F} {y : M} (hye : y ∈ e.source) {Bd : Set F}
    (hy : y ∈ doublePointSet (splice B f a b ψ) (B ×ˢ Icc (0 : ℝ) 1))
    (hcard : ((B ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' {y}).encard ≤ 2)
    (hcross : HasPLNormalDoubleCrossingAt (e ∘ f)
      ((B ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' e.source) Bd (e y)) :
    HasPLNormalDoubleCrossingAt (e ∘ splice B f a b ψ)
      ((B ×ˢ Icc (0 : ℝ) 1) ∩ (splice B f a b ψ) ⁻¹' e.source) Bd (e y) := by
  obtain ⟨c, d, hc0, hc, hd, hd1, havoid⟩ :=
    exists_cutoffs_avoiding_actual_fiber hB hψ ha hab hb hpair hy
      (splice_double_avoids_upper_topological hψ ha hab hb hfiber hy) hcard
  exact normalCrossing_in_chart_of_avoids_middle hB hf hψ ha hab hb hc0 hc hd hd1
    hk hye havoid hcross

end RauzyN4.AnnularChartedSplice
