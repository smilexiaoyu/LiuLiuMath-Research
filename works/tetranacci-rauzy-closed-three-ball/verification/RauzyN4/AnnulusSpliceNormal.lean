import RauzyN4.AnnulusSpliceRealization

/-!
Normal PL crossings survive the actual middle-band splice.  Away from
the removed target circle, two closed outer bands carry an actual PL
homeomorphism to the old retained source.  Compactness then identifies
the full old and new fibers near the selected target value, allowing the
paid generic crossing lemmas to apply to the actual annulus.
-/

noncomputable section
open Set Topology Classical Filter
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusSpliceNormal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open AnnulusBandSplicePL

variable {S F : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def retainedInput (B : Set S) (a b : ℝ) (ψ : S → S) : S × ℝ → S × ℝ :=
  (B ×ˢ Icc (0 : ℝ) (1 / 2)).piecewise (lowerInput a ψ) (upperInput b)

theorem splice_eq_comp_retained (B : Set S) (f : S × ℝ → F) (a b : ℝ)
    (ψ : S → S) (p : S × ℝ) :
    splice B f a b ψ p = f (retainedInput B a b ψ p) := by
  simp only [splice, retainedInput, Set.piecewise, Function.comp_apply]
  split_ifs <;> rfl

theorem retainedInput_lower {B : Set S} (a b : ℝ) (ψ : S → S)
    {p : S × ℝ} (hp : p ∈ B ×ˢ Icc (0 : ℝ) 1) (ht : p.2 ≤ 1 / 2) :
    retainedInput B a b ψ p = lowerInput a ψ p := by
  exact piecewise_eq_of_mem _ _ _ ⟨hp.1, hp.2.1, ht⟩

theorem retainedInput_upper {B : Set S} (a b : ℝ) (ψ : S → S)
    {p : S × ℝ} (ht : (1 / 2 : ℝ) < p.2) :
    retainedInput B a b ψ p = upperInput b p := by
  exact piecewise_eq_of_notMem _ _ _ (fun h => (not_le.mpr ht) h.2.2)

theorem retainedInput_mapsTo {B : Set S} {ψ : S → S}
    (hψ : MapsTo ψ B B) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    MapsTo (retainedInput B a b ψ) (B ×ˢ Icc (0 : ℝ) 1) (B ×ˢ Icc (0 : ℝ) 1) := by
  intro p hp
  by_cases ht : p.2 ≤ 1 / 2
  · rw [retainedInput_lower a b ψ hp ht]
    refine ⟨hψ hp.1, ?_⟩
    change 0 ≤ (2 * a) * p.2 ∧ (2 * a) * p.2 ≤ 1
    constructor
    · exact mul_nonneg (mul_nonneg (by norm_num) ha.1) hp.2.1
    · nlinarith [ha.1, ha.2, hp.2.1]
  · rw [retainedInput_upper a b ψ (not_le.mp ht)]
    refine ⟨hp.1, ?_⟩
    change 0 ≤ (2 * (1 - b)) * p.2 + (2 * b - 1) ∧
      (2 * (1 - b)) * p.2 + (2 * b - 1) ≤ 1
    constructor <;> nlinarith [hb.1, hb.2, hp.2.1, hp.2.2]

theorem retainedInput_injOn {B : Set S} {ψ : S → S}
    (hψ : InjOn ψ B) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    InjOn (retainedInput B a b ψ) (B ×ˢ Icc (0 : ℝ) 1) := by
  intro p hp q hq heq
  have hz := congrArg Prod.fst heq
  have ht := congrArg Prod.snd heq
  by_cases hpL : p.2 ≤ 1 / 2 <;> by_cases hqL : q.2 ≤ 1 / 2
  · rw [retainedInput_lower a b ψ hp hpL, retainedInput_lower a b ψ hq hqL] at hz ht
    exact Prod.ext (hψ hp.1 hq.1 hz) (by dsimp [lowerInput] at ht; nlinarith)
  · rw [retainedInput_lower a b ψ hp hpL,
      retainedInput_upper a b ψ (not_le.mp hqL)] at ht
    dsimp [lowerInput, upperInput] at ht
    have hlow : (2 * a) * p.2 ≤ a := by nlinarith
    have hupp : b < (2 * (1 - b)) * q.2 + (2 * b - 1) := by
      nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 2 * q.2 - 1 by linarith)]
    linarith
  · rw [retainedInput_upper a b ψ (not_le.mp hpL),
      retainedInput_lower a b ψ hq hqL] at ht
    dsimp [lowerInput, upperInput] at ht
    have hlow : (2 * a) * q.2 ≤ a := by nlinarith
    have hupp : b < (2 * (1 - b)) * p.2 + (2 * b - 1) := by
      nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 2 * p.2 - 1 by linarith)]
    linarith
  · rw [retainedInput_upper a b ψ (not_le.mp hpL),
      retainedInput_upper a b ψ (not_le.mp hqL)] at hz ht
    exact Prod.ext hz (by dsimp [upperInput] at ht; nlinarith)

/-- On separated closed outer bands, the retained-source map is an
actual PL homeomorphism, produced by gluing its two affine time maps. -/
theorem retainedInput_isPLHomeomorphOn_outerBands
    {B : Set S} (hB : IsPolyhedron B) {ψ : S → S}
    (hψ : IsPLHomeomorphOn ψ B B) {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hc0 : 0 ≤ c) (hc : c < 1 / 2) (hd : (1 / 2 : ℝ) < d) (hd1 : d ≤ 1) :
    IsPLHomeomorphOn (retainedInput B a b ψ)
      ((B ×ˢ Icc (0 : ℝ) c) ∪ (B ×ˢ Icc d 1))
      ((B ×ˢ Icc (0 : ℝ) ((2 * a) * c)) ∪
        (B ×ˢ Icc ((2 * (1 - b)) * d + (2 * b - 1)) 1)) := by
  have hL : IsPLHomeomorphOn (lowerInput a ψ)
      (B ×ˢ Icc (0 : ℝ) c) (B ×ˢ Icc (0 : ℝ) ((2 * a) * c)) := by
    have htime := isPLHomeomorphOn_mul_add_Icc (m := 2 * a) (c := 0)
      (a := 0) (b := c) (a' := 0) (b' := (2 * a) * c)
      (by positivity) (by ring) (by ring)
    apply (hψ.prodMap htime).congr
    intro p _
    simp [lowerInput, Prod.map]
  have hR : IsPLHomeomorphOn (upperInput b)
      (B ×ˢ Icc d 1) (B ×ˢ Icc ((2 * (1 - b)) * d + (2 * b - 1)) 1) := by
    have htime := isPLHomeomorphOn_mul_add_Icc (m := 2 * (1 - b)) (c := 2 * b - 1)
      (a := d) (b := 1) (a' := (2 * (1 - b)) * d + (2 * b - 1)) (b' := 1)
      (mul_pos (by norm_num) (sub_pos.mpr hb)) rfl (by ring)
    exact (hB.isPLHomeomorphOn_id.prodMap htime).congr (fun p _ => rfl)
  have htargetgap : (2 * a) * c < (2 * (1 - b)) * d + (2 * b - 1) := by
    have hl : (2 * a) * c < a := by nlinarith [mul_pos ha (sub_pos.mpr hc)]
    have hr : b < (2 * (1 - b)) * d + (2 * b - 1) := by
      nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hd)]
    linarith
  obtain ⟨χ, hχ, hχL, hχR⟩ := exists_isPLHomeomorphOn_union
    (hB.prod isHPolytope_Icc.isPolyhedron) (hB.prod isHPolytope_Icc.isPolyhedron) hL hR
    (by intro p hp; exfalso; linarith [hp.1.2.2, hp.2.2.1])
    (by intro p hp; exfalso; linarith [hp.1.2.2, hp.2.2.1])
  apply hχ.congr
  intro p hp
  rcases hp with hp | hp
  · rw [retainedInput_lower a b ψ ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
      (hp.2.2.trans hc.le)]
    exact (hχL hp).symm
  · rw [retainedInput_upper a b ψ (hd.trans_le hp.2.1)]
    exact (hχR hp).symm

/-- No normal crossing is lost near a target value outside the image
of a closed middle band.  All three source restrictions are actual. -/
theorem normalCrossing_splice_of_avoids_middle
    {B : Set S} (hB : IsPolyhedron B) {f : S × ℝ → F}
    (hf : IsPiecewiseAffineOn f (B ×ˢ Icc (0 : ℝ) 1))
    {ψ : S → S} (hψ : IsPLHomeomorphOn ψ B B) {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hc0 : 0 ≤ c) (hc : c < 1 / 2) (hd : (1 / 2 : ℝ) < d) (hd1 : d ≤ 1)
    (hpair : ∀ z ∈ B, f (ψ z, a) = f (z, b))
    {Bd : Set F} {y : F}
    (hy : y ∉ f '' (B ×ˢ Icc ((2 * a) * c) ((2 * (1 - b)) * d + (2 * b - 1))))
    (hcross : HasPLNormalDoubleCrossingAt f (B ×ˢ Icc (0 : ℝ) 1) Bd y) :
    HasPLNormalDoubleCrossingAt (splice B f a b ψ) (B ×ˢ Icc (0 : ℝ) 1) Bd y := by
  let P : Set (S × ℝ) := B ×ˢ Icc (0 : ℝ) 1
  let Q : Set (S × ℝ) := (B ×ˢ Icc (0 : ℝ) c) ∪ (B ×ˢ Icc d 1)
  let l := (2 * a) * c
  let r := (2 * (1 - b)) * d + (2 * b - 1)
  let T : Set (S × ℝ) := (B ×ˢ Icc (0 : ℝ) l) ∪ (B ×ˢ Icc r 1)
  let M : Set (S × ℝ) := B ×ˢ Icc l r
  let k := splice B f a b ψ
  let ρ := retainedInput B a b ψ
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, (hab.trans hb).le⟩
  have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨(ha.trans hab).le, hb.le⟩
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
  have hMP : M ⊆ P := by
    intro p hp
    exact ⟨hp.1, hl0.trans hp.2.1, hp.2.2.trans hr1⟩
  have hMcompact : IsCompact (f '' M) :=
    (hB.isCompact.prod isCompact_Icc).image_of_continuousOn (hf.continuousOn.mono hMP)
  have havoid : ∀ᶠ z in 𝓝 y, z ∉ f '' M := hMcompact.isClosed.isOpen_compl.mem_nhds hy
  have hold : ∀ᶠ z in 𝓝 y, P ∩ f ⁻¹' {z} = T ∩ f ⁻¹' {z} := by
    filter_upwards [havoid] with z hz
    apply Subset.antisymm
    · intro p hp
      refine ⟨?_, hp.2⟩
      by_cases hpl : p.2 ≤ l
      · exact Or.inl ⟨hp.1.1, hp.1.2.1, hpl⟩
      · by_cases hpr : r ≤ p.2
        · exact Or.inr ⟨hp.1.1, hpr, hp.1.2.2⟩
        · exact (hz ⟨p, ⟨hp.1.1, (not_le.mp hpl).le, (not_le.mp hpr).le⟩, hp.2⟩).elim
    · exact fun p hp => ⟨hTP hp.1, hp.2⟩
  have hρ : IsPLHomeomorphOn ρ Q T :=
    retainedInput_isPLHomeomorphOn_outerBands hB hψ ha hab hb hc0 hc hd hd1
  have hkPL : IsPiecewiseAffineOn k P := splice_isPiecewiseAffineOn hB hf hψ ha01 hb01 hpair
  have hband : ∀ p ∈ P, c ≤ p.2 → p.2 ≤ d → ρ p ∈ M := by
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
  have hnew : ∀ᶠ z in 𝓝 y, Q ∩ (f ∘ ρ) ⁻¹' {z} = P ∩ k ⁻¹' {z} := by
    filter_upwards [havoid] with z hz
    apply Subset.antisymm
    · intro p hp
      refine ⟨hQP hp.1, ?_⟩
      exact (splice_eq_comp_retained B f a b ψ p).trans hp.2
    · intro p hp
      have hkp : f (ρ p) = z := (splice_eq_comp_retained B f a b ψ p).symm.trans hp.2
      refine ⟨?_, hkp⟩
      by_cases hpc : p.2 ≤ c
      · exact Or.inl ⟨hp.1.1, hp.1.2.1, hpc⟩
      · by_cases hpd : d ≤ p.2
        · exact Or.inr ⟨hp.1.1, hpd, hp.1.2.2⟩
        · exact (hz ⟨ρ p, hband p hp.1 (not_le.mp hpc).le (not_le.mp hpd).le, hkp⟩).elim
  have hcT := hcross.of_eventually_eq_fiber (hf.continuousOn.mono hTP) hold
  have hcQ := hcT.precomp_isPLHomeomorphOn hρ
  exact hcQ.of_eventually_eq_fiber hkPL.continuousOn hnew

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

theorem retainedInput_ne_upper {B : Set S} (ψ : S → S) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {p : S × ℝ} (hp : p ∈ B ×ˢ Icc (0 : ℝ) 1) (z : S) :
    retainedInput B a b ψ p ≠ (z, b) := by
  intro heq
  have ht := congrArg Prod.snd heq
  by_cases hhalf : p.2 ≤ 1 / 2
  · rw [retainedInput_lower a b ψ hp hhalf] at ht
    dsimp [lowerInput] at ht
    have : (2 * a) * p.2 ≤ a := by nlinarith
    linarith
  · rw [retainedInput_upper a b ψ (not_le.mp hhalf)] at ht
    dsimp [upperInput] at ht
    have : b < (2 * (1 - b)) * p.2 + (2 * b - 1) := by
      nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 2 * p.2 - 1 by linarith)]
    linarith

theorem splice_at_half {B : Set S} {f : S × ℝ → F} {ψ : S → S} {a b : ℝ}
    (hpair : ∀ z ∈ B, f (ψ z, a) = f (z, b))
    {p : S × ℝ} (hp : p ∈ B ×ˢ Icc (0 : ℝ) 1) (ht : p.2 = 1 / 2) :
    splice B f a b ψ p = f (p.1, b) := by
  rw [splice_eq_comp_retained, retainedInput_lower a b ψ hp ht.le]
  change f (ψ p.1, (2 * a) * p.2) = f (p.1, b)
  rw [ht, show (2 * a) * (1 / 2) = a by ring]
  exact hpair p.1 hp.1

theorem splice_double_avoids_upper
    {B : Set S} {f : S × ℝ → F} {ψ : S → S}
    (hψ : IsPLHomeomorphOn ψ B B) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hfiber : ∀ z ∈ B, ∀ x ∈ B ×ˢ Icc (0 : ℝ) 1, f x = f (z, b) →
      x = (ψ z, a) ∨ x = (z, b)) {y : F}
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
      (splice_eq_comp_retained B f a b ψ w).symm.trans (hwy.trans hzy.symm)
    rcases hfiber z hz _ (hmap hw) hfy with hlow | hupp
    · exact hlow
    · exact (retainedInput_ne_upper ψ ha hab hb hw z hupp).elim
  exact hpq (retainedInput_injOn hψ.bijOn.injOn ha hab hb hp hq
    ((hsingle p hp hpy).trans (hsingle q hq hqy).symm))

/-- The closed middle band is selected internally from the two actual
new preimages.  The two-sheet bound proves that it avoids the complete
old fiber, so no normality conclusion is supplied as an assumption. -/
theorem normalCrossing_splice_of_double
    {B : Set S} (hB : IsPolyhedron B) {f : S × ℝ → F}
    (hf : IsPiecewiseAffineOn f (B ×ˢ Icc (0 : ℝ) 1))
    {ψ : S → S} (hψ : IsPLHomeomorphOn ψ B B) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hpair : ∀ z ∈ B, f (ψ z, a) = f (z, b))
    {Bd : Set F} {y : F}
    (hy : y ∈ doublePointSet (splice B f a b ψ) (B ×ˢ Icc (0 : ℝ) 1))
    (hnotupper : y ∉ f '' (B ×ˢ {b}))
    (hcard : ((B ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' {y}).encard ≤ 2)
    (hcross : HasPLNormalDoubleCrossingAt f (B ×ˢ Icc (0 : ℝ) 1) Bd y) :
    HasPLNormalDoubleCrossingAt (splice B f a b ψ) (B ×ˢ Icc (0 : ℝ) 1) Bd y := by
  obtain ⟨p, hp, q, hq, hpq, hpy, hqy⟩ := hy
  let ρ := retainedInput B a b ψ
  have hpnot : p.2 ≠ 1 / 2 := by
    intro ht
    exact hnotupper ⟨(p.1, b), ⟨hp.1, rfl⟩, (splice_at_half hpair hp ht).symm.trans hpy⟩
  have hqnot : q.2 ≠ 1 / 2 := by
    intro ht
    exact hnotupper ⟨(q.1, b), ⟨hq.1, rfl⟩, (splice_at_half hpair hq ht).symm.trans hqy⟩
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
  have hfp : f (ρ p) = y := (splice_eq_comp_retained B f a b ψ p).symm.trans hpy
  have hfq : f (ρ q) = y := (splice_eq_comp_retained B f a b ψ q).symm.trans hqy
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
  exact normalCrossing_splice_of_avoids_middle hB hf hψ ha hab hb hc0 hc hd hd1 hpair havoid hcross

/-- The actual paired-circle splice inherits every remaining normal
PL crossing.  The seam exclusion and the closed bands are both proved. -/
theorem normalCrossing_splice_of_exact_pair
    {B : Set S} (hB : IsPolyhedron B) {f : S × ℝ → F}
    (hf : IsPiecewiseAffineOn f (B ×ˢ Icc (0 : ℝ) 1))
    {ψ : S → S} (hψ : IsPLHomeomorphOn ψ B B) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hpair : ∀ z ∈ B, f (ψ z, a) = f (z, b))
    (hfiber : ∀ z ∈ B, ∀ x ∈ B ×ˢ Icc (0 : ℝ) 1, f x = f (z, b) →
      x = (ψ z, a) ∨ x = (z, b))
    {Bd : Set F} {y : F}
    (hy : y ∈ doublePointSet (splice B f a b ψ) (B ×ˢ Icc (0 : ℝ) 1))
    (hcard : ((B ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' {y}).encard ≤ 2)
    (hcross : HasPLNormalDoubleCrossingAt f (B ×ˢ Icc (0 : ℝ) 1) Bd y) :
    HasPLNormalDoubleCrossingAt (splice B f a b ψ) (B ×ˢ Icc (0 : ℝ) 1) Bd y :=
  normalCrossing_splice_of_double hB hf hψ ha hab hb hpair hy
    (splice_double_avoids_upper hψ ha hab hb hfiber hy) hcard hcross

end RauzyN4.AnnulusSpliceNormal
