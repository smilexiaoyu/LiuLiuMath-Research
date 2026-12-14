import AFiniteCoverSpectrum

/-!
# Choosing the three finite sets of trials in the two-scale argument

The input is local geometry on the actual hull: after approximating two
normalized centers, there is a common large-scale anchor missing at the
smaller scale. Cross-translation separation prevents a nearby replacement.
The centers and the anchor may depend on the state, with no measurability
condition. The output is the measure-independent cover used by the bridge.
-/

noncomputable section
open Set MeasureTheory
namespace Aperiodic76.Hull
open Spectrum

namespace Trial

/-- Closed coordinate bounds on the physical plane. -/
def InBox (R : ℝ) (x : P) : Prop := |x.re| ≤ R ∧ |x.im| ≤ R

/-- Strict approximation in the two coordinates. -/
def Near (ε : ℝ) (x y : P) : Prop := |(x - y).re| < ε ∧ |(x - y).im| < ε

/-- A finite net with centers in the box and strict approximation errors. -/
theorem exists_net (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset P, (∀ i ∈ F, InBox R i) ∧
      ∀ x, InBox R x → ∃ i ∈ F, Near ε x i := by
  have hc : IsCompact {x : P | InBox R x} := by
    let I := Set.Icc (-R) R
    have hi : IsCompact I := isCompact_Icc
    have he : {x : P | InBox R x} = ofRealPlane '' (I ×ˢ I) := by
      rw [ContinuousLinearEquiv.image_eq_preimage_symm]
      ext x
      simp [InBox, ofRealPlane, I, abs_le]
      tauto
    rw [he]
    exact (hi.prod hi).image ofRealPlane.continuous
  obtain ⟨F, hs, hf, hnet⟩ := Metric.finite_approx_of_totallyBounded hc.totallyBounded ε hε
  refine ⟨hf.toFinset, fun i hi => hs (hf.mem_toFinset.mp hi), fun x hx => ?_⟩
  obtain ⟨i, hi, hd⟩ := mem_iUnion₂.mp (hnet hx)
  rw [Metric.mem_ball, dist_eq_norm] at hd
  exact ⟨i, hf.mem_toFinset.mpr hi, (Complex.abs_re_le_norm _).trans_lt hd,
    (Complex.abs_im_le_norm _).trans_lt hd⟩

theorem Near.common {ρ : ℝ} {a b k : P} (ha : Near ρ a k) (hb : Near ρ b k) :
    Near (2 * ρ) b a := by
  have h {x y z : ℝ} (hx : |x - z| < ρ) (hy : |y - z| < ρ) : |y - x| < 2 * ρ := by
    rw [abs_sub_comm x z] at hx
    rw [two_mul]
    exact (abs_sub_le y z x).trans_lt (add_lt_add hy hx)
  exact ⟨h ha.1 hb.1, h ha.2 hb.2⟩

end Trial

open Trial

/-- Local geometric input. The first center is in coordinates normalized at
scale m around zero. The second is normalized at scale n about the first
trial point. The final anchor lies within R of their combined placement. -/
def TwoScaleWitnesses (r : Rule) (t : ℕ → P) (n₀ gap : ℕ) (C R δ : ℝ) : Prop :=
  ∀ m n : ℕ, n₀ ≤ n → n + gap ≤ m → ∀ U : Hull r,
    ∃ g : P, InBox C g ∧ ∀ i : P, InBox C i → Near δ g i →
      ∃ h : P, InBox C h ∧ ∀ j : P, InBox C j → Near δ h j →
        ∃ a : P, InBox R (a - (inflate r m i + inflate r n j)) ∧
          (∃ l, (l, a) ∈ U.1) ∧ (∃ l, (l, a) ∈ (act (t m) U).1) ∧
          ∀ l, (l, a) ∉ (act (t n) U).1

/-- The cross-translation gap from §7.1 in its local uniqueness form. -/
def CrossSeparation (r : Rule) (t : ℕ → P) (n₀ : ℕ) (ρ : ℝ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → ∀ U : Hull r, ∀ l a, (l, a) ∈ U.1 →
    ∀ j b, (j, b) ∈ (act (t n) U).1 → Near (2 * ρ) b a → b = a

/-- Make the tests finite using two copies of the same net and an offset net.
Only the choices of successful indices depend on the tiling. -/
theorem finiteCover_of_twoScale {r : Rule} {t : ℕ → P} {n₀ gap : ℕ} {C R δ ρ : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hw : TwoScaleWitnesses r t n₀ gap C R δ)
    (hsep : CrossSeparation r t n₀ ρ) :
    ∃ F E : Finset P, FiniteTranslationCover act (anchorBox r ρ) t n₀ gap (↥F × ↥F × ↥E) := by
  obtain ⟨F, hF, hnet⟩ := exists_net C hδ
  obtain ⟨E, _, hoff⟩ := exists_net R hρ
  refine ⟨F, E, FiniteTranslationCover.of_ordered ?_⟩
  intro m n hn hmn
  let trial (p : ↥F × ↥F × ↥E) := inflate r m p.1 + inflate r n p.2.1 + p.2.2
  refine ⟨trial, fun U => ?_⟩
  obtain ⟨g, hg, hg'⟩ := hw m n hn hmn U
  obtain ⟨i, hi, hgi⟩ := hnet g hg
  obtain ⟨h, hh, hh'⟩ := hg' i (hF i hi) hgi
  obtain ⟨j, hj, hhj⟩ := hnet h hh
  obtain ⟨a, ha, ⟨l, hl⟩, ⟨q, hq⟩, hmiss⟩ := hh' j (hF j hj) hhj
  obtain ⟨k, hk, hak⟩ := hoff _ ha
  let p : ↥F × ↥F × ↥E := (⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩)
  have hnear : Near ρ a (trial p) := by
    change Near ρ a (inflate r m i + inflate r n j + k)
    simpa only [Near, sub_add_eq_sub_sub] using hak
  refine ⟨p, act_mem_anchorBox_iff.mpr ⟨q, a, hq, hnear⟩, ?_⟩
  intro hhit
  obtain ⟨j', b, hb, hb'⟩ := act_mem_anchorBox_iff.mp hhit
  have he := hsep n hn U l a hl j' b hb (hnear.common hb')
  exact hmiss j' (he ▸ hb)

/-- Real-plane conclusion directly from the two local geometric inputs. -/
theorem not_dense_real_of_twoScale {r : Rule} {μ : Measure (Hull r)}
    [IsProbabilityMeasure μ] (hμ : ∀ s : ℝ × ℝ, MeasurePreserving (actReal s) μ μ)
    {t : ℕ → P} {n₀ gap : ℕ} {C R δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hw : TwoScaleWitnesses r t n₀ gap C R δ) (hsep : CrossSeparation r t n₀ ρ) :
    ¬ Dense (Submodule.span ℂ {g : Lp ℂ 2 μ | ∃ χ : AddChar (ℝ × ℝ) Circle,
      Continuous χ ∧ ∀ s, Lp.compMeasurePreserving (actReal s) (hμ s) g = (χ s : ℂ) • g}
      : Set (Lp ℂ 2 μ)) := by
  obtain ⟨_, _, hcover⟩ := finiteCover_of_twoScale hδ hρ hw hsep
  exact not_dense_real_of_anchor_cover hμ hcover

end Aperiodic76.Hull

#print axioms Aperiodic76.Hull.Trial.exists_net
#print axioms Aperiodic76.Hull.finiteCover_of_twoScale
#print axioms Aperiodic76.Hull.not_dense_real_of_twoScale
