import ATopology
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A finite translation cover obstructs pure point spectrum

All norms and spans below are on actual complex L² classes. The geometric
hypothesis is independent of a measure. Trial translations may vary with the
pair of scales, and the successful trial may depend arbitrarily on the state.

The pullback construction and compact approximation argument adapt only the
generic parts of PSpectrumDynamics.lean and PSpectrumHilbert.lean from
PlanarThreePisot (0977629191c0d639cada9054209cd03645e5d51d).
-/

noncomputable section
open Set MeasureTheory
open scoped symmDiff ENNReal

namespace Aperiodic76
namespace Spectrum

/-- A single finite index type bounds the number of trials at every pair of
scales. The trial family is chosen before the state. -/
def FiniteTranslationCover {G X : Type*} (act : G → X → X) (B : Set X)
    (t : ℕ → G) (n₀ gap : ℕ) (ι : Type*) [Finite ι] : Prop :=
  ∀ m n : ℕ, n₀ ≤ n → n + gap ≤ m → ∃ trial : ι → G, ∀ x, ∃ i,
    ¬ (act (trial i) (act (t m) x) ∈ B ↔ act (trial i) (act (t n) x) ∈ B)

/-- The oriented tests of the geometric construction suffice. -/
theorem FiniteTranslationCover.of_ordered {G X ι : Type*} [Finite ι]
    {act : G → X → X} {B : Set X} {t : ℕ → G} {n₀ gap : ℕ}
    (h : ∀ m n : ℕ, n₀ ≤ n → n + gap ≤ m → ∃ trial : ι → G, ∀ x, ∃ i,
      act (trial i) (act (t m) x) ∈ B ∧ act (trial i) (act (t n) x) ∉ B) :
    FiniteTranslationCover act B t n₀ gap ι := by
  intro m n hn hmn
  obtain ⟨trial, ht⟩ := h m n hn hmn
  refine ⟨trial, fun x => ?_⟩
  obtain ⟨i, hi, hi'⟩ := ht x
  exact ⟨i, fun he => hi' (he.mp hi)⟩

section Approximation
variable {G H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Uniform approximation by compact sets yields finite nets. -/
private theorem totallyBounded_of_compact_approx {Y : Type*} [MetricSpace Y] {S : Set Y}
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set Y, IsCompact K ∧ ∀ x ∈ S, ∃ y ∈ K, dist x y < ε) :
    TotallyBounded S := by
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨K, hk, hnear⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hnet⟩ := Metric.totallyBounded_iff.mp hk.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hnear x hx
  obtain ⟨z, hz, hd⟩ := mem_iUnion₂.mp (hnet hy)
  exact mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball.mpr ((dist_triangle x y z).trans_lt
    ((add_lt_add hxy (Metric.mem_ball.mp hd)).trans_eq (add_halves ε)))⟩

/-- The orbit of each vector in the closed span of joint phase eigenvectors
is totally bounded. No continuity assumption on the parameter is needed. -/
theorem totallyBounded_of_mem_closure_span (U : G → H ≃ₗᵢ[ℂ] H) {E : Set H}
    (hE : ∀ y ∈ E, ∀ g, ∃ c : Circle, U g y = (c : ℂ) • y) {x : H}
    (hx : x ∈ closure (Submodule.span ℂ E : Set H)) :
    TotallyBounded (range fun g => U g x) := by
  have hspan (y : H) (hy : y ∈ Submodule.span ℂ E) :
      ∃ K : Set H, IsCompact K ∧ ∀ g, U g y ∈ K := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      have hc : Continuous fun c : Circle => (c : ℂ) • y :=
        continuous_subtype_val.smul continuous_const
      refine ⟨_, isCompact_range hc, fun g => ?_⟩
      obtain ⟨c, he⟩ := hE y hy g
      exact ⟨c, he.symm⟩
    | zero => exact ⟨{0}, isCompact_singleton, by simp⟩
    | add y z _ _ ihy ihz =>
      obtain ⟨K, hk, hy⟩ := ihy
      obtain ⟨L, hl, hz⟩ := ihz
      refine ⟨_, (hk.prod hl).image (continuous_fst.add continuous_snd), fun g => ?_⟩
      exact ⟨(U g y, U g z), ⟨hy g, hz g⟩, (map_add (U g) y z).symm⟩
    | smul a y _ ih =>
      obtain ⟨K, hk, hy⟩ := ih
      refine ⟨_, hk.image (show Continuous fun z : H => a • z from
        continuous_const.smul continuous_id), fun g => ?_⟩
      exact ⟨U g y, hy g, (map_smul (U g) a y).symm⟩
  refine totallyBounded_of_compact_approx fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨K, hk, hyK⟩ := hspan y hy
  refine ⟨K, hk, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact ⟨U g y, hyK g, by rwa [LinearIsometryEquiv.dist_map]⟩

/-- A Cauchy subsequence would eventually have close terms even with the
prescribed gap between the original indices. -/
theorem not_totallyBounded_of_gap {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {S : Set Y} {u : ℕ → Y} (hu : ∀ n, u n ∈ S) {n₀ gap : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ m n, n₀ ≤ n → n + gap ≤ m → δ ≤ dist (u m) (u n) ^ 2) :
    ¬ TotallyBounded S := by
  intro h
  have hc := h.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨_, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := u) fun n => subset_closure (hu n)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq _ (Real.sqrt_pos_of_pos hδ)
  let i := max N n₀
  have hi : N ≤ i := le_max_left _ _
  have hiφ : i ≤ φ i := hφ.id_le i
  have hn : n₀ ≤ φ i := (le_max_right N n₀).trans hiφ
  have hm : φ i + gap ≤ φ (φ i + gap) := hφ.id_le _
  have hclose := hN (φ i + gap) ((hi.trans hiφ).trans (Nat.le_add_right _ _)) i hi
  exact (hsep _ _ hn hm).not_gt ((Real.lt_sqrt dist_nonneg).mp hclose)

end Approximation

/-- A measure-preserving action, usable in either real-plane coordinate system.
Each translation is measurable. The state space need not have a topology. -/
structure PlaneAction (G : Type*) [AddCommGroup G] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) where
  act : G → X → X
  zero_act : ∀ x, act 0 x = x
  add_act : ∀ s t x, act (s + t) x = act s (act t x)
  preserves : ∀ t, MeasurePreserving (act t) μ μ

namespace PlaneAction

variable {G X : Type*} [AddCommGroup G] [MeasurableSpace X] {μ : Measure X}
    (A : PlaneAction G μ)

private def pull (t : G) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (A.act t) (A.preserves t)

private theorem pull_add (s t : G) (g : Lp ℂ 2 μ) :
    A.pull (s + t) g = A.pull s (A.pull t g) := by
  have he : A.act (s + t) = A.act t ∘ A.act s := by
    rw [add_comm]
    exact funext (A.add_act t s)
  change Lp.compMeasurePreserving _ (A.preserves (s + t)) g =
    Lp.compMeasurePreserving _ (A.preserves s) (Lp.compMeasurePreserving _ (A.preserves t) g)
  rw [← Lp.compMeasurePreserving_comp_apply]
  congr 2

private theorem pull_zero (g : Lp ℂ 2 μ) : A.pull 0 g = g := by
  have he : A.act 0 = id := funext A.zero_act
  change Lp.compMeasurePreserving _ (A.preserves 0) g = g
  convert! Lp.compMeasurePreserving_id_apply g using 2
  congr 1

/-- Pullback by the specified translation on actual complex L². -/
def koopman (t : G) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (A.pull t) fun g =>
    ⟨A.pull (-t) g, by rw [← A.pull_add, add_neg_cancel, A.pull_zero]⟩

theorem koopman_ae (t : G) (g : Lp ℂ 2 μ) :
    A.koopman t g =ᵐ[μ] g ∘ A.act t :=
  Lp.coeFn_compMeasurePreserving g (A.preserves t)

theorem koopman_add (s t : G) (g : Lp ℂ 2 μ) :
    A.koopman (s + t) g = A.koopman s (A.koopman t g) :=
  A.pull_add s t g

@[simp] theorem koopman_zero (g : Lp ℂ 2 μ) : A.koopman 0 g = g :=
  A.pull_zero g

/-- Both orders of disagreement count. -/
def disagreement (B : Set X) (s t : G) : Set X :=
  (A.act s ⁻¹' B) ∆ (A.act t ⁻¹' B)

theorem measurableSet_disagreement {B : Set X} (hB : MeasurableSet B) (s t : G) :
    MeasurableSet (A.disagreement B s t) :=
  (hB.preimage (A.preserves s).measurable).symmDiff (hB.preimage (A.preserves t).measurable)

theorem mem_disagreement {B : Set X} {s t : G} {x : X} :
    x ∈ A.disagreement B s t ↔ ¬ (A.act s x ∈ B ↔ A.act t x ∈ B) := by
  rw [disagreement, mem_symmDiff]
  simp only [mem_preimage]
  tauto

variable [IsProbabilityMeasure μ] {B : Set X}

/-- Complex L² class of the indicator of a measurable event. -/
def observable (μ : Measure X) [IsProbabilityMeasure μ] (hB : MeasurableSet B) : Lp ℂ 2 μ :=
  indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℂ)

theorem observable_ae (μ : Measure X) [IsProbabilityMeasure μ] (hB : MeasurableSet B) :
    observable μ hB =ᵐ[μ] B.indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn

theorem koopman_observable (hB : MeasurableSet B) (s : G) :
    A.koopman s (observable μ hB) = observable μ (hB.preimage (A.preserves s).measurable) :=
  Lp.indicatorConstLp_compMeasurePreserving hB (measure_ne_top μ B) (1 : ℂ) (A.preserves s)

/-- The exact indicator identity, with the real measure of disagreement. -/
theorem norm_sub_sq_eq_measureReal (hB : MeasurableSet B) (s t : G) :
    ‖A.koopman s (observable μ hB) - A.koopman t (observable μ hB)‖ ^ 2 =
      μ.real (A.disagreement B s t) := by
  rw [← dist_eq_norm, A.koopman_observable, A.koopman_observable]
  unfold observable disagreement
  rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp (by norm_num) (by simp),
    norm_one, one_mul, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg]

/-- Finite subadditivity and preservation turn a translation cover into a
quantitative lower bound. Nonemptiness of the index type follows from the cover. -/
theorem measureReal_lower_of_cover {D : Set X} (hD : MeasurableSet D)
    {ι : Type*} [Fintype ι] (trial : ι → G)
    (h : ∀ x, ∃ i, A.act (trial i) x ∈ D) :
    (Fintype.card ι : ℝ)⁻¹ ≤ μ.real D := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨i, _⟩ := h x
  have : Nonempty ι := ⟨i⟩
  have hpos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (inv_le_iff_one_le_mul₀ hpos).mpr
  have hcov : (⋃ i, A.act (trial i) ⁻¹' D) = univ := iUnion_eq_univ_iff.mpr h
  calc
    (1 : ℝ) = μ.real (⋃ i, A.act (trial i) ⁻¹' D) := by rw [hcov, probReal_univ]
    _ ≤ ∑ i, μ.real (A.act (trial i) ⁻¹' D) := measureReal_iUnion_fintype_le _
    _ = ∑ _i : ι, μ.real D :=
      Finset.sum_congr rfl fun i _ => (A.preserves (trial i)).measureReal_preimage
        hD.nullMeasurableSet
    _ = μ.real D * (Fintype.card ι : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

omit [IsProbabilityMeasure μ] in
/-- Commutativity puts the trial on the state, producing an actual cover by
preimages of the one disagreement set. -/
theorem cover_disagreement {s t : G} {ι : Type*} {trial : ι → G}
    (h : ∀ x, ∃ i, ¬ (A.act (trial i) (A.act s x) ∈ B ↔
      A.act (trial i) (A.act t x) ∈ B)) :
    ∀ x, ∃ i, A.act (trial i) x ∈ A.disagreement B s t := by
  intro x
  obtain ⟨i, hi⟩ := h x
  refine ⟨i, A.mem_disagreement.mpr ?_⟩
  rwa [← A.add_act, ← A.add_act, add_comm s, add_comm t, A.add_act, A.add_act]

variable {t : ℕ → G} {n₀ gap : ℕ} {ι : Type*}

/-- The two-scale estimate. The cardinality is independent of both indices. -/
theorem norm_sub_sq_lower_of_finiteCover [Fintype ι] (hB : MeasurableSet B)
    (hcover : FiniteTranslationCover A.act B t n₀ gap ι)
    {m n : ℕ} (hn : n₀ ≤ n) (hmn : n + gap ≤ m) :
    (Fintype.card ι : ℝ)⁻¹ ≤
      ‖A.koopman (t m) (observable μ hB) - A.koopman (t n) (observable μ hB)‖ ^ 2 := by
  obtain ⟨trial, htrial⟩ := hcover m n hn hmn
  rw [A.norm_sub_sq_eq_measureReal]
  exact A.measureReal_lower_of_cover (A.measurableSet_disagreement hB _ _) trial
    (A.cover_disagreement htrial)

variable [Finite ι]

/-- The observable itself witnesses an orbit that is not totally bounded. -/
theorem not_totallyBounded_of_finiteCover (hB : MeasurableSet B)
    (hcover : FiniteTranslationCover A.act B t n₀ gap ι) :
    ¬ TotallyBounded (range fun s => A.koopman s (observable μ hB)) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨_, htrial⟩ := hcover (n₀ + gap) n₀ le_rfl le_rfl
  obtain ⟨i, _⟩ := htrial x
  have : Nonempty ι := ⟨i⟩
  have hpos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine not_totallyBounded_of_gap (n₀ := n₀) (gap := gap)
    (u := fun n => A.koopman (t n) (observable μ hB)) (fun n => mem_range_self (t n))
    (inv_pos.mpr hpos) ?_
  intro m n hn hmn
  rw [dist_eq_norm]
  exact A.norm_sub_sq_lower_of_finiteCover hB hcover hn hmn

/-- The same obstruction applies to any family of joint phase eigenvectors. -/
theorem not_dense_of_phase_eigenfamily (hB : MeasurableSet B)
    (hcover : FiniteTranslationCover A.act B t n₀ gap ι) {E : Set (Lp ℂ 2 μ)}
    (hE : ∀ y ∈ E, ∀ s, ∃ c : Circle, A.koopman s y = (c : ℂ) • y) :
    ¬ Dense (Submodule.span ℂ E : Set (Lp ℂ 2 μ)) := by
  intro hd
  exact A.not_totallyBounded_of_finiteCover hB hcover
    (totallyBounded_of_mem_closure_span A.koopman hE (hd (observable μ hB)))

/-- Negative spectral bridge on complex L² for every preserving probability. -/
theorem not_dense_of_finiteCover [TopologicalSpace G] (hB : MeasurableSet B)
    (hcover : FiniteTranslationCover A.act B t n₀ gap ι) :
    ¬ Dense (Submodule.span ℂ {g : Lp ℂ 2 μ | ∃ χ : AddChar G Circle,
      Continuous χ ∧ ∀ s, A.koopman s g = (χ s : ℂ) • g} : Set (Lp ℂ 2 μ)) := by
  apply A.not_dense_of_phase_eigenfamily hB hcover
  rintro g ⟨χ, _, hg⟩ s
  exact ⟨χ s, hg s⟩

end PlaneAction
end Spectrum

namespace Hull
open Spectrum

variable {r : Rule}

/-- Some labelled anchor lies in the physical window, with no label restriction. -/
def anchorEvent (r : Rule) (W : Set P) : Set (Hull r) :=
  {U | ∃ i : Label, ∃ a : P, (i, a) ∈ U.1 ∧ a ∈ W}

/-- A witnessing anchor persists under a sufficiently close match. -/
theorem isOpen_anchorEvent {W : Set P} (hW : IsOpen W) :
    IsOpen (anchorEvent r W) := by
  rintro U ⟨i, a, ha, haW⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hW a haW
  refine ⟨‖a‖, ε, hε, ?_⟩
  rintro V ⟨v, hv, he⟩
  refine ⟨i, a + v, (he i a le_rfl).mp ha, hb ?_⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hv

/-- The positive parameter convention subtracts the trial from the anchor. -/
theorem act_mem_anchorEvent_iff {W : Set P} {U : Hull r} {s : P} :
    act s U ∈ anchorEvent r W ↔ ∃ i : Label, ∃ a : P, (i, a) ∈ U.1 ∧ a - s ∈ W := by
  constructor
  · rintro ⟨i, a, ha, hw⟩
    exact ⟨i, a + s, ha, by simpa using hw⟩
  · rintro ⟨i, a, ha, hw⟩
    exact ⟨i, a - s, by simpa using ha, hw⟩

/-- The open sup-norm ball event of §7, expressed in the two real coordinates. -/
def anchorBox (r : Rule) (ρ : ℝ) : Set (Hull r) :=
  anchorEvent r {a | |a.re| < ρ ∧ |a.im| < ρ}

theorem isOpen_anchorBox (r : Rule) (ρ : ℝ) : IsOpen (anchorBox r ρ) :=
  isOpen_anchorEvent ((isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const))

theorem measurableSet_anchorBox (r : Rule) (ρ : ℝ) : MeasurableSet (anchorBox r ρ) :=
  (isOpen_anchorBox r ρ).measurableSet

theorem act_mem_anchorBox_iff {ρ : ℝ} {U : Hull r} {s : P} :
    act s U ∈ anchorBox r ρ ↔ ∃ i : Label, ∃ a : P, (i, a) ∈ U.1 ∧
      |(a - s).re| < ρ ∧ |(a - s).im| < ρ :=
  act_mem_anchorEvent_iff

variable {μ : Measure (Hull r)}

/-- The actual hull action in complex coordinates on the real plane. -/
def planeAction (hμ : ∀ s : P, MeasurePreserving (act s) μ μ) : PlaneAction P μ where
  act := act
  zero_act := act_zero
  add_act := act_add
  preserves := hμ

/-- The same action in the Cartesian parametrization of the real plane. -/
def planeActionReal (hμ : ∀ s : ℝ × ℝ, MeasurePreserving (actReal s) μ μ) :
    PlaneAction (ℝ × ℝ) μ where
  act := actReal
  zero_act x := by simp [actReal]
  add_act s t x := by simp only [actReal, map_add, act_add]
  preserves := hμ

variable {t : ℕ → P} {n₀ gap : ℕ} {ι : Type*} [Finite ι]

/-- Transfer a geometric cover in physical coordinates to the real-plane action.
The number of trials and the scale bounds are unchanged. -/
theorem finiteCover_actReal {B : Set (Hull r)}
    (hcover : FiniteTranslationCover act B t n₀ gap ι) :
    FiniteTranslationCover actReal B (fun n => ofRealPlane.symm (t n)) n₀ gap ι := by
  intro m n hn hmn
  obtain ⟨trial, ht⟩ := hcover m n hn hmn
  refine ⟨fun i => ofRealPlane.symm (trial i), fun U => ?_⟩
  obtain ⟨i, hi⟩ := ht U
  exact ⟨i, by simpa only [actReal, ContinuousLinearEquiv.apply_symm_apply] using hi⟩

variable [IsProbabilityMeasure μ] {ρ : ℝ}

/-- Hull specialization with the actual pullback displayed in the conclusion. -/
theorem not_dense_of_anchor_cover (hμ : ∀ s : P, MeasurePreserving (act s) μ μ)
    (hcover : FiniteTranslationCover act (anchorBox r ρ) t n₀ gap ι) :
    ¬ Dense (Submodule.span ℂ {g : Lp ℂ 2 μ | ∃ χ : AddChar P Circle,
      Continuous χ ∧ ∀ s, Lp.compMeasurePreserving (act s) (hμ s) g = (χ s : ℂ) • g}
      : Set (Lp ℂ 2 μ)) :=
  (planeAction hμ).not_dense_of_finiteCover (measurableSet_anchorBox r ρ) hcover

/-- Cartesian joint characters with a cover proved in physical coordinates. -/
theorem not_dense_real_of_anchor_cover
    (hμ : ∀ s : ℝ × ℝ, MeasurePreserving (actReal s) μ μ)
    (hcover : FiniteTranslationCover act (anchorBox r ρ) t n₀ gap ι) :
    ¬ Dense (Submodule.span ℂ {g : Lp ℂ 2 μ | ∃ χ : AddChar (ℝ × ℝ) Circle,
      Continuous χ ∧ ∀ s, Lp.compMeasurePreserving (actReal s) (hμ s) g = (χ s : ℂ) • g}
      : Set (Lp ℂ 2 μ)) :=
  (planeActionReal hμ).not_dense_of_finiteCover (measurableSet_anchorBox r ρ)
    (finiteCover_actReal hcover)

end Hull
end Aperiodic76

#print axioms Aperiodic76.Spectrum.totallyBounded_of_mem_closure_span
#print axioms Aperiodic76.Spectrum.not_totallyBounded_of_gap
#print axioms Aperiodic76.Spectrum.PlaneAction.koopman_ae
#print axioms Aperiodic76.Spectrum.PlaneAction.norm_sub_sq_eq_measureReal
#print axioms Aperiodic76.Spectrum.PlaneAction.measureReal_lower_of_cover
#print axioms Aperiodic76.Spectrum.PlaneAction.norm_sub_sq_lower_of_finiteCover
#print axioms Aperiodic76.Spectrum.PlaneAction.not_totallyBounded_of_finiteCover
#print axioms Aperiodic76.Spectrum.PlaneAction.not_dense_of_finiteCover
#print axioms Aperiodic76.Hull.isOpen_anchorBox
#print axioms Aperiodic76.Hull.not_dense_of_anchor_cover
#print axioms Aperiodic76.Hull.not_dense_real_of_anchor_cover
