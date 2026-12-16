import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Linarith
import Mathlib
import RauzyN4.BingLocalizedInteriorFinish
set_option Elab.async false

/- BEGIN LocalizedBuffer -/
section OriginLocalizedBuffer

/-! The increment estimate for localized corrections, on the entire ambient space. -/
noncomputable section

open Set

namespace RauzyN4.LocalizedTerminal

variable {X : Type*} [MetricSpace X]

/-- The support test is made in the target coordinates before applying H. -/
theorem buffered_pair (D K : Set X) (H L : X → X) (a b : X) (r : ℝ)
    (hr : 0 < r) (buffer : ∀ p ∈ D, ∀ y, dist y p < 2 * r → y ∈ K)
    (fixed : ∀ p ∉ D, H p = p)
    (raw : dist a b < r) (localized : dist (L b) b < r)
    (agree : a ∈ K → b ∈ K → L b = a) :
    dist (H (L b)) (H a) < 2 * r := by
  have near : dist (L b) a < 2 * r := by
    calc
      dist (L b) a ≤ dist (L b) b + dist b a := dist_triangle _ _ _
      _ < 2 * r := by rw [dist_comm b a]; linarith
  by_cases ha : a ∈ D
  · have aa := buffer a ha a (by simpa using (show 0 < 2 * r by linarith))
    have ba := buffer a ha b (by rw [dist_comm b a]; linarith)
    rw [agree aa ba, dist_self]
    linarith
  by_cases hv : L b ∈ D
  · have av := buffer (L b) hv a (by rwa [dist_comm])
    have bv := buffer (L b) hv b (by rw [dist_comm b (L b)]; linarith)
    rw [agree av bv, dist_self]
    linarith
  rw [fixed _ hv, fixed _ ha]
  exact near

/-- Later corrections are composed on the input side of the accumulated map. -/
noncomputable def accumulate (L : ℕ → X ≃ₜ X) : ℕ → X ≃ₜ X
  | 0 => Homeomorph.refl X
  | n + 1 => (L n).trans (accumulate L n)

def corrected (u L : ℕ → X ≃ₜ X) (n : ℕ) : X ≃ₜ X :=
  (u n).trans (accumulate L n)

theorem accumulate_fixes (D : ℕ → Set X) (L : ℕ → X ≃ₜ X)
    (nested : ∀ n, D n ⊆ D (n + 1))
    (fixed : ∀ n p, p ∉ D (n + 1) → L n p = p) :
    ∀ n p, p ∉ D n → accumulate L n p = p := by
  intro n
  induction n with
  | zero => intro p _; rfl
  | succ n ih =>
    intro p hp
    change accumulate L n (L n p) = p
    rw [fixed n p hp]
    exact ih p (fun h => hp (nested n h))

/-- Both bounds and the buffer may be selected before choosing the raw subsequence. -/
theorem corrected_step (D K : ℕ → Set X) (u L : ℕ → X ≃ₜ X) (r : ℕ → ℝ)
    (positive : ∀ n, 0 < r n)
    (nested : ∀ n, D n ⊆ D (n + 1))
    (fixed : ∀ n p, p ∉ D (n + 1) → L n p = p)
    (buffer : ∀ n p, p ∈ D n → ∀ y, dist y p < 2 * r n → y ∈ K n)
    (raw : ∀ n x, dist (u n x) (u (n + 1) x) < r n)
    (localized : ∀ n b, dist (L n b) b < r n)
    (agree : ∀ n x, u n x ∈ K n → u (n + 1) x ∈ K n →
      L n (u (n + 1) x) = u n x) (n : ℕ) (x : X) :
    dist (corrected u L (n + 1) x) (corrected u L n x) < 2 * r n := by
  exact buffered_pair (D n) (K n) (accumulate L n) (L n)
    (u n x) (u (n + 1) x) (r n) (positive n) (buffer n)
    (accumulate_fixes D L nested fixed n) (raw n x) (localized n _) (agree n x)

end RauzyN4.LocalizedTerminal
end
end OriginLocalizedBuffer
/- END LocalizedBuffer -/

/- BEGIN LocalizedRadial -/
section OriginLocalizedRadial

/-! A radial compression with a fixed inner ball and an explicit extension of
bounded-displacement homeomorphisms across its outer wall. -/
noncomputable section
open Set Metric Filter Topology

namespace RauzyN4.LocalizedTerminal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def BoundedMove {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∃ M : ℝ, ∀ x, dist (f x) x ≤ M

theorem BoundedMove.symm {X : Type*} [PseudoMetricSpace X] {q : X ≃ₜ X}
    (h : BoundedMove q) : BoundedMove q.symm := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun x => by simpa [dist_comm] using hM (q.symm x)⟩

theorem BoundedMove.comp {X : Type*} [PseudoMetricSpace X] {f g : X → X}
    (hf : BoundedMove f) (hg : BoundedMove g) : BoundedMove (f ∘ g) := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  exact ⟨M + N, fun x => (dist_triangle (f (g x)) (g x) x).trans
    (add_le_add (hM _) (hN _))⟩

structure RadialWindow where
  s : ℝ
  r : ℝ
  hs : 0 < s
  hsr : s < r

namespace RadialWindow
variable (A : RadialWindow)

theorem hr : 0 < A.r := A.hs.trans A.hsr

def den (x : V) : ℝ := max (‖x‖ + (A.r - A.s)) A.r
def factor (x : V) : ℝ := A.r / A.den x
def pack (x : V) : V := A.factor x • x
def height (y : V) : ℝ := max 0 (min 1 ((A.r - ‖y‖) / (A.r - A.s)))

theorem den_pos (x : V) : 0 < A.den x := A.hr.trans_le (le_max_right _ _)
theorem factor_pos (x : V) : 0 < A.factor x := div_pos A.hr (A.den_pos x)
theorem factor_mul_den (x : V) : A.factor x * A.den x = A.r :=
  div_mul_cancel₀ _ (A.den_pos x).ne'

theorem norm_pack (x : V) : ‖A.pack x‖ = A.factor x * ‖x‖ := by
  simp [pack, norm_smul, Real.norm_eq_abs, abs_of_pos (A.factor_pos x)]

theorem norm_pack_lt (x : V) : ‖A.pack x‖ < A.r := by
  have h : ‖x‖ < A.den x :=
    lt_of_lt_of_le (by linarith [A.hsr] : ‖x‖ < ‖x‖ + (A.r - A.s)) (le_max_left _ _)
  rw [A.norm_pack, ← A.factor_mul_den x]
  exact mul_lt_mul_of_pos_left h (A.factor_pos x)

theorem pack_fixed {x : V} (h : ‖x‖ ≤ A.s) : A.pack x = x := by
  have h' : ‖x‖ + (A.r - A.s) ≤ A.r := by linarith
  simp [pack, factor, den, max_eq_right h', A.hr.ne']

theorem height_pack (x : V) : A.height (A.pack x) = A.factor x := by
  have hgap : 0 < A.r - A.s := sub_pos.mpr A.hsr
  by_cases hx : ‖x‖ ≤ A.s
  · have hd : A.den x = A.r := max_eq_right (by linarith)
    have hu : 1 ≤ (A.r - ‖x‖) / (A.r - A.s) := (le_div_iff₀ hgap).2 (by linarith)
    simp [A.pack_fixed hx, height, min_eq_left hu, factor, hd, A.hr.ne']
  · have hd : A.den x = ‖x‖ + (A.r - A.s) := max_eq_left (by linarith)
    have hf : A.factor x ≤ 1 := (div_le_one (A.den_pos x)).2 (le_max_right _ _)
    have he : (A.r - ‖A.pack x‖) / (A.r - A.s) = A.factor x := by
      apply (div_eq_iff hgap.ne').2
      rw [A.norm_pack]
      have hh := A.factor_mul_den x
      rw [hd] at hh
      linarith only [show A.factor x * ‖x‖ + A.factor x * (A.r - A.s) = A.r by
        simpa only [mul_add] using hh]
    simp [height, he, min_eq_right hf, max_eq_right (A.factor_pos x).le]

theorem height_pos {y : V} (hy : ‖y‖ < A.r) : 0 < A.height y :=
  lt_of_lt_of_le (lt_min zero_lt_one (div_pos (sub_pos.mpr hy) (sub_pos.mpr A.hsr)))
    (le_max_right _ _)

theorem height_zero {y : V} (hy : A.r ≤ ‖y‖) : A.height y = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy)
    (sub_pos.mpr A.hsr).le)

theorem pack_unheight {y : V} (hy : ‖y‖ < A.r) :
    A.pack ((A.height y)⁻¹ • y) = y := by
  have hgap := sub_pos.mpr A.hsr
  have ht := A.height_pos hy
  by_cases h : ‖y‖ ≤ A.s
  · have h1 : 1 ≤ (A.r - ‖y‖) / (A.r - A.s) :=
      (le_div_iff₀ hgap).2 (by linarith)
    have hh : A.height y = 1 := by simp [height, min_eq_left h1]
    simpa only [hh, inv_one, one_smul] using A.pack_fixed h
  · have h1 : (A.r - ‖y‖) / (A.r - A.s) ≤ 1 :=
      (div_le_one hgap).2 (by linarith)
    have h0 := div_pos (sub_pos.mpr hy) hgap
    have ht' : A.height y = (A.r - ‖y‖) / (A.r - A.s) := by
      simp [height, min_eq_right h1, max_eq_right h0.le]
    have eqn : A.height y * (A.r - A.s) = A.r - ‖y‖ := by
      rw [ht', div_mul_cancel₀ _ hgap.ne']
    have ht1 : A.height y ≤ 1 := ht' ▸ h1
    let z : V := (A.height y)⁻¹ • y
    have hz : ‖z‖ = ‖y‖ / A.height y := by
      simp only [z, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), div_eq_inv_mul]
    have hz' : A.s ≤ ‖z‖ := by
      rw [hz, le_div_iff₀ ht]
      exact (mul_le_of_le_one_right A.hs.le ht1).trans (le_of_not_ge h)
    have hd : A.den z = ‖z‖ + (A.r - A.s) := max_eq_left (by linarith)
    have hh : A.factor z = A.height y := by
      apply (div_eq_iff (A.den_pos z).ne').2
      rw [hd, hz, mul_add, mul_div_cancel₀ _ ht.ne', eqn]
      ring
    change A.factor z • ((A.height y)⁻¹ • y) = y
    rw [hh, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

theorem range_pack : Set.range (A.pack : V → V) = ball 0 A.r := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact mem_ball_zero_iff.mpr (A.norm_pack_lt x)
  · intro hy
    exact ⟨_, A.pack_unheight (mem_ball_zero_iff.mp hy)⟩

theorem continuous_height : Continuous (A.height : V → ℝ) := by unfold height; fun_prop

/-- The compression is globally 2-Lipschitz, in the norm defining the balls. -/
theorem pack_dist (x y : V) : dist (A.pack x) (A.pack y) ≤ 2 * dist x y := by
  have dh : |A.den y - A.den x| ≤ dist x y := by
    calc
      |A.den y - A.den x| ≤ |(‖y‖ + (A.r-A.s)) - (‖x‖ + (A.r-A.s))| :=
        abs_max_sub_max_le_abs _ _ _
      _ = |‖y‖ - ‖x‖| := by rw [add_sub_add_right_eq_sub]
      _ ≤ dist x y := by simpa only [dist_eq_norm, norm_sub_rev y x] using abs_norm_sub_norm_le y x
  have unscale (z : V) : A.den z • A.pack z = A.r • z := by
    rw [pack, smul_smul, mul_comm, A.factor_mul_den]
  have scalarDist : dist (A.den y • A.pack y) (A.den x • A.pack y) ≤ dist x y * A.r := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul dh (A.norm_pack_lt y).le (norm_nonneg _) dist_nonneg
  have m := dist_triangle (A.den x • A.pack x) (A.den y • A.pack y) (A.den x • A.pack y)
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (A.den_pos x),
    unscale x, unscale y, dist_smul₀, Real.norm_eq_abs, abs_of_pos A.hr] at m
  rw [unscale y] at scalarDist
  have small := mul_le_mul_of_nonneg_right (show A.r ≤ A.den x from le_max_right _ _)
    (dist_nonneg (x := A.pack x) (y := A.pack y))
  apply (mul_le_mul_iff_right₀ A.hr).mp
  nlinarith only [m, scalarDist, small]

theorem uniformContinuous_pack : UniformContinuous (A.pack : V → V) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  exact ⟨ε / 2, half_pos hε, fun {x y} h => lt_of_le_of_lt (A.pack_dist x y) (by linarith)⟩

end RadialWindow

/-- Homogenization. Its value at height zero is y, and the perturbation has
norm at most |t| times a single global displacement bound for g. -/
def perspective (g : V → V) (t : ℝ) (y : V) : V :=
  y + t • (g (t⁻¹ • y) - t⁻¹ • y)

theorem perspective_zero (g : V → V) (y : V) : perspective g 0 y = y := by simp [perspective]

theorem perspective_ne (g : V → V) {t : ℝ} (ht : t ≠ 0) (y : V) :
    perspective g t y = t • g (t⁻¹ • y) := by
  simp [perspective, smul_sub, smul_smul, ht] <;> abel

theorem continuous_perspective (g : V ≃ₜ V) (hg : BoundedMove g) :
    Continuous (fun p : ℝ × V => perspective g p.1 p.2) := by
  obtain ⟨M,hM⟩ := hg
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : p.1 = 0
  · let err (z : ℝ × V) := z.1 • (g (z.1⁻¹ • z.2) - z.1⁻¹ • z.2)
    have bound (z : ℝ × V) : ‖err z‖ ≤ |z.1| * M := by
      rw [show ‖err z‖ = |z.1| * dist (g (z.1⁻¹ • z.2)) (z.1⁻¹ • z.2) by
        simp only [err, norm_smul, Real.norm_eq_abs, dist_eq_norm]]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    have tz : Tendsto (fun z : ℝ × V => |z.1| * M) (𝓝 p) (𝓝 0) := by
      have hc : Continuous (fun z : ℝ × V => |z.1| * M) := by fun_prop
      simpa [h] using (hc.continuousAt (x := p)).tendsto
    have te : Tendsto err (𝓝 p) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) bound tz)
    have ts : Tendsto (fun z : ℝ × V => z.2 + err z) (𝓝 p) (𝓝 (p.2 + 0)) :=
      continuous_snd.continuousAt.tendsto.add te
    simpa only [ContinuousAt, perspective, err, h, zero_smul, add_zero] using ts
  · unfold perspective
    exact continuousAt_snd.add (continuousAt_fst.smul
      ((g.continuous.continuousAt.comp ((continuousAt_fst.inv₀ h).smul continuousAt_snd)).sub
        ((continuousAt_fst.inv₀ h).smul continuousAt_snd)))

namespace RadialWindow
variable (A : RadialWindow)

def liftDen (t : ℝ) (w : V) : ℝ := max (‖w‖ + (A.r - A.s) * t) (A.r * t)

def liftMap (g : V → V) (y : V) : V :=
  let t := A.height y
  let w := perspective g t y
  (max A.r ‖y‖ / A.liftDen t w) • w

theorem continuous_liftMap (g : V ≃ₜ V) (hg : BoundedMove g) :
    Continuous (A.liftMap (g : V → V)) := by
  let w := fun y : V => perspective g (A.height y) y
  have wc : Continuous w := (continuous_perspective g hg).comp
    (A.continuous_height.prodMk continuous_id)
  have dc : Continuous (fun y : V => A.liftDen (A.height y) (w y)) := by
    unfold liftDen
    exact (wc.norm.add (continuous_const.mul A.continuous_height)).max
      (continuous_const.mul A.continuous_height)
  have dp (y : V) : 0 < A.liftDen (A.height y) (w y) := by
    by_cases hy : ‖y‖ < A.r
    · exact lt_of_lt_of_le (mul_pos A.hr (A.height_pos hy)) (le_max_right _ _)
    · have ht := A.height_zero (le_of_not_gt hy)
      simp only [w, ht, perspective_zero, liftDen, mul_zero, add_zero, max_eq_left (norm_nonneg y)]
      exact A.hr.trans_le (le_of_not_gt hy)
  exact (((continuous_const.max continuous_norm).div dc (fun y => (dp y).ne')).smul wc)

theorem liftMap_outside (g : V → V) {y : V} (hy : A.r ≤ ‖y‖) : A.liftMap g y = y := by
  have hn : ‖y‖ ≠ 0 := (A.hr.trans_le hy).ne'
  simp [liftMap, A.height_zero hy, perspective_zero, liftDen, max_eq_right hy,
    max_eq_left (norm_nonneg y), hn]

theorem liftMap_pack (g : V → V) (x : V) : A.liftMap g (A.pack x) = A.pack (g x) := by
  let t := A.factor x
  have ht : 0 < t := A.factor_pos x
  have inv : t⁻¹ • A.pack x = x := by
    change t⁻¹ • (t • x) = x
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have pw : perspective g t (A.pack x) = t • g x := by rw [perspective_ne g ht.ne', inv]
  have dw : A.liftDen t (t • g x) = A.den (g x) * t := by
    rw [liftDen, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_comm t ‖g x‖,
      ← add_mul, ← max_mul_of_nonneg _ _ ht.le] <;> rfl
  change (max A.r ‖A.pack x‖ / A.liftDen (A.height (A.pack x))
    (perspective g (A.height (A.pack x)) (A.pack x))) •
    perspective g (A.height (A.pack x)) (A.pack x) = A.pack (g x)
  rw [A.height_pack, max_eq_left (A.norm_pack_lt x).le]
  change (A.r / A.liftDen t (perspective g t (A.pack x))) •
    perspective g t (A.pack x) = A.factor (g x) • g x
  rw [pw, dw, smul_smul]
  congr 1
  unfold factor
  field_simp [ht.ne', (A.den_pos (g x)).ne'] <;> ring

/-- A global homeomorphism constructed using the compressed correction on the open ball. -/
def liftHomeomorph (g : V ≃ₜ V) (hg : BoundedMove g) : V ≃ₜ V where
  toFun := A.liftMap g
  invFun := A.liftMap g.symm
  left_inv y := by
    by_cases hy : ‖y‖ < A.r
    · obtain ⟨x,rfl⟩ := A.range_pack.symm.subset (mem_ball_zero_iff.mpr hy)
      rw [A.liftMap_pack, A.liftMap_pack, g.symm_apply_apply]
    · rw [A.liftMap_outside _ (le_of_not_gt hy), A.liftMap_outside _ (le_of_not_gt hy)]
  right_inv y := by
    by_cases hy : ‖y‖ < A.r
    · obtain ⟨x,rfl⟩ := A.range_pack.symm.subset (mem_ball_zero_iff.mpr hy)
      rw [A.liftMap_pack, A.liftMap_pack, g.apply_symm_apply]
    · rw [A.liftMap_outside _ (le_of_not_gt hy), A.liftMap_outside _ (le_of_not_gt hy)]
  continuous_toFun := A.continuous_liftMap g hg
  continuous_invFun := A.continuous_liftMap g.symm hg.symm

end RadialWindow
end RauzyN4.LocalizedTerminal
end
end OriginLocalizedRadial
/- END LocalizedRadial -/

/- BEGIN LocalizedCharts -/
section OriginLocalizedCharts

noncomputable section
open Set Metric Filter Topology
namespace RauzyN4.LocalizedTerminal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def RadialWindow.packHomeomorph (A : RadialWindow) : V ≃ₜ ball (0 : V) A.r where
  toFun x := ⟨A.pack x, mem_ball_zero_iff.mpr (A.norm_pack_lt x)⟩
  invFun y := (A.height y.val)⁻¹ • y.val
  left_inv x := by
    change (A.height (A.pack x))⁻¹ • A.pack x = x
    rw [A.height_pack, RadialWindow.pack, smul_smul, inv_mul_cancel₀ (A.factor_pos x).ne', one_smul]
  right_inv y := Subtype.ext (A.pack_unheight (mem_ball_zero_iff.mp y.property))
  continuous_toFun := A.uniformContinuous_pack.continuous.subtype_mk _
  continuous_invFun := (((A.continuous_height.comp continuous_subtype_val).inv₀
    (fun y => (A.height_pos (mem_ball_zero_iff.mp y.property)).ne')).smul continuous_subtype_val)

structure SupportChart (V : Type*) [NormedAddCommGroup V] where
  window : RadialWindow
  chart : V ≃ₜ V
  move : BoundedMove chart

namespace SupportChart
variable (C : SupportChart V)

def core : Set V := C.chart '' closedBall 0 C.window.s
def support : Set V := C.chart '' closedBall 0 C.window.r
def coreOpen : Set V := C.chart '' ball 0 C.window.s
def supportOpen : Set V := C.chart '' ball 0 C.window.r

theorem coreOpen_subset : C.coreOpen ⊆ C.core := image_mono ball_subset_closedBall
theorem core_subset_supportOpen : C.core ⊆ C.supportOpen :=
  image_mono (closedBall_subset_ball C.window.hsr)
theorem supportOpen_subset : C.supportOpen ⊆ C.support := image_mono ball_subset_closedBall
theorem core_subset_support : C.core ⊆ C.support := C.core_subset_supportOpen.trans C.supportOpen_subset
theorem isOpen_coreOpen : IsOpen C.coreOpen := C.chart.isOpenMap _ isOpen_ball
theorem interior_support : interior C.support = C.supportOpen := by
  rw [support, ← C.chart.image_interior, interior_closedBall _ C.window.hr.ne'] <;> rfl

def compress (x : V) : V := C.chart (C.window.pack (C.chart.symm x))

def compressionHomeomorph : V ≃ₜ interior C.support :=
  ((C.chart.symm.trans C.window.packHomeomorph).trans (C.chart.image _)).trans
    (Homeomorph.setCongr C.interior_support.symm)

theorem range_compress : range C.compress = C.supportOpen := by
  ext b
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,mem_ball_zero_iff.mpr (C.window.norm_pack_lt (C.chart.symm x)),rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := C.window.range_pack.symm.subset hy
    exact ⟨C.chart x,by simp [compress]⟩

theorem compress_core {y : V} (hy : y ∈ C.core) : C.compress y = y := by
  rcases hy with ⟨x,hx,rfl⟩
  simp only [compress, Homeomorph.symm_apply_apply, C.window.pack_fixed (mem_closedBall_zero_iff.mp hx)]

theorem uniformContinuous_compress [ProperSpace V] : UniformContinuous C.compress := by
  let T := fun y : V => C.chart (C.window.liftMap C.chart.symm y)
  have cont : Continuous T := C.chart.continuous.comp
    (C.window.continuous_liftMap C.chart.symm C.move.symm)
  have unif := (isCompact_closedBall (0 : V) C.window.r).uniformContinuousOn_of_continuous
    cont.continuousOn
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨η,hη,hmod⟩ := Metric.uniformContinuousOn_iff.mp unif ε hε
  obtain ⟨δ,hδ,hpack⟩ := Metric.uniformContinuous_iff.mp
    (C.window.uniformContinuous_pack (V := V)) η hη
  refine ⟨δ,hδ,?_⟩
  intro x y hxy
  have mem (z : V) := mem_closedBall_zero_iff.mpr (C.window.norm_pack_lt z).le
  simpa only [T, C.window.liftMap_pack, compress] using
    hmod _ (mem x) _ (mem y) (hpack hxy)

def localize (g : V ≃ₜ V) (hg : BoundedMove g) : V ≃ₜ V :=
  let k := C.chart.trans (g.trans C.chart.symm)
  let hk : BoundedMove k := C.move.symm.comp (hg.comp C.move)
  C.chart.symm.trans ((C.window.liftHomeomorph k hk).trans C.chart)

theorem localize_compress (g : V ≃ₜ V) (hg : BoundedMove g) (x : V) :
    C.localize g hg (C.compress x) = C.compress (g x) := by
  change C.chart (C.window.liftMap (C.chart.trans (g.trans C.chart.symm))
    (C.chart.symm (C.chart (C.window.pack (C.chart.symm x))))) =
    C.chart (C.window.pack (C.chart.symm (g x)))
  rw [C.chart.symm_apply_apply, C.window.liftMap_pack]
  simp

theorem localize_off (g : V ≃ₜ V) (hg : BoundedMove g) {y : V} (hy : y ∉ C.supportOpen) :
    C.localize g hg y = y := by
  have out : C.window.r ≤ ‖C.chart.symm y‖ := by
    apply le_of_not_gt
    intro h
    exact hy ⟨_,mem_ball_zero_iff.mpr h,C.chart.apply_symm_apply y⟩
  change C.chart (C.window.liftMap _ (C.chart.symm y)) = y
  rw [C.window.liftMap_outside _ out, C.chart.apply_symm_apply]

theorem localize_core (g : V ≃ₜ V) (hg : BoundedMove g) {y : V}
    (hy : y ∈ C.core) (hgy : g y ∈ C.core) : C.localize g hg y = g y := calc
  C.localize g hg y = C.localize g hg (C.compress y) := congrArg _ (C.compress_core hy).symm
  _ = C.compress (g y) := C.localize_compress g hg y
  _ = g y := C.compress_core hgy

/-- The choice of δ precedes the choice of g. -/
theorem localize_control [ProperSpace V] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : V ≃ₜ V) (hg : BoundedMove g), (∀ x, dist (g x) x < δ) →
      ∀ y, dist (C.localize g hg y) y < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp C.uniformContinuous_compress ε hε
  refine ⟨δ,hδ,?_⟩
  intro g hg near y
  by_cases hy : y ∈ C.supportOpen
  · obtain ⟨x,rfl⟩ := C.range_compress.symm.subset hy
    rw [C.localize_compress]
    exact h (near x)
  · simpa only [C.localize_off g hg hy, dist_self] using hε

end SupportChart
end RauzyN4.LocalizedTerminal
end
end OriginLocalizedCharts
/- END LocalizedCharts -/

/- BEGIN LocalizedCapture -/
section OriginLocalizedCapture

noncomputable section
open Set Metric Filter Topology
namespace RauzyN4.LocalizedTerminal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

/-- Assumptions used before the final injectivity and connectedness argument.
Only the inside part of the closed-image equality is needed. -/
structure BallApproximation (V : Type*) [NormedAddCommGroup V] where
  stages : ℕ → V ≃ₜ V
  limit : V → V
  inside : Set V
  uniform : TendstoUniformly (fun n x => stages n x) limit atTop
  move : ∀ n, BoundedMove (stages n)
  isOpen_inside : IsOpen inside
  cover : inside ⊆ limit '' closedBall 0 1
  maps : MapsTo limit (ball 0 1) inside
  separate : ∀ x ∈ sphere 0 1, limit x ∉ inside

namespace BallApproximation
variable (A : BallApproximation V)

theorem continuous_limit : Continuous A.limit :=
  A.uniform.continuous (Eventually.of_forall fun n => (A.stages n).continuous).frequently

private theorem inner_radius {M : Set V} (hc : IsCompact M) (hin : M ⊆ ball 0 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ M ⊆ ball 0 s := by
  by_cases hn : M.Nonempty
  · obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hn continuous_norm.continuousOn
    obtain ⟨s,hxs,hs⟩ := exists_between (mem_ball_zero_iff.mp (hin hx))
    exact ⟨s,(norm_nonneg x).trans_lt hxs,hs,fun y hy =>
      mem_ball_zero_iff.mpr ((isMaxOn_iff.mp hm y hy).trans_lt hxs)⟩
  · exact ⟨1/2,by norm_num,by norm_num,fun x hx => False.elim (hn ⟨x,hx⟩)⟩

/-- The same two radii work for every sufficiently late stage. A small target
ball around y avoids the stage wall; the norm of the inverse chart cannot
cross s anywhere between its two distinguished points in this ball. -/
theorem capture (K : Set V) (hK : IsCompact K) (hKI : K ⊆ A.inside) :
    ∃ w : RadialWindow, w.r < 1 ∧ ∀ᶠ m in atTop,
      K ⊆ A.stages m '' ball 0 w.s ∧ A.stages m '' closedBall 0 w.r ⊆ A.inside := by
  let M := closedBall (0 : V) 1 ∩ A.limit ⁻¹' K
  have hcM : IsCompact M := (isCompact_closedBall _ _).inter_right
    (hK.isClosed.preimage A.continuous_limit)
  have hiM : M ⊆ ball 0 1 := by
    intro x hx
    by_contra hn
    exact A.separate x (closedBall_sdiff_ball.subset ⟨hx.1,hn⟩) (hKI hx.2)
  obtain ⟨s,hsp,hs1,hin⟩ := inner_radius hcM hiM
  obtain ⟨r,hsr,hr1⟩ := exists_between hs1
  let wall := A.limit '' sphere (0 : V) s
  have hw : IsCompact wall := (isCompact_sphere _ _).image A.continuous_limit
  have avoid : K ⊆ wallᶜ := by
    rintro y hy ⟨x,hx,rfl⟩
    have hn := mem_sphere_zero_iff_norm.mp hx
    have hm : x ∈ M := ⟨mem_closedBall_zero_iff.mpr (hn.trans_le hs1.le),hy⟩
    exact (mem_ball_zero_iff.mp (hin hm)).ne hn
  obtain ⟨d,hd,hwall⟩ := hK.exists_thickening_subset_open hw.isClosed.isOpen_compl avoid
  have closedInside : A.limit '' closedBall 0 r ⊆ A.inside :=
    (image_subset_iff.mpr (fun _ hx => A.maps (closedBall_subset_ball hr1 hx)))
  obtain ⟨e,he,heI⟩ := ((isCompact_closedBall (0 : V) r).image A.continuous_limit)
    |>.exists_thickening_subset_open A.isOpen_inside closedInside
  refine ⟨⟨s,r,hsp,hsr⟩,hr1,?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp A.uniform (min (d/3) e)
    (lt_min (by linarith) he)] with m hm
  have near (x : V) := (hm x).trans_le (min_le_left _ _)
  constructor
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := A.cover (hKI hy)
    have hxM : x ∈ M := ⟨hx, by
      change A.limit x ∈ K
      rw [hxy]
      exact hy⟩
    have hxnear : A.stages m x ∈ ball y (d/3) := by
      rw [mem_ball, ← hxy, dist_comm]
      exact near x
    have hynear : y ∈ ball y (d/3) := mem_ball_self (by linarith)
    refine ⟨(A.stages m).symm y,mem_ball_zero_iff.mpr ?_,(A.stages m).apply_symm_apply y⟩
    by_contra hn
    let p := fun z : V => ‖(A.stages m).symm z‖
    have pc : Continuous p := (A.stages m).symm.continuous.norm
    have lo : p (A.stages m x) ≤ s := by
      simpa [p] using (mem_ball_zero_iff.mp (hin hxM)).le
    obtain ⟨z,hz,hlevel⟩ := isPreconnected_ball.intermediate_value hxnear hynear pc.continuousOn
      (show s ∈ Icc (p (A.stages m x)) (p y) from ⟨lo,le_of_not_gt hn⟩)
    let v := (A.stages m).symm z
    have vf : A.limit v ∈ wall := ⟨v,mem_sphere_zero_iff_norm.mpr hlevel,rfl⟩
    have distv : dist (A.limit v) z < d/3 := by simpa [v] using near v
    have dz : dist (A.limit v) y < d :=
      (dist_triangle _ z _).trans_lt (by linarith [mem_ball.mp hz])
    exact hwall (Metric.mem_thickening_iff.mpr ⟨y,hy,dz⟩) vf
  · rintro _ ⟨x,hx,rfl⟩
    apply heI
    exact Metric.mem_thickening_iff.mpr ⟨A.limit x,⟨x,hx,rfl⟩,
      (dist_comm _ _).trans_lt ((hm x).trans_le (min_le_right _ _))⟩

theorem capturing_chart (K : Set V) (hK : IsCompact K) (hKI : K ⊆ A.inside) :
    ∃ C : SupportChart V, (∃ m, C.chart = A.stages m) ∧ C.window.r < 1 ∧
      K ⊆ C.coreOpen ∧ C.support ⊆ A.inside := by
  obtain ⟨w,hw,late⟩ := A.capture K hK hKI
  obtain ⟨m,hm⟩ := late.exists
  exact ⟨⟨w,A.stages m,A.move m⟩,⟨m,rfl⟩,hw,hm.1,hm.2⟩

end BallApproximation

/-- Preselected rooms, with a separate index sequence recording their actual source charts. -/
structure RoomSequence (A : BallApproximation V) where
  C : ℕ → SupportChart V
  D : ℕ → Set V
  stage_chart : ∀ n, ∃ m, (C n).chart = A.stages m
  trimmed : ∀ n, (C n).window.r < 1
  successor : ∀ n, D (n+1) = (C n).support
  compactD : ∀ n, IsCompact (D n)
  insideD : ∀ n, D n ⊆ A.inside
  buffer : ∀ n, D n ⊆ (C n).coreOpen
  cofinal : ∀ K : Set V, IsCompact K → K ⊆ A.inside → ∃ n, K ⊆ (C n).coreOpen

theorem BallApproximation.rooms (A : BallApproximation V) : Nonempty (RoomSequence A) := by
  classical
  letI : LocallyCompactSpace A.inside := A.isOpen_inside.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let J := CompactExhaustion.choice A.inside
  let J' (n : ℕ) := (Subtype.val : A.inside → V) '' J n
  have hJ (n : ℕ) : IsCompact (J' n) := (J.isCompact n).image continuous_subtype_val
  have hJI (n : ℕ) : J' n ⊆ A.inside := by rintro _ ⟨y,_,rfl⟩; exact y.property
  let Q := {K : Set V // IsCompact K ∧ K ⊆ A.inside}
  have step (n : ℕ) (k : Q) := A.capturing_chart (k.val ∪ J' n) (k.property.1.union (hJ n))
    (union_subset k.property.2 (hJI n))
  choose chart hstage htrim hcore hsup using step
  let next (n : ℕ) (k : Q) : Q := ⟨(chart n k).support,
    (isCompact_closedBall _ _).image (chart n k).chart.continuous,hsup n k⟩
  let D : ℕ → Q := fun n => Nat.rec (motive := fun _ => Q)
    ⟨∅,isCompact_empty,empty_subset _⟩ next n
  refine ⟨⟨fun n => chart n (D n), fun n => (D n).val,
    fun n => hstage n (D n),fun n => htrim n (D n),fun _ => rfl,
    fun n => (D n).property.1,fun n => (D n).property.2,
    fun n => subset_union_left.trans (hcore n (D n)),?_⟩⟩
  intro K hK hI
  let K' := (Subtype.val : A.inside → V) ⁻¹' K
  have eq : (Subtype.val : A.inside → V) '' K' = K := by
    apply image_preimage_eq_of_subset
    simpa only [Subtype.range_coe] using hI
  have hc : IsCompact K' := by rwa [Subtype.isCompact_iff, eq]
  obtain ⟨n,hn⟩ := J.exists_superset_of_isCompact hc
  refine ⟨n,?_⟩
  exact (eq ▸ (image_mono hn : (Subtype.val : A.inside → V) '' K' ⊆ J' n)).trans
    (subset_union_right.trans (hcore n (D n)))

end RauzyN4.LocalizedTerminal
end
end OriginLocalizedCapture
/- END LocalizedCapture -/

/- BEGIN LocalizedSequence -/
section OriginLocalizedSequence

noncomputable section
open Set Metric Filter Topology
namespace RauzyN4.LocalizedTerminal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

structure PermanentLimit (A : BallApproximation V) where
  index : ℕ → ℕ
  strict : StrictMono index
  charts : ℕ → V ≃ₜ V
  h : V → V
  uniform : TendstoUniformly (fun n x => charts n x) h atTop
  step : ∀ n x, dist (charts n x) (charts (n+1) x) ≤ (1/2 : ℝ)^n
  boundary_stages : ∀ n, EqOn (charts n) (A.stages (index n)) (sphere 0 1)
  boundary : EqOn h A.limit (sphere 0 1)
  patch : ∀ P : Set V, IsCompact P → P ⊆ ball 0 1 →
    ∃ N : ℕ, MapsTo h P A.inside ∧ ∀ n ≥ N, EqOn h (charts n) P

private theorem geometric_uniform_limit {X Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (k : ℕ → X → Y) (step : ∀ n x, dist (k n x) (k (n+1) x) ≤ (1/2 : ℝ)^n) :
    ∃ h : X → Y, TendstoUniformly k h atTop := by
  have bound (x : X) (n : ℕ) : dist (k n x) (k (n+1) x) ≤ 1 * (1/2 : ℝ)^n := by
    simpa only [one_mul] using step n x
  have converges (x : X) := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2 : ℝ) 1 (by norm_num) (bound x))
  choose h hh using converges
  refine ⟨h,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  have decay : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have tail : Tendsto (fun n : ℕ => 1 * (1/2 : ℝ)^n / (1-1/2)) atTop (𝓝 0) := by
    simpa only [one_mul,zero_div] using decay.div_const (1-1/2 : ℝ)
  filter_upwards [tail.eventually (gt_mem_nhds hε)] with n hn
  intro x
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto (1/2 : ℝ) 1 (by norm_num) (bound x) (hh x) n).trans_lt hn

private theorem boundary_avoids (A : BallApproximation V) (D : Set V)
    (hc : IsCompact D) (hi : D ⊆ A.inside) :
    ∀ᶠ k in atTop, ∀ x ∈ sphere (0 : V) 1, A.stages k x ∉ D := by
  have dis : A.limit '' sphere 0 1 ⊆ Dᶜ := by
    rintro _ ⟨x,hx,rfl⟩ h
    exact A.separate x hx (hi h)
  obtain ⟨d,hd,buf⟩ := ((isCompact_sphere (0 : V) 1).image A.continuous_limit)
    |>.exists_thickening_subset_open hc.isClosed.isOpen_compl dis
  filter_upwards [Metric.tendstoUniformly_iff.mp A.uniform d hd] with k hk
  exact fun x hx => buf (Metric.mem_thickening_iff.mpr ⟨_,⟨x,hx,rfl⟩,(dist_comm _ _).trans_lt (hk x)⟩)

theorem BallApproximation.permanentLimit (A : BallApproximation V) : Nonempty (PermanentLimit A) := by
  classical
  obtain ⟨R⟩ := A.rooms
  have nest (n : ℕ) : R.D n ⊆ R.D (n+1) := by
    rw [R.successor]
    exact (R.buffer n).trans ((R.C n).coreOpen_subset.trans (R.C n).core_subset_support)
  have coreMono : Monotone (fun n => (R.C n).core) := by
    apply monotone_nat_of_le_succ
    intro n
    have sub := (R.C n).core_subset_support
    rw [← R.successor n] at sub
    exact sub.trans ((R.buffer (n+1)).trans (R.C (n+1)).coreOpen_subset)
  choose α hα thick using fun n => (R.compactD n).exists_thickening_subset_open
    (R.C n).isOpen_coreOpen (R.buffer n)
  let r (n : ℕ) := min (α n) ((1/2 : ℝ)^n) / 4
  have rpos (n : ℕ) : 0 < r n := div_pos (lt_min (hα n) (pow_pos (by norm_num) n)) (by norm_num)
  have size (n : ℕ) : 2 * r n ≤ (1/2 : ℝ)^n := by
    dsimp [r]
    linarith [min_le_right (α n) ((1/2 : ℝ)^n), pow_pos (by norm_num : (0:ℝ)<1/2) n]
  have buf (n : ℕ) (p : V) (hp : p ∈ R.D n) (y : V) (hy : dist y p < 2 * r n) :
      y ∈ (R.C n).core := by
    apply (R.C n).coreOpen_subset
    apply thick n
    refine Metric.mem_thickening_iff.mpr ⟨p,hp,?_⟩
    dsimp [r] at hy
    linarith [min_le_left (α n) ((1/2 : ℝ)^n),hα n]
  choose d hd control using fun n => (R.C n).localize_control (rpos n)
  let δ (n : ℕ) := min (d n) (r n)
  have δpos (n : ℕ) : 0 < δ n := lt_min (hd n) (rpos n)
  have late (n : ℕ) := eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp A.uniform (δ n / 2) (half_pos (δpos n))).and
      (boundary_avoids A (R.D n) (R.compactD n) (R.insideD n)))
  choose N hN using late
  let t : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) (N 0)
    (fun j prev => max (prev + 1) (N (j+1))) n
  have tlate (n : ℕ) : N n ≤ t n := by cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have mono : StrictMono t := strictMono_nat_of_lt_succ
    (fun n => lt_of_lt_of_le (Nat.lt_succ_self (t n)) (le_max_left _ _))
  let u (n : ℕ) := A.stages (t n)
  have raw (n : ℕ) (x : V) : dist (u n x) (u (n+1) x) < δ n := by
    have a := (hN n (t n) (tlate n)).1 x
    have b := (hN n (t (n+1)) ((tlate n).trans (mono.monotone (Nat.le_succ n)))).1 x
    calc
      dist (u n x) (u (n+1) x) ≤ dist (u n x) (A.limit x) + dist (A.limit x) (u (n+1) x) :=
        dist_triangle _ _ _
      _ < δ n := by dsimp [u]; rw [dist_comm (A.stages (t n) x)]; linarith
  let g (n : ℕ) := (u (n+1)).symm.trans (u n)
  have gsmall (n : ℕ) (b : V) : dist (g n b) b < δ n := by
    simpa only [g,Homeomorph.trans_apply,Homeomorph.apply_symm_apply] using raw n ((u (n+1)).symm b)
  have gmove (n : ℕ) : BoundedMove (g n) := ⟨δ n,fun b => (gsmall n b).le⟩
  let L (n : ℕ) := (R.C n).localize (g n) (gmove n)
  have fixes (n : ℕ) (p : V) (hp : p ∉ R.D (n+1)) : L n p = p := by
    rw [R.successor n] at hp
    exact (R.C n).localize_off _ _ (fun h => hp ((R.C n).supportOpen_subset h))
  have ag (n : ℕ) (x : V) (ha : u n x ∈ (R.C n).core) (hb : u (n+1) x ∈ (R.C n).core) :
      L n (u (n+1) x) = u n x := by
    have red : g n (u (n+1) x) = u n x := by simp [g]
    exact ((R.C n).localize_core _ _ hb (red.symm ▸ ha)).trans red
  let k := corrected u L
  have kstep (n : ℕ) (x : V) : dist (k n x) (k (n+1) x) ≤ (1/2 : ℝ)^n := by
    rw [dist_comm]
    apply le_trans _ (size n)
    exact (corrected_step R.D (fun i => (R.C i).core) u L r rpos nest fixes buf
      (fun i z => (raw i z).trans_le (min_le_right _ _))
      (fun i => control i _ (gmove i) (fun b => (gsmall i b).trans_le (min_le_left _ _)))
      ag n x).le
  obtain ⟨h,hu⟩ := geometric_uniform_limit (fun n x => k n x) kstep
  have uu : TendstoUniformly (fun n x => u n x) A.limit atTop :=
    Metric.tendstoUniformly_iff.mpr (fun ε hε => mono.tendsto_atTop
      (Metric.tendstoUniformly_iff.mp A.uniform ε hε))
  have kbd (n : ℕ) : EqOn (k n) (u n) (sphere 0 1) := by
    intro x hx
    exact accumulate_fixes R.D L nest fixes n _ ((hN n _ (tlate n)).2 x hx)
  have bd : EqOn h A.limit (sphere 0 1) := by
    intro x hx
    exact tendsto_nhds_unique (hu.tendsto_at x)
      ((uu.tendsto_at x).congr (fun n => (kbd n hx).symm))
  refine ⟨⟨t,mono,k,h,hu,kstep,kbd,bd,?_⟩⟩
  intro P hp hin
  have hc := hp.image A.continuous_limit
  obtain ⟨j,hj⟩ := R.cofinal _ hc (image_subset_iff.mpr (fun _ hz => A.maps (hin hz)))
  obtain ⟨e,he,ht⟩ := hc.exists_thickening_subset_open (R.C j).isOpen_coreOpen hj
  obtain ⟨i,hi⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp uu e he)
  let m := max i j
  have stay (n : ℕ) (hn : m ≤ n) {z : V} (hz : z ∈ P) : u n z ∈ (R.C n).core := by
    apply coreMono ((le_max_right i j).trans hn)
    apply (R.C j).coreOpen_subset
    exact ht (Metric.mem_thickening_iff.mpr ⟨A.limit z,⟨z,hz,rfl⟩,
      (dist_comm _ _).trans_lt (hi n ((le_max_left i j).trans hn) z)⟩)
  have held (n : ℕ) (hn : m ≤ n) : EqOn (k n) (k m) P := by
    induction n, hn using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hn ih =>
      intro z hz
      change accumulate L n (L n (u (n+1) z)) = k m z
      have b : u (n+1) z ∈ (R.C n).core := by
        apply coreMono ((le_max_right i j).trans hn)
        apply (R.C j).coreOpen_subset
        exact ht (Metric.mem_thickening_iff.mpr ⟨A.limit z,⟨z,hz,rfl⟩,
          (dist_comm _ _).trans_lt (hi _ (((le_max_left i j).trans hn).trans (Nat.le_succ n)) z)⟩)
      rw [ag n z (stay n hn hz) b]
      exact ih hz
  have eqm : EqOn h (k m) P := by
    intro z hz
    exact tendsto_nhds_unique (hu.tendsto_at z) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop m).mono fun n hn => (held n hn hz).symm))
  refine ⟨m,?_,fun n hn => eqm.trans (held n hn).symm⟩
  intro z hz
  rw [eqm hz]
  have ins : u m z ∈ A.inside := by
    apply R.insideD (m+1)
    rw [R.successor]
    exact (R.C m).core_subset_support (stay m le_rfl hz)
  by_contra out
  have off : k m z ∉ R.D m := fun hh => out (R.insideD m hh)
  have fix := accumulate_fixes R.D L nest fixes m _ off
  have eq : k m z = u m z := (accumulate L m).injective
    (show accumulate L m (k m z) = accumulate L m (u m z) from fix)
  exact out (eq.symm ▸ ins)

end RauzyN4.LocalizedTerminal
end
end OriginLocalizedSequence
/- END LocalizedSequence -/

/- BEGIN LocalizedTerminal -/
section OriginLocalizedTerminal

noncomputable section
open Set Metric Filter Topology
namespace RauzyN4.LocalizedTerminal

/-- Both charts with their actual common values, including the original boundary parameter. -/
structure TerminalResult {X : Type*} [TopologicalSpace X] (B I : Set X) (F : X → X) where
  onClosed : ↥B ≃ₜ ↥(I ∪ F '' frontier B)
  onOpen : interior B ≃ₜ I
  interior_agreement : ∀ x : interior B,
    (onClosed ⟨x.val,interior_subset x.property⟩).val = (onOpen x).val
  boundary_agreement : ∀ x : B, x.val ∈ frontier B → (onClosed x).val = F x.val

private theorem finish {X : Type*} [TopologicalSpace X] [T2Space X] {B I : Set X}
    {h F : X → X} (charts : ℕ → X ≃ₜ X) (ch : Continuous h) (compactB : IsCompact B)
    (hne : (interior B).Nonempty) (hI : IsConnected I)
    (hi : MapsTo h (interior B) I) (bd : EqOn h F (frontier B))
    (dis : ∀ x ∈ frontier B, F x ∉ I) (inj : InjOn F (frontier B))
    (held : ∀ x ∈ interior B, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ N : ℕ, ∀ n ≥ N, EqOn h (charts n) W) : Nonempty (TerminalResult B I F) := by
  classical
  have outer {x : X} (hx : x ∈ B) (hn : x ∉ interior B) : x ∈ frontier B :=
    ⟨subset_closure hx,hn⟩
  have bdOut {x : X} (hx : x ∈ frontier B) : h x ∉ I := by
    rw [bd hx]
    exact dis x hx
  obtain ⟨g,hg⟩ := BingLocalizedInteriorFinish.exists_inside_homeomorph_of_local_agreement
    charts ch compactB isOpen_interior interior_subset hne hI hi (fun _ hx hn => bdOut (outer hx hn)) held
  have interInj : InjOn h (interior B) := by
    intro x hx y hy hxy
    have heq : g ⟨x,hx⟩ = g ⟨y,hy⟩ := Subtype.ext ((hg ⟨x,hx⟩).trans (hxy.trans (hg ⟨y,hy⟩).symm))
    exact congrArg (fun z : interior B => z.val) (g.injective heq)
  have inTarget {x : X} (hx : x ∈ B) : h x ∈ I ∪ F '' frontier B := by
    by_cases hu : x ∈ interior B
    · exact Or.inl (hi hu)
    · exact Or.inr ⟨x,outer hx hu,(bd (outer hx hu)).symm⟩
  let c : B → ↥(I ∪ F '' frontier B) := fun x => ⟨h x.val,inTarget x.property⟩
  have cc : Continuous c := (ch.comp continuous_subtype_val).subtype_mk _
  have bij : Function.Bijective c := by
    constructor
    · intro x y hxy
      have e : h x.val = h y.val := congrArg Subtype.val hxy
      apply Subtype.ext
      by_cases ux : x.val ∈ interior B
      · by_cases uy : y.val ∈ interior B
        · exact interInj ux uy e
        · exact False.elim (bdOut (outer y.property uy) (e ▸ hi ux))
      · by_cases uy : y.val ∈ interior B
        · exact False.elim (bdOut (outer x.property ux) (e.symm ▸ hi uy))
        · have fx := outer x.property ux
          have fy := outer y.property uy
          exact inj fx fy ((bd fx).symm.trans (e.trans (bd fy)))
    · intro y
      rcases y.property with hy | ⟨x,hx,hxy⟩
      · obtain ⟨x,hx⟩ := g.surjective ⟨y.val,hy⟩
        exact ⟨⟨x.val,interior_subset x.property⟩,Subtype.ext
          ((hg x).symm.trans (congrArg Subtype.val hx))⟩
      · have xB : x ∈ B := compactB.isClosed.closure_eq.subset (frontier_subset_closure hx)
        exact ⟨⟨x,xB⟩,Subtype.ext ((bd hx).trans hxy)⟩
  letI : CompactSpace B := isCompact_iff_compactSpace.mp compactB
  let H := IsHomeomorph.homeomorph c (isHomeomorph_iff_continuous_bijective.mpr ⟨cc,bij⟩)
  exact ⟨⟨H,g,fun x => (hg x).symm,fun x hx => bd hx⟩⟩

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] [MetricSpace X]

/-- Normalize by an actual ambient coordinate map. The inverse Lipschitz estimate
transports the given stages and their global errors to the defining norm. -/
theorem in_coordinates (p : V ≃ₜ X) {K : NNReal} (lip : LipschitzWith K p.symm)
    (B : Set X) (solid : B = p '' closedBall (0 : V) 1)
    (f : ℕ → X ≃ₜ X) (F : X → X) (unif : TendstoUniformly (fun n x => f n x) F atTop)
    (move : ∀ n, BoundedMove (f n)) (I : Set X) (op : IsOpen I) (conn : IsConnected I)
    (cover : I ⊆ F '' B) (maps : MapsTo F (interior B) I)
    (dis : ∀ x ∈ frontier B, F x ∉ I) (inj : InjOn F (frontier B)) :
    Nonempty (TerminalResult B I F) := by
  classical
  have openB : interior B = p '' ball 0 1 := by
    rw [solid,← p.image_interior,interior_closedBall _ one_ne_zero]
  have wall : frontier B = p '' sphere 0 1 := by
    rw [solid,← p.image_frontier,frontier_closedBall _ one_ne_zero]
  let f' (n : ℕ) := p.trans ((f n).trans p.symm)
  have move' (n : ℕ) : BoundedMove (f' n) := by
    obtain ⟨M,hM⟩ := move n
    refine ⟨(K : ℝ) * M,?_⟩
    intro z
    calc
      dist (f' n z) z = dist (p.symm (f n (p z))) (p.symm (p z)) := by simp [f']
      _ ≤ (K : ℝ) * dist (f n (p z)) (p z) := lip.dist_le_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM _) K.coe_nonneg
  let F' := fun z : V => p.symm (F (p z))
  let I' := p ⁻¹' I
  have cover' : I' ⊆ F' '' closedBall 0 1 := by
    intro z hz
    obtain ⟨b,hb,heq⟩ := cover hz
    obtain ⟨x,hx,rfl⟩ := solid.subset hb
    exact ⟨x,hx,(congrArg p.symm heq).trans (p.symm_apply_apply z)⟩
  have maps' : MapsTo F' (ball 0 1) I' := by
    intro z hz
    change p (p.symm (F (p z))) ∈ I
    rw [p.apply_symm_apply]
    exact maps (openB.symm.subset ⟨z,hz,rfl⟩)
  have dis' (z : V) (hz : z ∈ sphere 0 1) : F' z ∉ I' := by
    change p (p.symm (F (p z))) ∉ I
    rw [p.apply_symm_apply]
    exact dis _ (wall.symm.subset ⟨z,hz,rfl⟩)
  let A : BallApproximation V := ⟨f',F',I',lip.uniformContinuous.comp_tendstoUniformly
    (unif.comp p),move',op.preimage p.continuous,cover',maps',dis'⟩
  obtain ⟨P⟩ := A.permanentLimit
  let h := fun x : X => p (P.h (p.symm x))
  let k := fun n => p.symm.trans ((P.charts n).trans p)
  have hc : Continuous h := p.continuous.comp
    ((P.uniform.continuous (Eventually.of_forall fun n => (P.charts n).continuous).frequently).comp
      p.symm.continuous)
  have boundary : EqOn h F (frontier B) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := wall.subset hx
    have e : P.h z = p.symm (F (p z)) := P.boundary hz
    simp only [h,Homeomorph.symm_apply_apply,e,Homeomorph.apply_symm_apply]
  have atPoint (x : X) (hx : x ∈ interior B) :
      h x ∈ I ∧ ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ N : ℕ, ∀ n ≥ N, EqOn h (k n) W := by
    obtain ⟨z,hz,rfl⟩ := openB.subset hx
    obtain ⟨s,hzs,hs⟩ := exists_between (mem_ball_zero_iff.mp hz)
    obtain ⟨N,inner,held⟩ := P.patch _ (isCompact_closedBall (0 : V) s) (closedBall_subset_ball hs)
    constructor
    · have e : p (P.h z) ∈ I := inner (mem_closedBall_zero_iff.mpr hzs.le)
      simpa only [h,Homeomorph.symm_apply_apply] using e
    · refine ⟨p '' ball 0 s,p.isOpenMap _ isOpen_ball,⟨z,mem_ball_zero_iff.mpr hzs,rfl⟩,N,?_⟩
      intro n hn x hx
      obtain ⟨y,hy,rfl⟩ := hx
      simpa only [h,k,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using
        congrArg p (held n hn (ball_subset_closedBall hy))
  have compactB : IsCompact B := solid.symm ▸ (isCompact_closedBall _ _).image p.continuous
  have ne : (interior B).Nonempty :=
    ⟨p 0,openB.symm.subset ⟨0,mem_ball_self zero_lt_one,rfl⟩⟩
  exact finish k hc compactB ne conn (fun x hx => (atPoint x hx).1) boundary dis inj
    (fun x hx => (atPoint x hx).2)

theorem BallApproximation.image_open_ball (A : BallApproximation V) :
    A.limit '' ball 0 1 = A.inside := by
  apply Subset.antisymm A.maps.image_subset
  intro y hy
  obtain ⟨x,hx,rfl⟩ := A.cover hy
  by_cases ho : x ∈ ball 0 1
  · exact ⟨x,ho,rfl⟩
  · exact False.elim (A.separate x (closedBall_sdiff_ball.subset ⟨hx,ho⟩) hy)

theorem BallApproximation.image_closed_ball (A : BallApproximation V) :
    A.limit '' closedBall 0 1 = A.inside ∪ A.limit '' sphere 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    by_cases ho : x ∈ ball 0 1
    · exact Or.inl (A.maps ho)
    · exact Or.inr ⟨x,closedBall_sdiff_ball.subset ⟨hx,ho⟩,rfl⟩
  · exact union_subset A.cover (image_mono sphere_subset_closedBall)

/-- On normalized coordinates the record A pays connectedness and the entire
closed-image equality. Only boundary injectivity is supplied separately. -/
theorem BallApproximation.limit_image_charts (A : BallApproximation V)
    (inj : InjOn A.limit (sphere 0 1)) :
    ∃ H : closedBall (0 : V) 1 ≃ₜ A.limit '' closedBall 0 1,
      (∀ x : closedBall (0 : V) 1, x.val ∈ sphere 0 1 → (H x).val = A.limit x.val) ∧
      ∃ g : ball (0 : V) 1 ≃ₜ A.inside, ∀ x : ball (0 : V) 1,
        (H ⟨x.val,ball_subset_closedBall x.property⟩).val = (g x).val := by
  have conn : IsConnected A.inside := by
    rw [← A.image_open_ball]
    exact (isConnected_ball zero_lt_one).image A.limit A.continuous_limit.continuousOn
  let B := closedBall (0 : V) 1
  have su : interior B = ball 0 1 := interior_closedBall _ one_ne_zero
  have sw : frontier B = sphere 0 1 := frontier_closedBall _ one_ne_zero
  have sol : B = (Homeomorph.refl V) '' closedBall 0 1 := by
    change B = id '' B
    rw [image_id]
  obtain ⟨T⟩ := in_coordinates (V := V) (X := V) (Homeomorph.refl V) (K := 1)
    (show LipschitzWith (1 : NNReal) (fun x : V => x) from LipschitzWith.id) B sol
    A.stages A.limit A.uniform A.move A.inside A.isOpen_inside conn A.cover
    (su.symm ▸ A.maps) (fun x hx => A.separate x (sw.subset hx)) (sw.symm ▸ inj)
  have target : A.inside ∪ A.limit '' frontier B = A.limit '' B := by
    rw [sw]
    exact A.image_closed_ball.symm
  let H := T.onClosed.trans (Homeomorph.setCongr target)
  let g := (Homeomorph.setCongr su.symm).trans T.onOpen
  exact ⟨H,fun x hx => T.boundary_agreement x (sw.symm.subset hx),g,
    fun x => T.interior_agreement ⟨x.val,su.symm.subset x.property⟩⟩

theorem BallApproximation.closed_ball_homeomorph_limit_image (A : BallApproximation V)
    (inj : InjOn A.limit (sphere 0 1)) :
    Nonempty (closedBall (0 : V) 1 ≃ₜ A.limit '' closedBall 0 1) := by
  obtain ⟨H,_⟩ := A.limit_image_charts inj
  exact ⟨H⟩

abbrev CubeCoordinates := Fin 3 → ℝ
abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- In the ordinary function-space norm the defining closed ball is exactly [-1,1]³. -/
def parallelotope (p : CubeCoordinates ≃ᴬ[ℝ] EuclideanThree) : Set EuclideanThree :=
  p.toHomeomorph '' closedBall 0 1

private theorem inverse_affine_lipschitz (p : CubeCoordinates ≃ᴬ[ℝ] EuclideanThree) :
    ∃ K : NNReal, LipschitzWith K p.toHomeomorph.symm := by
  let a := p.symm.toContinuousAffineMap
  refine ⟨‖a.contLinear‖₊,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  change dist (a x) (a y) ≤ ‖a.contLinear‖ * dist x y
  rw [dist_eq_norm,dist_eq_norm]
  have e : a.contLinear (x-y) = a x - a y := a.contLinear_map_vsub x y
  rw [← e]
  exact a.contLinear.le_opNorm _

def ambientLimit (f : ℕ → EuclideanThree ≃ₜ EuclideanThree) (x : EuclideanThree) : EuclideanThree :=
  limUnder atTop (fun n => f n x)

theorem uniform_ambientLimit (f : ℕ → EuclideanThree ≃ₜ EuclideanThree)
    (hc : UniformCauchySeqOn (fun n x => f n x) atTop univ) :
    TendstoUniformly (fun n x => f n x) (ambientLimit f) atTop := by
  apply tendstoUniformlyOn_univ.mp
  apply hc.tendstoUniformlyOn_of_tendsto
  intro x _
  apply CauchySeq.tendsto_limUnder
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hn⟩ := Metric.uniformCauchySeqOn_iff.mp hc ε hε
  exact ⟨N,fun m hm n h => hn m hm n h x (mem_univ x)⟩

def side (B : Set EuclideanThree) (F : EuclideanThree → EuclideanThree) (i : EuclideanThree) :=
  connectedComponentIn (F '' frontier B)ᶜ i

/-- The terminal theorem, with the raw uniformly Cauchy stages as data.
The side is specified by one point in the complement of the actual trace. -/
theorem parallelotope_terminal (p : CubeCoordinates ≃ᴬ[ℝ] EuclideanThree)
    (f : ℕ → EuclideanThree ≃ₜ EuclideanThree)
    (hc : UniformCauchySeqOn (fun n x => f n x) atTop univ) (move : ∀ n, BoundedMove (f n))
    (i : EuclideanThree) (outside : i ∉ ambientLimit f '' frontier (parallelotope p))
    (image : ambientLimit f '' parallelotope p =
      side (parallelotope p) (ambientLimit f) i ∪ ambientLimit f '' frontier (parallelotope p))
    (maps : MapsTo (ambientLimit f) (interior (parallelotope p)) (side (parallelotope p) (ambientLimit f) i))
    (inj : InjOn (ambientLimit f) (frontier (parallelotope p))) :
    Nonempty (TerminalResult (parallelotope p) (side (parallelotope p) (ambientLimit f) i) (ambientLimit f)) := by
  obtain ⟨K,lip⟩ := inverse_affine_lipschitz p
  have hu := uniform_ambientLimit f hc
  have cont := hu.continuous (Eventually.of_forall fun n => (f n).continuous).frequently
  have cb : IsCompact (parallelotope p) := (isCompact_closedBall _ _).image p.toHomeomorph.continuous
  have cw : IsCompact (frontier (parallelotope p)) := cb.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans cb.isClosed.closure_eq.subset)
  have op := (cw.image cont).isClosed.isOpen_compl
  have cover : side (parallelotope p) (ambientLimit f) i ⊆
      ambientLimit f '' parallelotope p := subset_union_left.trans image.symm.subset
  have separate : ∀ x ∈ frontier (parallelotope p),
      ambientLimit f x ∉ side (parallelotope p) (ambientLimit f) i := by
    intro x hx hy
    exact (connectedComponentIn_subset _ _ hy) ⟨x,hx,rfl⟩
  exact in_coordinates p.toHomeomorph lip (parallelotope p) rfl f (ambientLimit f) hu move
    (side (parallelotope p) (ambientLimit f) i) op.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr outside) cover maps separate inj

end RauzyN4.LocalizedTerminal
end
end OriginLocalizedTerminal
/- END LocalizedTerminal -/
