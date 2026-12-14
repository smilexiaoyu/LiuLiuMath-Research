import LiuLiuMath.CRC.UnitMEFFlow
import LiuLiuMath.CRC.UnitMEFObservable

/-!
# Extending and restricting equicontinuous observables

A tent function on the closed interval removes both seam values. At integer
times the base varies through the given family, with no height dependence in
the carry. For other times we first move by the fractional part in the compact
interval. Joint continuity handles the possible extra seam crossing uniformly.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.UnitMEF
open Suspension Set Topology Filter
local notation "I" => unitInterval

variable {X : Type*} [TopologicalSpace X] {Z : ℤ → X → X}

/-- The compact fractional times suffice to pass from integer to real time. -/
theorem observable_iff_int_of_flow {A : ℝ → X → X}
    (hc : Continuous (fun p : ℝ × X => A p.1 p.2))
    (ha : ∀ a b x, A (a + b) x = A a (A b x)) (f : C(X, ℝ)) :
    Observable A f ↔ Equicontinuous (fun n : ℤ => fun p => f (A n p)) := by
  constructor
  · intro hf
    exact Equicontinuous.comp hf (Int.cast : ℤ → ℝ)
  · intro h
    have hg : Continuous (fun q : X × I => (q.2.val, q.1)) := by fun_prop
    have he := equicontinuous_compact_param (equicontinuous_pullback h (hc.comp hg))
    have hr := he.comp (fun t : ℝ => (⌊t⌋, closedPhase (frac t)))
    change Equicontinuous (fun t : ℝ => fun p =>
      f (A (⌊t⌋ : ℝ) (A (Int.fract t) p))) at hr
    simp only [← ha, Int.floor_add_fract] at hr
    exact hr

theorem observable_iff_int (hZ : IsAction Z) (f : C(Susp Z, ℝ)) :
    Observable (translate Z) f ↔
      Equicontinuous (fun n : ℤ => fun p => f (translate Z n p)) :=
  observable_iff_int_of_flow (A := translate Z) (continuous_translate hZ) (translate_add hZ) f

/-- Restricting a flow test to any one level gives a shift test. -/
theorem observable_restrict (hZ : IsAction Z) {f : C(Susp Z, ℝ)}
    (hf : Observable (translate Z) f) (s : Phase) :
    Observable Z (f.comp ⟨slice Z s, continuous_slice Z s⟩) := by
  have hh := equicontinuous_pullback ((observable_iff_int hZ f).mp hf) (continuous_slice Z s)
  simp only [translate_int_slice hZ] at hh
  exact hh

/-- Height of the tent, normalized to one at the midpoint. -/
def tent (t : I) : ℝ := min (2 * t.val) (2 * (1 - t.val))

theorem continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

@[simp] theorem tent_zero : tent 0 = 0 := by norm_num [tent]
@[simp] theorem tent_one : tent 1 = 0 := by norm_num [tent]

theorem tent_nonneg (t : I) : 0 ≤ tent t :=
  le_min (mul_nonneg (by norm_num) t.property.1)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr t.property.2))

theorem tent_le_one (t : I) : tent t ≤ 1 := by
  unfold tent
  rcases le_total t.val (1/2) with h|h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem tent_eq_zero (s : Phase) : tent (closedPhase s) = 0 ↔ s.val = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp := lt_of_le_of_ne s.property.1 (Ne.symm hn)
    have hpos : 0 < tent (closedPhase s) :=
      lt_min (mul_pos (by norm_num) hp) (mul_pos (by norm_num) (sub_pos.mpr s.property.2))
    exact hpos.ne' h
  · intro h
    have he : closedPhase s = 0 := Subtype.ext h
    rw [he, tent_zero]

def mid : Phase := ⟨1/2, by norm_num, by norm_num⟩

@[simp] theorem tent_mid : tent (closedPhase mid) = 1 := by
  norm_num [tent, closedPhase, mid]

variable (Z)

/-- A continuous extension with zero boundary values on the closed strip. -/
def extend (f : C(X, ℝ)) : C(Susp Z, ℝ) :=
  descend (Z 1) (oneRoof X) (fun q => tent q.2 * f q.1)
    ((continuous_tent.comp continuous_snd).mul (f.continuous.comp continuous_fst))
    (by intro x; simp)

@[simp] theorem extend_arc (f : C(X, ℝ)) (x : X) (t : I) :
    extend Z f (arc (Z 1) (oneRoof X) x t) = tent t * f x :=
  descend_arc ..

theorem extend_slice (f : C(X, ℝ)) (s : Phase) (x : X) :
    extend Z f (slice Z s x) = tent (closedPhase s) * f x :=
  extend_arc Z f x _

@[simp] theorem extend_mid (f : C(X, ℝ)) (x : X) :
    extend Z f (slice Z mid x) = f x := by
  rw [extend_slice, tent_mid, one_mul]

variable {Z}

/-- A tent changes the base value by at most the original error at fixed height. -/
private lemma tent_dist (t : I) (a b : ℝ) :
    dist (tent t * a) (tent t * b) ≤ dist a b := by
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (tent_nonneg t)]
  exact mul_le_of_le_one_left (abs_nonneg _) (tent_le_one t)

/-- Motion in the height variable is small uniformly in the base, by compactness. -/
private theorem tent_uniform [CompactSpace X] (f : C(X, ℝ)) (s : I)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ x, dist (tent s * f x) (tent t * f x) < ε := by
  let P : I → X → Prop := fun t x => dist (tent s * f x) (tent t * f x) < ε
  have hu (x : X) (_ : x ∈ (univ : Set X)) : ∀ᶠ q : I × X in 𝓝 (s,x), P q.1 q.2 := by
    have hc : Continuous (fun q : I × X => dist (tent s * f q.2) (tent q.1 * f q.2)) :=
      (continuous_const.mul (f.continuous.comp continuous_snd)).dist
        ((continuous_tent.comp continuous_fst).mul (f.continuous.comp continuous_snd))
    exact hc.tendsto (s,x) (Iio_mem_nhds (by simpa using hε))
  have ha := isCompact_univ.eventually_forall_of_forall_eventually (P := P) hu
  exact ha.mono fun _ ht x => ht x (mem_univ x)

theorem observable_extend [CompactSpace X] (hZ : IsAction Z) {f : C(X, ℝ)}
    (hf : Observable Z f) : Observable (translate Z) (extend Z f) := by
  rw [observable_iff_int hZ, equicontinuous_quotient_iff (arc_quotient Z)]
  simp only [translate_int_arc hZ, extend_arc]
  intro q
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hb := Metric.equicontinuousAt_iff_right.mp (hf q.1) (ε / 2) (half_pos hε)
  have ht := tent_uniform f q.2 (half_pos hε)
  have h₁ := (continuous_fst.tendsto q).eventually hb
  have h₂ := (continuous_snd.tendsto q).eventually ht
  filter_upwards [h₁, h₂] with p hp hs
  intro n
  exact (dist_triangle _ (tent q.2 * f (Z n p.1)) _).trans_lt
    ((add_lt_add ((tent_dist q.2 _ _).trans_lt (hp n)) (hs (Z n p.1))).trans_eq
      (add_halves ε))

end LiuLiuMath.CRC.UnitMEF
