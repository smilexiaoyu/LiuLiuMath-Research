import LiuLiuMath.CRC.NineMEF
import Mathlib.Topology.MetricSpace.Isometry

/-! The odometer action and universal property in the category of metric factors. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine
open Filter Topology

variable {A Y : Type*} {σ : A → List A} {q : ℕ}

lemma pos_congr {a b : Addr q} {n : ℕ} (h : ∀ i < n, a i = b i) :
    pos a n = pos b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pos, pos, ih (fun i hi => h i (by omega)), h n (by omega)]

lemma digit_eq {a b : Addr q} {i : ℕ} (h : pos a i = pos b i)
    (h' : pos a (i+1) = pos b (i+1)) : a i = b i := by
  rw [pos, pos, h] at h'
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left
    (pow_pos (Nat.zero_lt_of_lt (a i).isLt) _) (Nat.add_left_cancel h'))

/-- The ordinary prefix metric on the q-adic digit product. -/
local instance prefixMetric : MetricSpace (Addr q) := PiNat.metricSpace (E := fun _ => Fin q)

namespace Tower
variable [TopologicalSpace A] (D : Tower σ q)

/-- Descend the shift. The finite residue formula below makes the choice immaterial. -/
def rotate (t : ℤ) (a : Addr q) : Addr q :=
  D.addr (shift t (D.onto a).choose)

theorem residue (t : ℤ) (a : Addr q) (n : ℕ) :
    (pos (D.rotate t a) n : ℤ) = (pos a n + t) % (q^n : ℕ) := by
  rw [rotate, D.step, (D.onto a).choose_spec]

theorem equiv (t : ℤ) (x : X σ) : D.rotate t (D.addr x) = D.addr (shift t x) := by
  have h (n : ℕ) : pos (D.rotate t (D.addr x)) n = pos (D.addr (shift t x)) n :=
    Int.ofNat_inj.mp (by rw [D.residue, D.step])
  exact funext fun i => digit_eq (h i) (h (i+1))

@[simp] lemma rotate_zero (a : Addr q) : D.rotate 0 a = a := by
  obtain ⟨x,rfl⟩ := D.onto a
  rw [D.equiv, shift_zero]

lemma rotate_add (s t : ℤ) (a : Addr q) :
    D.rotate s (D.rotate t a) = D.rotate (t+s) a := by
  obtain ⟨x,rfl⟩ := D.onto a
  rw [D.equiv, D.equiv, shift_shift, D.equiv]

lemma prefix_congr (t : ℤ) {a b : Addr q} {n : ℕ} (h : ∀ i < n, a i = b i) :
    ∀ i < n, D.rotate t a i = D.rotate t b i := by
  have H (m : ℕ) (hm : m ≤ n) : pos (D.rotate t a) m = pos (D.rotate t b) m := by
    apply Int.ofNat_inj.mp
    rw [D.residue, D.residue, pos_congr (a := a) (b := b) (n := m)
      (fun i hi => h i (by omega))]
  exact fun i hi => digit_eq (H i hi.le) (H (i+1) hi)

theorem rotate_isometry (t : ℤ) : Isometry (D.rotate t) := by
  rw [isometry_iff_dist_eq]
  intro a b
  by_cases h : a = b
  · simp [h]
  have inv (c : Addr q) : D.rotate (-t) (D.rotate t c) = c := by
    rw [D.rotate_add, add_neg_cancel, D.rotate_zero]
  have h' : D.rotate t a ≠ D.rotate t b := fun e =>
    h (by rw [← inv a, ← inv b, e])
  have bound (s : ℤ) (x y : Addr q) (hne : D.rotate s x ≠ D.rotate s y) :
      PiNat.firstDiff x y ≤ PiNat.firstDiff (D.rotate s x) (D.rotate s y) := by
    by_contra! hlt
    exact PiNat.apply_firstDiff_ne hne (D.prefix_congr s (a := x) (b := y) (n := PiNat.firstDiff x y)
      (fun _ hi => PiNat.apply_eq_of_lt_firstDiff hi) _ hlt)
  have rev := bound (-t) (D.rotate t a) (D.rotate t b) (by rw [inv, inv]; exact h)
  rw [inv, inv] at rev
  rw [PiNat.dist_eq_of_ne h', PiNat.dist_eq_of_ne h, le_antisymm rev (bound t a b h')]

theorem rotate_equicontinuous : Equicontinuous D.rotate := by
  intro a
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  exact ⟨ε,hε,fun b hb t => by rw [(D.rotate_isometry t).dist_eq, dist_comm]; exact hb⟩

variable [DiscreteTopology A] [Finite A] [MetricSpace Y]

/-- Every equicontinuous metric factor admits a unique continuous intertwiner.
Surjectivity of π is unnecessary. -/
theorem universal (hp : Positive σ) (hr : Repeat σ)
    (π : X σ → Y) (hc : Continuous π) (R : ℤ → Y → Y)
    (comm : ∀ t x, π (shift t x) = R t (π x))
    (he : Equicontinuous fun t x => π (shift t x)) :
    ∃! f : Addr q → Y, Continuous f ∧ (∀ x, f (D.addr x) = π x) ∧
      ∀ t a, f (D.rotate t a) = R t (f a) := by
  let _ := compact_shift σ
  let f := fun a => π (D.onto a).choose
  have hf (x : X σ) : f (D.addr x) = π x :=
    D.collapse hp hr π he (D.onto (D.addr x)).choose_spec
  refine ⟨f, ⟨?_, hf, ?_⟩, ?_⟩
  · apply (IsQuotientMap.of_surjective_continuous D.onto D.cont).continuous_iff.mpr
    rwa [show f ∘ D.addr = π from funext hf]
  · intro t a
    obtain ⟨x,rfl⟩ := D.onto a
    rw [D.equiv, hf, comm, hf]
  · intro g hg
    funext a
    obtain ⟨x,rfl⟩ := D.onto a
    rw [hg.2.1, hf]

theorem equicontinuous_factor (hp : Positive σ) (hr : Repeat σ)
    (π : X σ → Y) (hc : Continuous π) (R : ℤ → Y → Y)
    (comm : ∀ t x, π (shift t x) = R t (π x)) (he : Equicontinuous R) :
    ∃! f : Addr q → Y, Continuous f ∧ (∀ x, f (D.addr x) = π x) ∧
      ∀ t a, f (D.rotate t a) = R t (f a) := by
  apply D.universal hp hr π hc R comm
  intro x U hU
  simp only [comm]
  exact hc.continuousAt.eventually (he (π x) U hU)

/-- Invariance need only hold on the image of the observation. -/
theorem invariant_factor (hp : Positive σ) (hr : Repeat σ)
    (π : X σ → Y) (hc : Continuous π) (R : ℤ → Y → Y)
    (comm : ∀ t x, π (shift t x) = R t (π x))
    (inv : ∀ t x y, dist (π (shift t x)) (π (shift t y)) = dist (π x) (π y)) :
    ∃! f : Addr q → Y, Continuous f ∧ (∀ x, f (D.addr x) = π x) ∧
      ∀ t a, f (D.rotate t a) = R t (f a) := by
  apply D.universal hp hr π hc R comm
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  filter_upwards [hc.continuousAt.eventually (Metric.ball_mem_nhds (π x) hε)] with y hy t
  rw [inv, dist_comm]
  exact hy

end Tower
end LiuLiuMath.CRC.Nine
