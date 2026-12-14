import LiuLiuMath.CRC.NineMEFCore
import Mathlib.Topology.Instances.Discrete

/-! The equicontinuous factor comparison for the symbolic system (Nine §3). -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine
open Filter Topology Set

variable {A Y : Type*} {σ : A → List A} {q : ℕ} [TopologicalSpace A]

def Agree (x y : X σ) (r : ℕ) : Prop :=
  ∀ j : ℤ, j.natAbs ≤ r → x.val j = y.val j

omit [TopologicalSpace A] in
lemma center_agree {x y : X σ} {k l : ℤ} {w : List A} {r : ℕ}
    (hx : Spells x.val k w) (hy : Spells y.val l w) (hr : 2*r < w.length) :
    Agree (shift (k+r) x) (shift (l+r) y) r := by
  intro j hj
  let i := ((r : ℤ) + j).toNat
  have hi : i < w.length := by unfold i; omega
  have he : (i : ℤ) = r + j := by unfold i; omega
  change x.val (k+r+j) = y.val (l+r+j)
  rw [add_assoc, add_assoc l, ← he, hx i hi, hy i hi]

variable [MetricSpace Y] [DiscreteTopology A] [Finite A]

/-- One finite agreement window works for every translated observation. -/
theorem window {F : ℤ → X σ → Y} (h : Equicontinuous F) {ε : ℝ} (he : 0 < ε) :
    ∃ r, ∀ x y, Agree x y r → ∀ t, dist (F t x) (F t y) < ε := by
  let _ := compact_shift σ
  let _ : FirstCountableTopology (X σ) :=
    TopologicalSpace.firstCountableTopology_induced (X σ) (ℤ → A) Subtype.val
  by_contra! hn
  choose x y ha t ht using hn
  obtain ⟨z, f, hf, hz⟩ := CompactSpace.tendsto_subseq (fun n => (x n, y n))
  have hx : Tendsto (fun n => x (f n)) atTop (𝓝 z.1) := continuous_fst.continuousAt.tendsto.comp hz
  have hy : Tendsto (fun n => y (f n)) atTop (𝓝 z.2) := continuous_snd.continuousAt.tendsto.comp hz
  have eq : z.1 = z.2 := by
    ext j
    have hc : Continuous (fun x : X σ => x.val j) :=
      (continuous_apply j).comp continuous_subtype_val
    refine tendsto_nhds_unique_of_eventuallyEq (hc.continuousAt.tendsto.comp hx)
      (hc.continuousAt.tendsto.comp hy) ?_
    filter_upwards [hf.tendsto_atTop.eventually (eventually_ge_atTop j.natAbs)] with n hn'
    exact ha (f n) j hn'
  rw [← eq] at hy
  obtain ⟨U,hU,hu⟩ := Metric.equicontinuousAt_iff_pair.mp (h z.1) ε he
  obtain ⟨n, h₁, h₂⟩ := ((hx.eventually (eventually_mem_set.mpr hU)).and
    (hy.eventually (eventually_mem_set.mpr hU))).exists
  exact (ht (f n)).not_gt (hu _ h₁ _ h₂ (t (f n)))

def Positive (σ : A → List A) := ∀ b c, c ∈ σ b

/-- A consecutive repeat in a single rule suffices. -/
def Repeat (σ : A → List A) := ∃ b a u v, σ b = u ++ a :: a :: v

namespace Tower
variable (D : Tower σ q)

omit [DiscreteTopology A] [Finite A] in
lemma find_copy (hp : Positive σ) (x : X σ) (n : ℕ) (c : A) :
    ∃ i : ℕ, i < q ∧ Spells x.val
      (-(pos (D.addr x) (n+1) : ℤ) + i * (q^n : ℕ)) (blockWord σ n c) := by
  obtain ⟨u,v,e⟩ := List.append_of_mem (hp ((D.parent (n+1) x).val 0) c)
  refine ⟨u.length, ?_, D.subblock (D.origin x (n+1)) e⟩
  have hl := D.len ((D.parent (n+1) x).val 0)
  rw [e, List.length_append, List.length_cons] at hl
  omega

omit [DiscreteTopology A] [Finite A] in
include D in
lemma repeat_copy (hp : Positive σ) (hr : Repeat σ) (x : X σ) (n : ℕ) :
    ∃ (k : ℤ) (a : A), Spells x.val k (blockWord σ n a) ∧
      Spells x.val (k + (q^n : ℕ)) (blockWord σ n a) := by
  obtain ⟨b,a,u,v,e⟩ := hr
  obtain ⟨i,_,h⟩ := D.find_copy hp x (n+1) b
  have e' : σ b = (u ++ [a]) ++ a :: v := by simp [e]
  refine ⟨_,a,D.subblock h e,?_⟩
  simpa only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul, add_assoc] using D.subblock h e'

omit [DiscreteTopology A] [Finite A] in
lemma walk (g : ℤ → Y) (L : ℤ) (ε : ℝ)
    (h : ∀ t, dist (g t) (g (t+L)) ≤ ε) (k : ℤ) (i : ℕ) :
    dist (g k) (g (k+i*L)) ≤ i*ε := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
    exact (dist_triangle _ _ _).trans (add_le_add ih (h _))

/-- The estimate uses one higher-level word of x as a reference for both
points. Repeated copies give the step bound everywhere on the orbit of x. -/
theorem collapse (hp : Positive σ) (hr : Repeat σ)
    (π : X σ → Y) (heq : Equicontinuous fun t x => π (shift t x))
    {x y : X σ} (hxy : D.addr x = D.addr y) : π x = π y := by
  by_contra hn
  have hd := dist_pos.mpr hn
  let ε := dist (π x) (π y) / (2*(q:ℝ)+3)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨r,hw⟩ := window heq he
  let n := 2*r
  have hn' : 2*r < q^n := Nat.lt_pow_self D.large
  let L : ℤ := (q^n : ℕ)
  have compare {z : X σ} {k l : ℤ} {b : A}
      (hx : Spells x.val k (blockWord σ n b)) (hz : Spells z.val l (blockWord σ n b))
      (t : ℤ) : dist (π (shift (k+t) x)) (π (shift (l+t) z)) ≤ ε := by
    have h := hw _ _ (center_agree hx hz (by rw [block_length D.len]; exact hn')) (t-r)
    simpa only [shift_shift, add_assoc, add_sub_cancel] using h.le
  obtain ⟨k,a,hk,hk'⟩ := D.repeat_copy hp hr x n
  let g := fun t => π (shift t x)
  have step' (t : ℤ) : dist (g t) (g (t+L)) ≤ ε := by
    have h := compare hk hk' (t-k)
    change dist (g (k+(t-k))) (g (k+L+(t-k))) ≤ ε at h
    rwa [show k+(t-k) = t by omega, show k+L+(t-k) = t+L by omega] at h
  let u : ℤ := -(pos (D.addr x) (n+1) : ℤ) + pos (D.addr x) n
  have near (z : X σ) (hz : D.addr z = D.addr x) :
      dist (g u) (π z) ≤ q*ε + ε := by
    obtain ⟨i,hi,hs⟩ := D.find_copy hp x n ((D.parent n z).val 0)
    have h := compare hs (D.origin z n) (pos (D.addr x) n)
    rw [hz, neg_add_cancel, shift_zero, add_right_comm] at h
    refine (dist_triangle _ (g (u+i*L)) _).trans (add_le_add ?_ h)
    exact (walk g L ε step' u i).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) he.le)
  have bound := (dist_triangle_left (π x) (π y) (g u)).trans
    (add_le_add (near x rfl) (near y hxy.symm))
  have hc : ε * (2*(q:ℝ)+3) = dist (π x) (π y) :=
    div_mul_cancel₀ _ (by positivity)
  linarith

end Tower
end LiuLiuMath.CRC.Nine
