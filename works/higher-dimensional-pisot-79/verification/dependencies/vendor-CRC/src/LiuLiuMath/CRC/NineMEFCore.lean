import LiuLiuMath.CRC.TwoSided
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two-sided shifts, digit addresses and level decompositions for Nine, §§2–4. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine
open Filter Topology Set

variable {A : Type*} {σ : A → List A} {q : ℕ}

/-- The underlying subtype of CRC.Subshift, with the inherited product topology. -/
abbrev X (σ : A → List A) := {x : ℤ → A // ∀ k w, Spells x k w → Legal σ w}

def shift (t : ℤ) (x : X σ) : X σ :=
  ⟨fun j => x.val (t + j), by
    intro k w h
    apply x.property (t+k) w
    intro i hi
    rw [add_assoc]
    exact h i hi⟩

@[simp] lemma shift_zero (x : X σ) : shift 0 x = x := by
  ext j
  exact congrArg x.val (zero_add j)

lemma shift_shift (s t : ℤ) (x : X σ) : shift s (shift t x) = shift (t+s) x := by
  ext j
  exact congrArg x.val (add_assoc t s j).symm

lemma shift_continuous [TopologicalSpace A] (t : ℤ) :
    Continuous (shift (σ := σ) t) :=
  by
    unfold shift
    apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (t+j)).comp continuous_subtype_val

theorem compact_shift [TopologicalSpace A] [DiscreteTopology A] [Finite A] (σ : A → List A) :
    CompactSpace (X σ) := by
  let s : Set (ℤ → A) := {x | ∀ k w, Spells x k w → Legal σ w}
  change CompactSpace (↥s)
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  apply isClosed_iff_clusterPt.mpr
  intro x hx k w h
  have hs : ∀ᶠ y : ℤ → A in 𝓝 x, Spells y k w := by
    have he : ∀ᶠ y : ℤ → A in 𝓝 x, ∀ i : Fin w.length, y (k+i.val) = w[i.val] := by
      apply eventually_all.mpr
      intro i
      exact (continuous_apply (k+(i.val : ℤ))).continuousAt.preimage_mem_nhds
        ((isOpen_discrete {w[i.val]}).mem_nhds (h i.val i.isLt))
    exact he.mono fun _ hy i hi => hy ⟨i,hi⟩
  obtain ⟨y,hy,hp⟩ := mem_closure_iff_nhds.mp (mem_closure_iff_clusterPt.mpr hx)
    _ hs
  exact hp k w hy

abbrev Addr (q : ℕ) := ℕ → Fin q

def pos (a : Addr q) : ℕ → ℕ
  | 0 => 0
  | n+1 => pos a n + q^n * (a n).val

lemma pos_lt (a : Addr q) (n : ℕ) : pos a n < q^n := by
  induction n with
  | zero => simp [pos]
  | succ n ih =>
    rw [pos, pow_succ]
    calc
      _ < q^n + q^n * (a n).val := Nat.add_lt_add_right ih _
      _ = q^n * ((a n).val + 1) := by rw [Nat.mul_succ, add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (a n).isLt

lemma pos_mono (a : Addr q) : Monotone (pos a) :=
  monotone_nat_of_le_succ fun n => by rw [pos]; omega

lemma room_mono (a : Addr q) : Monotone (fun n => q^n - pos a n) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := Nat.mul_le_mul_left (q^n) (show (a n).val + 1 ≤ q from (a n).isLt)
  rw [Nat.mul_succ] at h
  rw [pos, pow_succ]
  omega

lemma block_length (len : ∀ b, (σ b).length = q) (n : ℕ) (b : A) :
    (blockWord σ n b).length = q^n := by
  induction n generalizing b with
  | zero => simp [blockWord]
  | succ n ih =>
    have hf (w : List A) : (w.flatMap (blockWord σ n)).length = w.length * q^n := by
      induction w with
      | nil => simp
      | cons a w hw =>
        rw [List.flatMap_cons, List.length_append, ih, hw, List.length_cons,
          Nat.succ_mul, add_comm]
    rw [blockWord, hf, len, pow_succ']

/-- Section 2 input. At *every* parent site the actual iterate is spelled,
with one common phase. The shift law records addition on all finite quotients. -/
structure Tower (σ : A → List A) (q : ℕ) [TopologicalSpace A] where
  large : 1 < q
  len : ∀ b, (σ b).length = q
  addr : X σ → Addr q
  cont : Continuous addr
  onto : Function.Surjective addr
  step : ∀ t x n, (pos (addr (shift t x)) n : ℤ) = (pos (addr x) n + t) % (q^n : ℕ)
  parent : ℕ → X σ → X σ
  tiles : ∀ n x (j : ℤ), Spells x.val (j * (q^n : ℕ) - pos (addr x) n)
    (blockWord σ n ((parent n x).val j))

lemma spells_part {x : ℤ → A} {k : ℤ} {u w v : List A}
    (h : Spells x k (u ++ w ++ v)) : Spells x (k + u.length) w := by
  intro i hi
  have hl : u.length + i < (u ++ w).length := by rw [List.length_append]; omega
  have e := h (u.length + i) (by rw [List.length_append]; omega)
  rw [List.getElem_append_left hl, List.getElem_append_right (by omega)] at e
  simpa only [Nat.add_sub_cancel_left, Nat.cast_add, ← add_assoc] using e

namespace Tower
variable [TopologicalSpace A] (D : Tower σ q)

lemma origin (x : X σ) (n : ℕ) :
    Spells x.val (-(pos (D.addr x) n : ℤ)) (blockWord σ n ((D.parent n x).val 0)) := by
  simpa only [zero_mul, zero_sub] using D.tiles n x 0

include D in
lemma subblock {x : ℤ → A} {k : ℤ} {n : ℕ} {b c : A} {u v : List A}
    (h : Spells x k (blockWord σ (n+1) b)) (e : σ b = u ++ c :: v) :
    Spells x (k + (u.length : ℤ) * (q^n : ℕ)) (blockWord σ n c) := by
  have hf (w : List A) : (w.flatMap (blockWord σ n)).length = w.length * q^n := by
    induction w with
    | nil => simp
    | cons a w hw =>
      rw [List.flatMap_cons, List.length_append, block_length D.len, hw, List.length_cons,
        Nat.succ_mul, add_comm]
  simp only [blockWord, e, List.flatMap_append, List.flatMap_cons, ← List.append_assoc] at h
  simpa only [hf, Nat.cast_mul] using spells_part h

end Tower
end LiuLiuMath.CRC.Nine
