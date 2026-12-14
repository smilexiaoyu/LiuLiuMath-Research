import LiuLiuMath.CRC.NativeAPI
import LiuLiuMath.CRC.SuspensionWindows

/-!
# Decoding the parents in an edge tower

Fixed-length substitution words split uniquely into shorter blocks. Therefore
the phase and the letters of the point determine every parent coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine
open Filter Topology

variable {A V : Type*} {σ : A → List A} {q : ℕ}

private lemma flatMap_injective_of_length {f : A → List A} {l : ℕ}
    (hl : 0 < l) (hlen : ∀ a, (f a).length = l) (hf : Function.Injective f) :
    Function.Injective (fun w : List A => w.flatMap f) := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      have e := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        hlen] at e
      omega
  | cons a u ih =>
    cases v with
    | nil =>
      have e := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        hlen] at e
      omega
    | cons b v =>
      simp only [List.flatMap_cons] at h
      obtain ⟨hab, huv⟩ := List.append_inj h ((hlen a).trans (hlen b).symm)
      rw [hf hab, ih huv]

namespace Marker
variable (M : Marker σ q)
include M

theorem blockWord_injective (n : ℕ) : Function.Injective (blockWord σ n) := by
  induction n with
  | zero =>
    intro a b h
    simpa only [blockWord, List.cons.injEq, and_true] using h
  | succ n ih =>
    have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < 4) M.big
    intro a b h
    exact M.inj (flatMap_injective_of_length (pow_pos hq n) (block_length M.len n) ih h)

lemma decode_block {n : ℕ} {x : ℤ → A} {k : ℤ} {a b : A}
    (ha : Spells x k (blockWord σ n a)) (hb : Spells x k (blockWord σ n b)) :
    a = b := by
  apply M.blockWord_injective n
  apply List.ext_getElem
  · rw [block_length M.len, block_length M.len]
  exact fun i hi hj => (ha i hi).symm.trans (hb i hj)

end Marker

namespace Tower
variable [TopologicalSpace A] (D : Tower σ q)

lemma phase_local (n : ℕ) : IsLocallyConstant (fun x : X σ => pos (D.addr x) n) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, D.addr y i = D.addr x i := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply (i : ℕ)).comp D.cont).continuousAt.preimage_mem_nhds
      ((isOpen_discrete {D.addr x i}).mem_nhds rfl)
  exact h.mono fun _ hy => pos_congr (fun i hi => hy ⟨i,hi⟩)

variable (M : Marker σ q)
include M

/-- A parent symbol is read from a locally fixed finite interval. -/
lemma parent_coord_local [DiscreteTopology A] (n : ℕ) (j : ℤ) :
    IsLocallyConstant (fun x : X σ => (D.parent n x).val j) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht := D.tiles n x j
  have h : IsOpen {y : X σ | Spells y.val (j * (q^n : ℕ) - pos (D.addr x) n)
      (blockWord σ n ((D.parent n x).val j))} :=
    (Suspension.open_spells _ _).preimage continuous_subtype_val
  filter_upwards [(D.phase_local n).eventually_eq x, h.mem_nhds ht] with y hy hw
  have ty := D.tiles n y j
  change pos (D.addr y) n = pos (D.addr x) n at hy
  rw [hy] at ty
  exact M.decode_block ty hw

theorem parent_continuous [DiscreteTopology A] (n : ℕ) : Continuous (D.parent n) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun j => (D.parent_coord_local M n j).continuous

/-- Translating the origin by `t` moves the parent by the number `d` of
whole blocks crossed, computed from the two phases. -/
theorem parent_translate (n : ℕ) (x : X σ) (t d : ℤ)
    (h : (pos (D.addr x) n : ℤ) + t =
      (pos (D.addr (shift t x)) n : ℤ) + d * (q^n : ℕ)) :
    D.parent n (shift t x) = shift d (D.parent n x) := by
  apply Subtype.ext
  funext j
  have hs := D.tiles n (shift t x) j
  have ht := D.tiles n x (d+j)
  apply M.decode_block _ ht
  intro i hi
  have e := hs i hi
  change x.val (t + (j * (q^n : ℕ) - (pos (D.addr (shift t x)) n : ℤ) + i)) = _ at e
  rw [add_mul, show d * (q^n : ℕ) + j * (q^n : ℕ) - (pos (D.addr x) n : ℤ) + i =
    t + (j * (q^n : ℕ) - (pos (D.addr (shift t x)) n : ℤ) + i) by omega]
  exact e

theorem parent_step_inside (n : ℕ) (x : X σ) (h : pos (D.addr x) n + 1 < q^n) :
    pos (D.addr (shift 1 x)) n = pos (D.addr x) n + 1 ∧
    D.parent n (shift 1 x) = D.parent n x := by
  have he := D.step 1 x n
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at he
  refine ⟨by omega, ?_⟩
  simpa only [shift_zero] using D.parent_translate M n x 1 0 (by rw [zero_mul]; omega)

theorem parent_step_end (n : ℕ) (x : X σ) (h : pos (D.addr x) n + 1 = q^n) :
    pos (D.addr (shift 1 x)) n = 0 ∧
    D.parent n (shift 1 x) = shift 1 (D.parent n x) := by
  have he := D.step 1 x n
  rw [show (pos (D.addr x) n : ℤ) + 1 = (q^n : ℕ) by omega, Int.emod_self] at he
  exact ⟨by omega, D.parent_translate M n x 1 1 (by rw [one_mul]; omega)⟩

theorem parent_rewind (n : ℕ) (x : X σ) :
    pos (D.addr (shift (-(pos (D.addr x) n : ℤ)) x)) n = 0 ∧
    D.parent n (shift (-(pos (D.addr x) n : ℤ)) x) = D.parent n x := by
  have he := D.step (-(pos (D.addr x) n : ℤ)) x n
  rw [add_neg_cancel, Int.zero_emod] at he
  refine ⟨by omega, ?_⟩
  simpa only [shift_zero] using D.parent_translate M n x (-(pos (D.addr x) n : ℤ)) 0
    (by rw [zero_mul]; omega)

end Tower
end LiuLiuMath.CRC.Nine
