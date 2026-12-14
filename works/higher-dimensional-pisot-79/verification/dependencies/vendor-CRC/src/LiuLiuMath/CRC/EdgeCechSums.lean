import LiuLiuMath.CRC.EdgeCechParent
import LiuLiuMath.CRC.SuspensionLocals

/-!
# Local sums on aligned blocks

At level n+1 the adjacent blocks supply the last and first n-blocks
respectively. Their letters are prescribed by the two vertices of the
central edge. These collars suffice to evaluate every window on it.
-/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine
namespace EdgeCech

variable {A V : Type*} {σ : A → List A} {q : ℕ}

def orbitSum (f : X σ → ℚ) (m : ℕ) (x : X σ) : ℚ :=
  ∑ i ∈ Finset.range m, f (shift i x)

lemma orbitSum_add (f : X σ → ℚ) (m l : ℕ) (x : X σ) :
    orbitSum f (m+l) x = orbitSum f m x + orbitSum f l (shift m x) := by
  simp only [orbitSum, Finset.sum_range_add, shift_shift, Nat.cast_add]

private lemma agree_spelled {x y : X σ} {w : List A} {s i : ℤ}
    (hx : Spells x.val s w) (hy : Spells y.val s w)
    (h₁ : s ≤ i) (h₂ : i < s + w.length) : x.val i = y.val i := by
  let j := (i-s).toNat
  have hj : j < w.length := by unfold j; omega
  have he : s + j = i := by unfold j; omega
  simpa only [he] using (hx j hj).trans (hy j hj).symm

variable [TopologicalSpace A] (D : Tower σ q)

lemma aligned_origin (n : ℕ) (x : X σ) (hx : pos (D.addr x) n = 0) :
    Spells x.val 0 (blockWord σ n ((D.parent n x).val 0)) := by
  simpa only [hx, Nat.cast_zero, neg_zero] using D.origin x n

section Collars
variable [DecidableEq A] (E : Edges σ q V)
include E

theorem collars (n : ℕ) (x : X σ) (a : A) (hx : pos (D.addr x) (n+1) = 0)
    (hs : Spells x.val 0 (blockWord σ (n+1) a)) :
    Spells x.val (-(↑(q^n : ℕ) : ℤ)) (blockWord σ n (E.loop (E.src a))) ∧
    Spells x.val (q^(n+1) : ℕ) (blockWord σ n (E.loop (E.dst a))) := by
  let p := D.parent (n+1) x
  have ha : p.val 0 = a := E.data.decode_block (aligned_origin D _ x hx) hs
  constructor
  · have hp : E.src a = E.dst (p.val (-1)) := by
      simpa only [neg_add_cancel, ha] using E.path p (-1)
    obtain ⟨u,hu⟩ := E.stop (p.val (-1))
    have hlen : u.length + 1 = q := by
      simpa only [hu, List.length_append, List.length_singleton] using D.len (p.val (-1))
    have hw := D.subblock (D.tiles (n+1) x (-1)) (u := u) (v := []) hu
    have hm : (u.length : ℤ) * (q^n : ℕ) + (q^n : ℕ) = (q^(n+1) : ℕ) := by
      rw [← add_one_mul, ← Nat.cast_succ, Nat.succ_eq_add_one, hlen, pow_succ', Nat.cast_mul]
    rw [hx, Nat.cast_zero, sub_zero, neg_one_mul, show -(↑(q^(n+1) : ℕ) : ℤ) +
      (u.length : ℤ) * (q^n : ℕ) = -(↑(q^n : ℕ) : ℤ) by omega] at hw
    rw [hp]
    exact hw
  · have hp : E.dst a = E.src (p.val 1) := by
      simpa only [zero_add, ha] using (E.path p 0).symm
    obtain ⟨v,hv⟩ := E.start (p.val 1)
    have hw := D.subblock (D.tiles (n+1) x 1) (u := []) (v := v) hv
    rw [hp]
    simpa only [hx, Nat.cast_zero, sub_zero, one_mul, List.length_nil, zero_mul, add_zero]
      using hw

/-- Equal aligned blocks have the same symbols throughout the two collars. -/
lemma agree_on_collars (n : ℕ) (a : A) {x y : X σ}
    (hx : pos (D.addr x) (n+1) = 0) (hy : pos (D.addr y) (n+1) = 0)
    (sx : Spells x.val 0 (blockWord σ (n+1) a))
    (sy : Spells y.val 0 (blockWord σ (n+1) a))
    (i : ℤ) (hl : -(↑(q^n : ℕ) : ℤ) ≤ i)
    (hr : i < (↑(q^(n+1) : ℕ) : ℤ) + (q^n : ℕ)) :
    x.val i = y.val i := by
  obtain ⟨lx,rx⟩ := collars D E n x a hx sx
  obtain ⟨ly,ry⟩ := collars D E n y a hy sy
  by_cases hi : i < 0
  · exact agree_spelled lx ly hl (by rw [block_length D.len]; omega)
  by_cases hj : i < (q^(n+1) : ℕ)
  · exact agree_spelled sx sy (by omega) (by rw [block_length D.len]; omega)
  exact agree_spelled rx ry (by omega) (by rw [block_length D.len]; omega)

end Collars

/-- At a zero phase, the sum is read from the single parent letter. -/
def ReadsBlock (f : X σ → ℚ) (n : ℕ) (F : A → ℚ) : Prop :=
  ∀ (a : A) (x : X σ), pos (D.addr x) n = 0 →
    Spells x.val 0 (blockWord σ n a) → orbitSum f (q^n) x = F a

section Uniform
variable [DecidableEq A] (E : Edges σ q V)
include E

lemma readsBlock_of_window (f : X σ → ℚ) (k n : ℕ) (hk : k ≤ q^n)
    (hw : ∀ x y : X σ, (∀ j : ℤ, -(k:ℤ) ≤ j → j < k → x.val j = y.val j) → f x = f y) :
    ∃ F : A → ℚ, ReadsBlock D f (n+1) F := by
  classical
  let P (a : A) (x : X σ) := pos (D.addr x) (n+1) = 0 ∧
    Spells x.val 0 (blockWord σ (n+1) a)
  refine ⟨fun a => if h : ∃ x, P a x then orbitSum f (q^(n+1)) h.choose else 0, ?_⟩
  intro a x hx sx
  have hex : ∃ y, P a y := ⟨x,hx,sx⟩
  simp only [dite_eq_left hex]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply hw
  intro j hj hj'
  exact agree_on_collars D E n a hx hex.choose_spec.1 sx hex.choose_spec.2
    ((i : ℤ) + j) (by omega) (by omega)

theorem readsBlock_of_local [DiscreteTopology A] [Finite A]
    (f : X σ → ℚ) (hf : IsLocallyConstant f) :
    ∃ n F, ReadsBlock D f n F := by
  obtain ⟨k,hk⟩ := Suspension.uniform_window (σ := σ) (f := f) hf
  exact ⟨k+1, readsBlock_of_window D E f k k (Nat.lt_pow_self D.large).le hk⟩

end Uniform

end EdgeCech
end LiuLiuMath.CRC.Nine
