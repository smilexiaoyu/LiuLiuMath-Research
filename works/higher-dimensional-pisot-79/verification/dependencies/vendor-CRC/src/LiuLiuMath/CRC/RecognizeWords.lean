import LiuLiuMath.CRC.NativeAPI

/-! # Concatenation and indexing of uniform substitutions on the integer line

The tiling predicate is independent of legality. In particular, uniqueness will
also apply to a proposed decomposition whose parent is just a sequence of labels.
-/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine.Recognize

variable {A : Type*} {σ τ : A → List A} {q r : ℕ}
  {x y z : ℤ → A} {d e : ℤ}

lemma block_one (σ : A → List A) : blockWord σ 1 = σ := by
  funext a
  change (σ a).flatMap (fun b => [b]) = σ a
  induction σ a with
  | nil => rfl
  | cons b w ih => rw [List.flatMap_cons, ih]; rfl

/-- Phase `d` puts the beginning of the zeroth word at `-d`. -/
def Tiled (σ : A → List A) (q : ℕ) (x y : ℤ → A) (d : ℤ) : Prop :=
  ∀ j : ℤ, Spells x (j * (q : ℤ) - d) (σ (y j))

lemma spells_append {k : ℤ} {u v : List A} (hu : Spells x k u)
    (hv : Spells x (k + u.length) v) : Spells x k (u ++ v) := by
  intro i hi
  by_cases h : i < u.length
  · rw [List.getElem_append_left h]
    exact hu i h
  · rw [List.getElem_append_right (by omega)]
    rw [List.length_append] at hi
    have he := hv (i - u.length) (by omega)
    rwa [show k + (u.length : ℤ) + ↑(i - u.length) = k + i by omega] at he

lemma Tiled.expand (h : Tiled σ q x y d) (len : ∀ a, (σ a).length = q)
    {k : ℤ} {w : List A} (hw : Spells y k w) :
    Spells x (k * q - d) (w.flatMap σ) := by
  induction w generalizing k with
  | nil => intro i hi; simp at hi
  | cons a w ih =>
    have ha := hw 0 (by simp)
    simp only [Nat.cast_zero, add_zero, List.getElem_cons_zero] at ha
    rw [List.flatMap_cons]
    apply spells_append
    · rw [← ha]; exact h k
    · rw [len, show k * (q : ℤ) - d + q = (k+1) * q - d by ring]
      apply ih
      intro i hi
      have he := hw (i+1) (by simpa)
      rw [List.getElem_cons_succ, Nat.cast_succ, show k + ((i : ℤ) + 1) = k+1+i by omega] at he
      exact he

lemma Tiled.comp (h : Tiled σ q x y d) (len : ∀ a, (σ a).length = q)
    (g : Tiled τ r y z e) :
    Tiled (fun a => (τ a).flatMap σ) (q*r) x z (d + q * e) := by
  intro j
  rw [Nat.cast_mul, show j * ((q : ℤ) * r) - (d + q * e) = (j * r - e) * q - d by ring]
  exact h.expand len (g j)

lemma Tiled.translate (h : Tiled σ q x y d) (t k : ℤ)
    (he : d + t = k * q + e) :
    Tiled σ q (fun j => x (t+j)) (fun j => y (k+j)) e := by
  intro j i hi
  change x (t + (j * q - e + i)) = _
  rw [show t + (j * (q : ℤ) - e + i) = (k+j) * q - d + i by
    rw [add_mul]; omega]
  exact h (k+j) i hi

lemma Tiled.same_parent (h : Tiled σ q x y d) (g : Tiled σ q x z d)
    (len : ∀ a, (σ a).length = q) (inj : Function.Injective σ) : y = z := by
  funext j
  apply inj
  apply List.ext_getElem
  · rw [len, len]
  intro i hi hi'
  exact (h j i hi).symm.trans (g j i hi')

/-- A least nonnegative digit, including at negative integer sites. -/
def offset (hq : 0 < q) (t : ℤ) : Fin q :=
  ⟨(t % q).toNat, by have := Int.emod_lt_of_pos t (show (0 : ℤ) < q by omega); omega⟩

lemma offset_val (hq : 0 < q) (t : ℤ) : ((offset hq t).val : ℤ) = t % q :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma locate (hq : 0 < q) (t : ℤ) :
    t = t / q * q + (offset hq t).val := by
  rw [offset_val, Int.ediv_mul_add_emod]

lemma Tiled.same_child (h : Tiled σ q x y d) (g : Tiled σ q z y d)
    (len : ∀ a, (σ a).length = q) (hq : 0 < q) : x = z := by
  funext k
  let i := offset hq (k+d)
  let j := (k+d) / q
  have e : k = j * q - d + i.val := by
    have hl := locate hq (k+d)
    unfold i j
    omega
  have hi : i.val < (σ (y j)).length := by rw [len]; exact i.isLt
  exact (congrArg x e).trans ((h j i.val hi).trans
    ((g j i.val hi).symm.trans (congrArg z e.symm)))

def letter (len : ∀ a, (σ a).length = q) (i : Fin q) (a : A) : A :=
  (σ a)[i.val]'(by rw [len]; exact i.isLt)

/-- Concatenate all the substituted labels on the integer line. -/
def assemble (len : ∀ a, (σ a).length = q) (hq : 0 < q) (d : ℤ) (y : ℤ → A) :
    ℤ → A := fun k => letter len (offset hq (k+d)) (y ((k+d) / q))

lemma assemble_tiled (len : ∀ a, (σ a).length = q) (hq : 0 < q) (d : ℤ) (y : ℤ → A) :
    Tiled σ q (assemble len hq d y) y d := by
  intro j i hi
  have hiq : i < q := by rwa [len] at hi
  have hi' : (i : ℤ) < q := by omega
  have hq' : (q : ℤ) ≠ 0 := by omega
  have ho : offset hq (j * q + i) = ⟨i,hiq⟩ := by
    apply Fin.ext
    simp only [offset, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) hi',
      Int.toNat_natCast]
  unfold assemble
  rw [show j * (q : ℤ) - d + i + d = j * q + i by omega, ho,
    Int.mul_add_ediv_right _ _ hq', Int.ediv_eq_zero_of_lt (by omega) hi', add_zero]
  rfl

end LiuLiuMath.CRC.Nine.Recognize

