import LiuLiuMath.CRC.Signals

/-!
# Displaced words and their integer populations

A chain records its formal signed boundary and its integer observations.
An inflated edge is the concatenation of the successive letters of a word.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC

variable {L T A N : Type*} [AddCommGroup L] [AddAction L T]
  [AddCommGroup N] [Module (Laurent L) N]

abbrev Chain (L T : Type*) [AddCommGroup L] := Laurent L × (T → ℤ)

def inflate (B : L →+ L) (down : T → T) : AddMonoid.End (Chain L T) where
  toFun x := (push B x.1, x.2 ∘ down)
  map_zero' := Prod.ext (map_zero _) rfl
  map_add' x y := Prod.ext (map_add _ x.1 y.1) rfl

lemma inflate_smul (B : L →+ L) (down : T → T)
    (cov : ∀ (v : L) t, down (B v +ᵥ t) = v +ᵥ down t)
    (a : Laurent L) (x : Chain L T) :
    inflate B down (a • x) = push B a • inflate B down x := by
  induction a using laurent_induction with
  | monomial v =>
    rw [push_X]
    refine Prod.ext ?_ ?_
    · change push B (X v * x.1) = X (B v) * push B x.1
      rw [map_mul, push_X]
    · funext t
      change (X v • x.2) (down t) = (X (B v) • (x.2 ∘ down)) t
      rw [X_act, X_act, Function.comp_apply, ← map_neg, cov]
  | add a b ha hb => rw [map_add, add_smul, add_smul, map_add, ha, hb]
  | smul k a ha =>
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul (Laurent L) k a,
      ← Int.cast_smul_eq_zsmul (Laurent L) k (push B a), smul_eq_mul, smul_eq_mul,
      mul_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, ha]

def pop : List A → A →₀ ℤ
  | [] => 0
  | i :: w => Finsupp.single i 1 + pop w

def word (ℓ : A → L) (p : A → N) : List A → N
  | [] => 0
  | i :: w => p i + X (ℓ i) • word ℓ p w

def total (ℓ : A → L) : List A → L
  | [] => 0
  | i :: w => ℓ i + total ℓ w

lemma word_map {M : Type*} [AddCommGroup M] [Module (Laurent L) M]
    (ℓ : A → L) (p : A → N) (j : N →ₗ[Laurent L] M) (w : List A) :
    j (word ℓ p w) = word ℓ (j ∘ p) w := by
  induction w with
  | nil => simp [word]
  | cons i w ih => rw [word, map_add, map_smul, ih, word, Function.comp_apply]

lemma word_mem {E : Submodule (Laurent L) N}
    (ℓ : A → L) (p : A → N) (hp : ∀ i, p i ∈ E) (w : List A) :
    word ℓ p w ∈ E := by
  induction w with
  | nil => exact E.zero_mem
  | cons i w ih => exact E.add_mem (hp i) (E.smul_mem _ ih)

theorem word_pop {E : Submodule (Laurent L) N}
    (ℓ : A → L) (p : A → N) (hp : ∀ i, p i ∈ E) (w : List A) :
    word ℓ p w - Finsupp.lift N ℤ A p (pop w) ∈ augmentation L • E := by
  induction w with
  | nil => simp [word, pop]
  | cons i w ih =>
    have hi : Finsupp.lift N ℤ A p (Finsupp.single i 1) = p i := by
      simp [Finsupp.lift_apply]
    have ha : X (ℓ i) - 1 ∈ augmentation L := by change aug L _ = 0; simp
    have ht := Submodule.smul_mem_smul ha (word_mem ℓ p hp w)
    rw [sub_smul, one_smul] at ht
    rw [word, pop, map_add, hi, add_sub_add_left_eq_sub]
    have he := Submodule.add_mem _ ht ih
    rwa [sub_add_sub_cancel] at he

def tile (ℓ : A → L) (label : A → T → ℤ) (i : A) : Chain L T :=
  (1 - X (ℓ i), label i)

@[simp] lemma word_boundary (ℓ : A → L) (label : A → T → ℤ) (w : List A) :
    (word ℓ (tile ℓ label) w).1 = 1 - X (total ℓ w) := by
  induction w with
  | nil => simp [word,total]
  | cons i w ih =>
    change (1 - X (ℓ i)) + X (ℓ i) * (word ℓ (tile ℓ label) w).1 = 1 - X (ℓ i + total ℓ w)
    rw [ih, X_add]
    ring

end LiuLiuMath.CRC
