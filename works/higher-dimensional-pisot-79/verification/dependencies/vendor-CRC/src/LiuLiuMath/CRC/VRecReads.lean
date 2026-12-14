import LiuLiuMath.CRC.PhysicalAPI

/-! # Comparing and inflating words in physical charts -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
variable {A Y : Type} {S : RealSubstitution A}

lemma vrec_total_nonneg (S : RealSubstitution A) (w : List A) : 0 ≤ total S.ℓ w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih => exact add_nonneg (S.pos a).le ih

/-- Locate a real coordinate in a word using half-open tile intervals. -/
lemma vrec_locate (S : RealSubstitution A) (w : List A) (t : ℝ)
    (hl : 0 ≤ t) (hr : t < total S.ℓ w) :
    ∃ l r a, w = l ++ a :: r ∧ total S.ℓ l ≤ t ∧ t < total S.ℓ l + S.ℓ a := by
  induction w generalizing t with
  | nil => exact (not_lt_of_ge hl hr).elim
  | cons a w ih =>
    by_cases h : t < S.ℓ a
    · exact ⟨[], w, a, rfl, hl, by simpa only [total, zero_add] using h⟩
    rw [total] at hr
    obtain ⟨l, r, b, hw, hu, hv⟩ := ih (t - S.ℓ a) (sub_nonneg.mpr (le_of_not_gt h))
      (by linarith)
    exact ⟨a :: l, r, b, by rw [List.cons_append, hw], by rw [total]; linarith,
      by rw [total]; linarith⟩

lemma Reads.vrec_slice {o : Y → ℝ → A → Prop} {x : Y} {u : ℝ} {l w r : List A}
    (h : S.Reads o x u (l ++ w ++ r)) :
    S.Reads o x (u + total S.ℓ l) w := by
  intro i j a hw
  rw [add_assoc, ← total_join]
  apply h (l ++ i) (j ++ r) a
  simp only [hw, List.append_assoc, List.cons_append]

lemma Reads.vrec_prefix {o : Y → ℝ → A → Prop} {x : Y} {u : ℝ} {w r : List A}
    (h : S.Reads o x u (w ++ r)) :
    S.Reads o x u w := by
  intro i j a hw
  apply h i (j ++ r) a
  rw [hw, List.append_assoc, List.cons_append]

namespace Charts
variable [TopologicalSpace Y] (T : S.Charts Y)

/-- At an interior coordinate of a shared word, the occurrence in the first
tiling has a matching occurrence at the same relative position in the second. -/
lemma vrec_copy {x y : Y} {u v t s : ℝ} {w : List A} {a : A}
    (hx : S.Reads T.occ x u w) (hy : S.Reads T.occ y v w)
    (ho : T.occ x t a) (hl : u ≤ t) (hr : t < u + total S.ℓ w)
    (hs : s - v = t - u) : T.occ y s a := by
  obtain ⟨l, r, b, hw, h₁, h₂⟩ := S.vrec_locate w (t-u) (sub_nonneg.mpr hl) (by linarith)
  obtain ⟨ht, ha⟩ := T.unique (t := t) ho (hx l r b hw)
    ⟨le_rfl, lt_add_of_pos_right t (S.pos a)⟩ ⟨by linarith, by linarith⟩
  rw [ha, show s = v + total S.ℓ l by linarith]
  exact hy l r b hw

/-- A contained reading transfers along with its ambient word. -/
lemma vrec_copy_read {x y : Y} {u v t s : ℝ} {w z : List A}
    (hx : S.Reads T.occ x u w) (hy : S.Reads T.occ y v w)
    (hz : S.Reads T.occ x t z) (hl : u ≤ t)
    (hr : t + total S.ℓ z ≤ u + total S.ℓ w)
    (hs : s - v = t - u) : S.Reads T.occ y s z := by
  intro l r a he
  apply T.vrec_copy hx hy (hz l r a he)
  · exact hl.trans (le_add_of_nonneg_right (S.vrec_total_nonneg l))
  · rw [he, total_join, total] at hr
    linarith [S.pos a, S.vrec_total_nonneg r]
  · linarith

/-- Inflation acts on any finite reading by concatenating the expanded tiles. -/
lemma vrec_expand {x : Y} {u : ℝ} {w : List A} (h : S.Reads T.occ x u w) (n : ℕ) :
    S.Reads T.occ (T.inflate n x) (S.ρ ^ n * u) (w.flatMap (blockWord S.σ n)) := by
  induction w generalizing u with
  | nil =>
    intro l r a he
    simp at he
  | cons a w ih =>
    have ha : T.occ x u a := by simpa only [total, add_zero] using h [] w a rfl
    have hw : S.Reads T.occ x (u + S.ℓ a) w := by
      intro i j b e
      rw [add_assoc, ← total]
      exact h (a :: i) j b (by rw [List.cons_append, e])
    rw [List.flatMap_cons]
    apply (T.expand ha n).join
    rw [physical_block, ← mul_add]
    exact ih hw

/-- A cover in a preimage gives a full expanded tile covering the chosen point. -/
lemma vrec_cover (covers : ∀ x t, ∃ u a, T.occ x u a ∧ u ≤ t ∧ t < u + S.ℓ a)
    (x : Y) (n : ℕ) (t : ℝ) :
    ∃ u a, T.occ x u a ∧ S.ρ ^ n * u ≤ t ∧ t < S.ρ ^ n * u + S.ρ ^ n * S.ℓ a := by
  have hp := pow_pos S.positive n
  obtain ⟨u, a, ho, hl, hr⟩ := covers x (t / S.ρ ^ n)
  exact ⟨u, a, ho, (le_div_iff₀' hp).mp hl, by
    rw [← mul_add]
    exact (div_lt_iff₀' hp).mp hr⟩

/-- Two overlapping copies induce a local period on every copy of the word. -/
lemma vrec_patch_period {x y : Y} {u v p t : ℝ} {w : List A} {a : A}
    (hx : S.Reads T.occ x u w) (hx' : S.Reads T.occ x (u + p) w)
    (hy : S.Reads T.occ y v w) (ho : T.occ y t a) (hp : 0 < p)
    (hl : v ≤ t) (hr : t + p < v + total S.ℓ w) :
    T.occ y (t + p) a := by
  have h : T.occ x (u + p + (t-v)) a :=
    T.vrec_copy hy hx' ho hl (by linarith) (by ring)
  exact T.vrec_copy hx hy h (by linarith) (by linarith) (by ring)

end Charts
end LiuLiuMath.CRC.RealSubstitution
