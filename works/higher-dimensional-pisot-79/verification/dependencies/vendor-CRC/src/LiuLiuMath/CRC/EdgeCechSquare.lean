import LiuLiuMath.CRC.EdgeCechSums

/-!
# Two substitutions and the vertex potential

A zero phase is preserved by a whole block translation. Thus a higher
block can be summed by splitting its spelling, without any assumption
about compositions of the tower's parent maps.
-/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine
namespace EdgeCech
variable {A V : Type*} {σ : A → List A} {q : ℕ}

private lemma split_spelling {x : X σ} {u v : List A}
    (h : Spells x.val 0 (u ++ v)) :
    Spells x.val 0 u ∧ Spells (shift u.length x).val 0 v := by
  constructor
  · intro i hi
    have e := h i (by rw [List.length_append]; omega)
    rw [List.getElem_append_left hi] at e
    exact e
  · intro i hi
    have e := h (u.length + i) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at e
    simpa only [shift, zero_add, Nat.cast_add, Nat.add_sub_cancel_left] using e

section Pulls
variable [TopologicalSpace A] (D : Tower σ q)

lemma sum_expanded {n : ℕ} {f : X σ → ℚ} {F : A → ℚ} (h : ReadsBlock D f n F)
    (w : List A) (x : X σ) (hx : pos (D.addr x) n = 0)
    (hs : Spells x.val 0 (w.flatMap (blockWord σ n))) :
    orbitSum f (w.flatMap (blockWord σ n)).length x = (w.map F).sum := by
  induction w generalizing x with
  | nil => simp [orbitSum]
  | cons a w ih =>
    rw [List.flatMap_cons] at hs
    obtain ⟨ha,hw⟩ := split_spelling hs
    rw [block_length D.len] at hw
    have hz : pos (D.addr (shift (q^n : ℕ) x)) n = 0 := by
      have e := D.step (q^n : ℕ) x n
      rw [hx, Nat.cast_zero, zero_add, Int.emod_self] at e
      omega
    rw [List.flatMap_cons, List.length_append, block_length D.len, orbitSum_add,
      h a x hx ha, ih _ hz hw, List.map_cons, List.sum_cons]

lemma pull {n : ℕ} {f : X σ → ℚ} {F : A → ℚ} (h : ReadsBlock D f n F) :
    ReadsBlock D f (n+1) (fun a => ((σ a).map F).sum) := by
  intro a x hx hs
  have hz : pos (D.addr x) n = 0 := by
    exact Nat.eq_zero_of_le_zero ((pos_mono (D.addr x) (Nat.le_succ n)).trans hx.le)
  have hsum := sum_expanded D h (σ a) x hz hs
  change orbitSum f (blockWord σ (n+1) a).length x = _ at hsum
  rwa [block_length D.len] at hsum

lemma pull_twice {n : ℕ} {f : X σ → ℚ} {F : A → ℚ} (h : ReadsBlock D f n F) :
    ReadsBlock D f (n+2) (fun a => (((σ a).flatMap σ).map F).sum) := by
  intro a x hx hs
  rw [pull D (pull D h) a x hx hs]
  dsimp only
  generalize σ a = w
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

end Pulls

section Counts
variable [DecidableEq A]

private lemma sum_count [Fintype A] (F : A → ℚ) (w : List A) :
    (w.map F).sum = ∑ b, (w.count b : ℚ) * F b := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    simp [add_comm]

/-- Pairing the square count identity with an arbitrary letter weight. -/
lemma square_formula [Finite A] (E : Edges σ q V) (F : A → ℚ) :
    ∃ (C : ℚ) (P : V → ℚ), ∀ a, (((σ a).flatMap σ).map F).sum + P (E.src a) =
      C + P (E.dst a) := by
  let _ := Fintype.ofFinite A
  refine ⟨∑ b, (E.u b : ℚ) * F b, fun v => ∑ b, (E.h v b : ℚ) * F b, ?_⟩
  intro a
  simp only [sum_count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, E.square]

end Counts

lemma orbitSum_sub_const (f : X σ → ℚ) (c : ℚ) (m : ℕ) (x : X σ) :
    orbitSum (fun y => f y - c) m x = orbitSum f m x - m * c := by
  simp only [orbitSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

variable [TopologicalSpace A] (D : Tower σ q)

/-- After centering, each complete high block integrates to the potential
difference from its source to its target. -/
theorem centered_blocks [DiscreteTopology A] [Finite A] [DecidableEq A]
    (E : Edges σ q V) (f : X σ → ℚ) (hf : IsLocallyConstant f) :
    ∃ (n : ℕ) (c : ℚ) (P : V → ℚ),
      ReadsBlock D (fun y => f y - c) n (fun a => P (E.dst a) - P (E.src a)) := by
  obtain ⟨n,F,hF⟩ := readsBlock_of_local D E f hf
  obtain ⟨C,P,hP⟩ := square_formula E F
  have hq : 0 < q := Nat.zero_lt_of_lt D.large
  have hne : (↑(q^(n+2) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hq _).ne'
  refine ⟨n+2, C / (q^(n+2) : ℕ), P, ?_⟩
  intro a x hx hs
  rw [orbitSum_sub_const, pull_twice D hF a x hx hs, mul_comm _ (C / _),
    div_mul_cancel₀ _ hne]
  dsimp only
  linarith [hP a]

end EdgeCech
end LiuLiuMath.CRC.Nine
