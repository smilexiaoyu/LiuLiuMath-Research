/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Sparse.Stream

/-!
# Expanded block boundaries and symbolic discrepancies

At descendant depth n + 1 each irreducible mismatch has distinct final
letters and a common initial expansion of a. We place the left endpoint
at the first unequal symbol and the right endpoint at the final symbol.
-/

namespace Papers.periodic_ar_algebraic_transcendence.Sparse

public section

open SymbolicDynamics.Substitution

variable {A : Type*} [DecidableEq A]

/-- Shift after the chosen density depth and a further `n + 1` substitutions. -/
@[expose] def displacement (a : A) (tail : List A) (N n : ℕ) : ℕ :=
  width (a :: tail) (n + 1 + N) [a]

/-- Start of expanded block `k`. -/
@[expose] def boundary (p : List A) (w : ℕ → Pair A) (n k : ℕ) : ℕ :=
  extent p (n + 1) (initial w k)

/-- Last inclusive position of expanded block `k`. -/
@[expose] def lastPos (p : List A) (w : ℕ → Pair A) (n k : ℕ) : ℕ :=
  boundary p w n (k + 1) - 1

/-- First unequal symbol at or after `b`. Only used on blocks with a proved
mismatch at the last position. -/
@[expose] noncomputable def firstDiff (u : ℕ → A) (s b : ℕ) : ℕ :=
  sInf {i | b ≤ i ∧ u (s + i) ≠ u i}

theorem boundary_step (p : List A) (w : ℕ → Pair A) (n k : ℕ) :
    boundary p w n (k + 1) = boundary p w n k + width p (n + 1) (w k).1 := by
  simp only [boundary, initial_succ, extent_append, extent_cons, extent_nil, add_zero]

theorem boundary_zero (p : List A) (w : ℕ → Pair A) (n : ℕ) : boundary p w n 0 = 0 := by
  rw [boundary, initial_zero, extent_nil]

variable {p : List A} {w : ℕ → Pair A} {u : ℕ → A} {a : A} {tail : List A} {N : ℕ}

theorem boundary_strict (h : ∀ i, IsIrreducibleBalancedPair (w i)) (p : List A) (n : ℕ) :
    StrictMono (boundary p w n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [boundary_step]
  exact Nat.lt_add_of_pos_right (width_pos _ _ (h k).1.1)

theorem block_exists (h : ∀ i, IsIrreducibleBalancedPair (w i)) (p : List A) (n i : ℕ) :
    ∃ k, boundary p w n k ≤ i ∧ i < boundary p w n (k + 1) := by
  have hex : ∃ j, i < boundary p w n j := ⟨i + 1, (boundary_strict h p n).id_le (i + 1)⟩
  have hj := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := by
    intro he
    rw [he, boundary_zero] at hj
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hk] at hj
  exact ⟨k, Nat.le_of_not_lt (Nat.find_min hex (by omega : k < Nat.find hex)), hj⟩

theorem extent_snd (p : List A) (n : ℕ) {l : List (Pair A)} (h : ∀ q ∈ l, IsBalancedPair q) :
    width p n (l.flatMap Prod.snd) = extent p n l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.flatMap_cons, width_append, extent_cons,
      width_eq_of_balanced (h q (List.mem_cons_self ..)) p n, ih (fun b hb ↦
        h b (List.mem_cons_of_mem q hb))]

/-- The two rows really occur at the aligned positions in the original word. -/
structure Aligned (a : A) (tail : List A) (N : ℕ) (u : ℕ → A) (w : ℕ → Pair A) : Prop where
  irr : ∀ k, IsIrreducibleBalancedPair (w k)
  top : ∀ n k, OccursAt u (boundary (a :: tail) w n k)
    ((morphism (a :: tail))^[n + 1] (w k).1)
  bot : ∀ n k, OccursAt u (boundary (a :: tail) w n k + displacement a tail N n)
    ((morphism (a :: tail))^[n + 1] (w k).2)

theorem Packed.aligned [Fintype A] (hw : Packed a tail N u w)
    (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    (hu : IsLimitWord (a :: tail) a u) (h : ∀ k, IsIrreducibleBalancedPair (w k)) :
    Aligned a tail N u w := by
  have rows (n k : ℕ) := hw.rows hcard hcov hu (k + 1) (n + 1)
  refine ⟨h, ?_, ?_⟩
  · intro n k
    have ht := (rows n k).1
    rw [initial_succ, List.flatMap_append, List.flatMap_singleton, iterate_append] at ht
    exact ht.occurs
  · intro n k
    have hb := (rows n k).2
    rw [initial_succ, List.flatMap_append, List.flatMap_singleton, iterate_append,
      ← List.append_assoc] at hb
    have hbal (q) (hq : q ∈ initial w k) : IsBalancedPair q := by
      obtain ⟨j, _, rfl⟩ := initial_occurs (initial_prefix w k) hq
      exact (h j).1
    have ho := hb.occurs
    rw [List.length_append, Nat.add_comm] at ho
    rw [boundary, ← extent_snd _ _ hbal]
    exact ho

omit [DecidableEq A] in
private theorem last_occurs {b : A} {v : List A} {i : ℕ} (h : OccursAt u i (v ++ [b])) :
    u (i + v.length) = b := by
  rw [h v.length (by simp), List.getElem_append_right le_rfl]
  simp

private theorem expanded_ends (p : List A) (n : ℕ) (v : List A) (b : A) :
    ∃ x, (morphism p)^[n] (v ++ [b]) = x ++ [b] := by
  obtain ⟨r, hr⟩ := morphism_ends (repeatPeriod p n) b
  refine ⟨(morphism p)^[n] v ++ r, ?_⟩
  rw [iterate_append, ← morphism_repeatPeriod p n [b], hr, List.append_assoc]

theorem mismatch_ends {q : Pair A} (hq : IsMismatch q) (p : List A) (n : ℕ) :
    ∃ (x y : List A) (b c : A), b ≠ c ∧ (morphism p)^[n] q.1 = x ++ [b] ∧
      (morphism p)^[n] q.2 = y ++ [c] := by
  obtain ⟨v, b, hv⟩ := (List.eq_nil_or_concat q.1).resolve_left hq.1.1.1
  obtain ⟨w, c, hw⟩ := (List.eq_nil_or_concat q.2).resolve_left hq.1.1.2.1
  rw [List.concat_eq_append] at hv hw
  have hne : b ≠ c := by
    rintro rfl
    have hlen := hq.two_le_length
    have he := hq.1.1.length_eq
    rw [hv, List.length_append, List.length_singleton] at hlen he
    rw [hw, List.length_append, List.length_singleton] at he
    have hbal : IsBalancedPair (v, w) := by
      have hvpos : 0 < v.length := by omega
      have hwpos : 0 < w.length := by omega
      refine ⟨List.ne_nil_of_length_pos hvpos, List.ne_nil_of_length_pos hwpos, ?_⟩
      intro i
      have hi := hq.1.1.2.2 i
      rw [hv, hw, List.count_append, List.count_append] at hi
      exact Nat.add_right_cancel hi
    exact hq.1.2 (v, w) ([b], [b]) hbal (IsCoincidence.isBalancedPair ⟨b, rfl⟩)
      (Prod.ext hv.symm hw.symm)
  obtain ⟨x, hx⟩ := expanded_ends p n v b
  obtain ⟨y, hy⟩ := expanded_ends p n w c
  exact ⟨x, y, b, c, hne, by rwa [hv], by rwa [hw]⟩

theorem Aligned.last_ne (h : Aligned a tail N u w) (n : ℕ) {k : ℕ} (hk : IsMismatch (w k)) :
    u (displacement a tail N n + lastPos (a :: tail) w n k) ≠
      u (lastPos (a :: tail) w n k) := by
  obtain ⟨x, y, b, c, hne, hx, hy⟩ := mismatch_ends hk (a :: tail) (n + 1)
  have ht := h.top n k
  have hb := h.bot n k
  have hl := width_eq_of_balanced hk.1.1 (a :: tail) (n + 1)
  unfold width at hl
  simp only [hx, hy, List.length_append, List.length_singleton] at hl
  rw [hx] at ht
  rw [hy] at hb
  have hlast : lastPos (a :: tail) w n k = boundary (a :: tail) w n k + x.length := by
    rw [lastPos, boundary_step, width, hx, List.length_append, List.length_singleton]
    omega
  rw [hlast, last_occurs ht, show displacement a tail N n +
      (boundary (a :: tail) w n k + x.length) =
        boundary (a :: tail) w n k + displacement a tail N n + y.length by omega,
    last_occurs hb]
  exact hne.symm

private theorem common_begin {v : List A} (hv : v ≠ []) (a : A) (tail : List A) (n : ℕ) :
    (morphism (a :: tail))^[n] [a] <+: (morphism (a :: tail))^[n + 1] v := by
  obtain ⟨r, hr⟩ := morphism_begins a tail (List.length_pos_of_ne_nil hv)
  refine ⟨(morphism (a :: tail))^[n] r, ?_⟩
  rw [← iterate_append, Function.iterate_succ_apply, hr]
  rfl

theorem Aligned.common (h : Aligned a tail N u w) (n k i : ℕ)
    (hi : i < width (a :: tail) n [a]) :
    u (displacement a tail N n + (boundary (a :: tail) w n k + i)) =
      u (boundary (a :: tail) w n k + i) := by
  have ht := common_begin (h.irr k).1.1 a tail n
  have hb := common_begin (h.irr k).1.2.1 a tail n
  rw [show displacement a tail N n + (boundary (a :: tail) w n k + i) =
      boundary (a :: tail) w n k + displacement a tail N n + i by omega,
    h.top n k i (hi.trans_le ht.length_le), h.bot n k i (hi.trans_le hb.length_le)]
  exact (hb.getElem hi).symm.trans (ht.getElem hi)

theorem Aligned.first_bounds (h : Aligned a tail N u w) (n : ℕ) {k : ℕ}
    (hk : IsMismatch (w k)) :
    let s := displacement a tail N n
    let b := boundary (a :: tail) w n k
    b + width (a :: tail) n [a] ≤ firstDiff u s b ∧
      firstDiff u s b ≤ lastPos (a :: tail) w n k ∧
        u (s + firstDiff u s b) ≠ u (firstDiff u s b) := by
  let s := displacement a tail N n
  let b := boundary (a :: tail) w n k
  let D := {i | b ≤ i ∧ u (s + i) ≠ u i}
  have he : lastPos (a :: tail) w n k ∈ D := by
    refine ⟨?_, h.last_ne n hk⟩
    have hlt : boundary (a :: tail) w n k < boundary (a :: tail) w n (k + 1) :=
      (boundary_strict h.irr (a :: tail) n) (Nat.lt_succ_self k)
    unfold lastPos
    dsimp only [b]
    omega
  obtain ⟨hb, hn⟩ := Nat.sInf_mem (show D.Nonempty from ⟨_, he⟩)
  refine ⟨?_, Nat.sInf_le he, hn⟩
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hb
  change b + width (a :: tail) n [a] ≤ sInf D
  rw [hi]
  apply Nat.add_le_add_left
  by_contra! hlt
  rw [hi] at hn
  exact hn (h.common n k i hlt)

theorem Aligned.cover_block (h : Aligned a tail N u w) {n i : ℕ}
    (hne : u (displacement a tail N n + i) ≠ u i) :
    ∃ k, (w k).1.length ≠ 1 ∧
      firstDiff u (displacement a tail N n) (boundary (a :: tail) w n k) ≤ i ∧
      i ≤ lastPos (a :: tail) w n k := by
  obtain ⟨k, hlo, hhi⟩ := block_exists h.irr (a :: tail) n i
  refine ⟨k, ?_, Nat.sInf_le (show i ∈ {j | boundary (a :: tail) w n k ≤ j ∧
    u (displacement a tail N n + j) ≠ u j} from ⟨hlo, hne⟩), by unfold lastPos; omega⟩
  intro hlen
  obtain ⟨b, hb⟩ := isCoincidence_iff_isBalancedPair_length_one.mpr ⟨(h.irr k).1, hlen⟩
  have ht := h.top n k
  have hl := h.bot n k
  rw [hb] at ht hl
  rw [boundary_step, hb] at hhi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hlo
  have hj := Nat.lt_of_add_lt_add_left hhi
  apply hne
  rw [show displacement a tail N n + (boundary (a :: tail) w n k + j) =
      boundary (a :: tail) w n k + displacement a tail N n + j by omega,
    hl j hj, ht j hj]

end

end Papers.periodic_ar_algebraic_transcendence.Sparse
