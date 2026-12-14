/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Sparse.Lengths

/-!
# The actual infinite sequence of irreducible ancestors

Finite prefixes of the input are expanded by the tail, coded by the
one-letter return pairs, and lifted to depth N. Their nested union has the
required upper and lower projections. Every input letter supplies an
entire copy of each nontrivial lifted seed.
-/

namespace Papers.periodic_ar_algebraic_transcendence.Sparse

public section

open SymbolicDynamics.Substitution

open InfiniteWord

variable {A B : Type*}

/-- The initial segment of a one-sided stream. -/
@[expose] def initial (u : ℕ → A) (k : ℕ) := infSlice u 0 k

theorem initial_length (u : ℕ → A) (k : ℕ) : (initial u k).length = k :=
  length_infSlice _ _ _

theorem initial_zero (u : ℕ → A) : initial u 0 = [] := infSlice_zero _ _

theorem initial_succ (u : ℕ → A) (k : ℕ) :
    initial u (k + 1) = initial u k ++ [u k] := by
  rw [initial, infSlice_add, zero_add, infSlice_one]
  rfl

theorem initial_prefix (u : ℕ → A) (k : ℕ) : WordPrefix (initial u k) u := by
  intro j hj
  simp only [initial, getElem_infSlice, zero_add]

theorem nested_prefix {v w : List A} {u : ℕ → A} (hv : WordPrefix v u) (hw : WordPrefix w u)
    (hle : v.length ≤ w.length) : v <+: w :=
  List.prefix_iff_getElem.mpr ⟨hle, fun i hi ↦
    (hv i hi).symm.trans (hw i (hi.trans_le hle))⟩

theorem initial_mono (u : ℕ → A) {i j : ℕ} (h : i ≤ j) : initial u i <+: initial u j :=
  nested_prefix (initial_prefix u i) (initial_prefix u j) (by simpa only [initial_length])

theorem initial_occurs {u : ℕ → A} {v : List A} (hv : WordPrefix v u) {q : A} (hq : q ∈ v) :
    ∃ i < v.length, u i = q := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hq
  exact ⟨i, hi, (hv i hi).trans he⟩

theorem initial_mem (u : ℕ → A) {i j : ℕ} (h : i < j) : u i ∈ initial u j := by
  have hi : i < (initial u j).length := by rwa [initial_length]
  rw [(initial_prefix u j) i hi]
  exact List.getElem_mem hi

theorem exists_stream (v : ℕ → List A) (hv : ∀ i, v i <+: v (i + 1))
    (hg : StrictMono fun i ↦ (v i).length) : ∃ w : ℕ → A, ∀ i, WordPrefix (v i) w := by
  have hm {i j : ℕ} (h : i ≤ j) : v i <+: v j := by
    induction j, h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ j _ ih => exact ih.trans (hv j)
  have hi (i : ℕ) : i < (v (i + 1)).length := hg.id_le (i + 1)
  refine ⟨fun i ↦ (v (i + 1))[i]'(hi i), ?_⟩
  intro j i hij
  exact ((hm (Nat.le_max_left (i + 1) j)).getElem (hi i)).trans
    ((hm (Nat.le_max_right (i + 1) j)).getElem hij).symm

variable [DecidableEq A]

/-- The full list of elementary return pairs carried by an input word. -/
@[expose] def seeds (a : A) (tail v : List A) : List (Pair A) :=
  (morphism tail v).map (seed a)

theorem seeds_fst (a : A) (tail v : List A) :
    (seeds a tail v).flatMap Prod.fst = morphism (a :: tail) v := by
  rw [seeds, List.flatMap_map, morphism]
  have he : (fun b ↦ (seed a b).1) = L a := by
    funext b
    by_cases h : b = a <;> simp [seed, L, h]
  rw [he]

theorem seeds_snd (a : A) (tail v : List A) :
    (seeds a tail v).flatMap Prod.fst ++ [a] = [a] ++ (seeds a tail v).flatMap Prod.snd := by
  unfold seeds
  induction morphism tail v with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.append_assoc, ih]
    by_cases h : b = a <;> simp [seed, h]

theorem seeds_valid (a : A) (tail v : List A) :
    ∀ q ∈ seeds a tail v, IsBalancedPair q := by
  intro q hq
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
  exact (seed_irreducible a b).1

theorem seeds_mem {a : A} {Γ : Finset (Pair A)} (hs : ∀ b, seed a b ∈ Γ) (tail v : List A) :
    ∀ q ∈ seeds a tail v, q ∈ Γ := by
  intro q hq
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
  exact hs b

variable [Fintype A]

/-- The actual list of depth-`N` ancestors supported on the input word `v`. -/
@[expose] def pack (a : A) (tail : List A) (N : ℕ) (v : List A) : List (Pair A) :=
  expand (a :: tail) N (seeds a tail v)

variable {a : A} {tail : List A} {N : ℕ} {u : ℕ → A} {w : ℕ → Pair A}

theorem pack_append (a : A) (tail : List A) (N : ℕ) (v t : List A) :
    pack a tail N (v ++ t) = pack a tail N v ++ pack a tail N t := by
  simp only [pack, seeds, morphism_append, List.map_append, expand_append]

theorem pack_fst (a : A) (tail : List A) (N : ℕ) (v : List A) :
    (pack a tail N v).flatMap Prod.fst = (morphism (a :: tail))^[N + 1] v := by
  rw [pack, expand_fst _ _ (seeds_valid a tail v), seeds_fst, Function.iterate_succ_apply]

theorem pack_extent (a : A) (tail : List A) (N n : ℕ) (v : List A) :
    extent (a :: tail) n (pack a tail N v) = width (a :: tail) (n + (N + 1)) v := by
  rw [extent, pack_fst, width_add]

theorem pack_growth (a : A) (tail : List A) (N : ℕ) (u : ℕ → A) :
    StrictMono fun k ↦ (pack a tail N (initial u k)).length := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [initial_succ, pack_append, List.length_append]
  have hn : pack a tail N [u k] ≠ [] := by
    intro he
    have h := pack_fst a tail N [u k]
    rw [he, List.flatMap_nil] at h
    exact (List.length_pos_iff.mp (iterate_length_pos (a :: tail) (N + 1)
      (w := [u k]) Nat.one_pos)) h.symm
  exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hn)

/-- The prescribed stream is the union of these nested finite images. -/
@[expose] def Packed (a : A) (tail : List A) (N : ℕ) (u : ℕ → A) (w : ℕ → Pair A) : Prop :=
  ∀ k, WordPrefix (pack a tail N (initial u k)) w

theorem exists_packed (a : A) (tail : List A) (N : ℕ) (u : ℕ → A) :
    ∃ w, Packed a tail N u w := by
  apply exists_stream _ _ (pack_growth a tail N u)
  intro k
  rw [initial_succ, pack_append]
  exact List.prefix_append _ _

theorem Packed.covers (hw : Packed a tail N u w) (k : ℕ) :
    initial w k <+: pack a tail N (initial u k) :=
  nested_prefix (initial_prefix w k) (hw k)
    (by rw [initial_length]; exact (pack_growth a tail N u).id_le k)

theorem Packed.irreducible (hw : Packed a tail N u w) {Γ : Finset (Pair A)}
    (hΓ : IsBalancedPairClosed (arSubstitution (a :: tail)) Γ) (hs : ∀ b, seed a b ∈ Γ)
    (i : ℕ) : IsIrreducibleBalancedPair (w i) := by
  have hm := (hw.covers (i + 1)).subset (initial_mem w (Nat.lt_succ_self i))
  exact hΓ.1 _ (hΓ.mem_applyWord_balancedLift_iterate N (seeds_mem hs tail _) _ hm)

theorem Packed.recurs (hw : Packed a tail N u w) (hcov : ∀ i, i ∈ a :: tail)
    {b : A} (hb : b ≠ a) {q : Pair A} (hq : q ∈ expand (a :: tail) N [seed a b]) (k : ℕ) :
    ∃ i, k < i ∧ w i = q := by
  have hb' : b ∈ tail := (List.mem_cons.mp (hcov b)).resolve_left hb
  have hmem : seed a b ∈ seeds a tail [u (k + 1)] :=
    List.mem_map_of_mem (mem_morphism_of_mem_directive hb' Nat.one_pos)
  obtain ⟨l, r, he⟩ := List.append_of_mem hmem
  have hq' : q ∈ pack a tail N [u (k + 1)] := by
    rw [pack, he, show seed a b :: r = [seed a b] ++ r from rfl,
      expand_append, expand_append]
    exact List.mem_append_right _ (List.mem_append_left _ hq)
  have hp := hw (k + 1 + 1)
  rw [initial_succ u (k + 1), pack_append] at hp
  obtain ⟨j, hj, hjq⟩ := List.mem_iff_getElem.mp hq'
  refine ⟨(pack a tail N (initial u (k + 1))).length + j, ?_, (hp.occurs j hj).trans hjq⟩
  have hle : k + 1 ≤ (pack a tail N (initial u (k + 1))).length :=
    (pack_growth a tail N u).id_le _
  omega

private theorem pack_rows (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    (hu : IsLimitWord (a :: tail) a u) (N k n : ℕ) :
    let f := morphism (a :: tail)
    let l := pack a tail N (initial u k)
    WordPrefix (f^[n] (l.flatMap Prod.fst)) u ∧
      WordPrefix (f^[n + N] [a] ++ f^[n] (l.flatMap Prod.snd)) u := by
  dsimp only
  constructor
  · rw [pack_fst, ← Function.iterate_add_apply]
    exact iterate_fixed hcard hcov hu (initial_prefix u k) _
  · have hpre := hu.fixed hcard hcov (initial_prefix u (k + 1))
    obtain ⟨v, hv⟩ := morphism_begins a tail (w := [u k]) Nat.one_pos
    rw [initial_succ, morphism_append, hv] at hpre
    have htop : WordPrefix ((seeds a tail (initial u k)).flatMap Prod.fst ++ [a]) u := by
      rw [seeds_fst]
      exact hpre.of_prefix ⟨v, List.append_assoc _ [a] _⟩
    rw [seeds_snd] at htop
    have he := iterate_fixed hcard hcov hu htop (n + N)
    rw [iterate_append, Function.iterate_add_apply (morphism _) n N
      ((seeds _ _ _).flatMap Prod.snd)] at he
    rw [pack, expand_snd _ _ (seeds_valid _ _ _)]
    exact he

/-- Exact projections onto the word and the word shifted by the expanded prefix. -/
theorem Packed.rows (hw : Packed a tail N u w) (hcard : 2 ≤ Fintype.card A)
    (hcov : ∀ i, i ∈ a :: tail) (hu : IsLimitWord (a :: tail) a u) (k n : ℕ) :
    let f := morphism (a :: tail)
    WordPrefix (f^[n] ((initial w k).flatMap Prod.fst)) u ∧
      WordPrefix (f^[n + N] [a] ++ f^[n] ((initial w k).flatMap Prod.snd)) u := by
  obtain ⟨r, hr⟩ := hw.covers k
  obtain ⟨ht, hb⟩ := pack_rows hcard hcov hu N k n
  rw [← hr, List.flatMap_append, iterate_append] at ht
  rw [← hr, List.flatMap_append, iterate_append, ← List.append_assoc] at hb
  exact ⟨ht.of_prefix (List.prefix_append _ _), hb.of_prefix (List.prefix_append _ _)⟩

end

end Papers.periodic_ar_algebraic_transcendence.Sparse
