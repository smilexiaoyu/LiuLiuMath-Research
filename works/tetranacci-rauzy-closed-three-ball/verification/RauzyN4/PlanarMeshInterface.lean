import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
An edge path between two gates of a polygonally tiled disk. The input is
finite oriented face incidence. In the application, mark with 1 precisely
the faces touching the bottom boundary arc, and with 0 all other faces.
Only edges with differently marked incident faces occur in the output.
-/

namespace RauzyN4.PlanarMesh

open scoped BigOperators

/-- The bottom rim traverses the first summand in order. The other boundary
darts are fixed by `mate`; the two occurrences of an internal edge are
exchanged. The next dart of each oriented face starts at the current head. -/
structure DiskDarts (V F J : Type*) (n : ℕ) where
  tail : Fin n ⊕ J → V
  head : Fin n ⊕ J → V
  face : Fin n ⊕ J → F
  turn : Equiv.Perm (Fin n ⊕ J)
  turn_tail : ∀ d, tail (turn d) = head d
  turn_face : ∀ d, face (turn d) = face d
  mate : Equiv.Perm J
  opposite : ∀ j, mate j ≠ j →
    tail (.inr (mate j)) = head (.inr j) ∧ head (.inr (mate j)) = tail (.inr j)
  rim : Fin (n + 1) → V
  bottom_tail : ∀ i : Fin n, tail (.inl i) = rim i.castSucc
  bottom_head : ∀ i : Fin n, head (.inl i) = rim i.succ

/-- The graph uses precisely the nonloop edges across a change of mark. -/
def DiskDarts.interface {V F J : Type*} {n : ℕ} (D : DiskDarts V F J n)
    (mark : F → ℤ) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => ∃ j : J, D.mate j ≠ j ∧
    mark (D.face (.inr j)) ≠ mark (D.face (.inr (D.mate j))) ∧
    D.tail (.inr j) = x ∧ D.head (.inr j) = y

private theorem sum_steps {n : ℕ} (v : Fin (n + 1) → ℤ) :
    (∑ i : Fin n, (v i.succ - v i.castSucc)) = v (Fin.last n) - v 0 := by
  have first := Fin.sum_univ_succ v
  have last := Fin.sum_univ_castSucc v
  rw [Finset.sum_sub_distrib]
  omega

private theorem path_meeting_gates_only_at_ends {V : Type*} {G : SimpleGraph V}
    {L R : Set V} (h : ∃ a ∈ L, ∃ b ∈ R, G.Reachable a b) :
    ∃ a ∈ L, ∃ b ∈ R, ∃ p : G.Walk a b, p.IsPath ∧
      (∀ x ∈ p.support, x ∈ L → x = a) ∧ (∀ x ∈ p.support, x ∈ R → x = b) := by
  classical
  let occurs (k : ℕ) : Prop :=
    ∃ a ∈ L, ∃ b ∈ R, ∃ p : G.Walk a b, p.IsPath ∧ p.length = k
  have hex : ∃ k, occurs k := by
    obtain ⟨a, ha, b, hb, hr⟩ := h
    obtain ⟨p, hp⟩ := hr.exists_isPath
    exact ⟨p.length, a, ha, b, hb, p, hp, rfl⟩
  obtain ⟨a, ha, b, hb, p, hp, hlen⟩ := Nat.find_spec hex
  have split_len {x : V} (hx : x ∈ p.support) :
      (p.takeUntil x hx).length + (p.dropUntil x hx).length = p.length := by
    rw [← SimpleGraph.Walk.length_append, p.take_spec hx]
  refine ⟨a, ha, b, hb, p, hp, ?_, ?_⟩
  · intro x hx hL
    have hmin : Nat.find hex ≤ (p.dropUntil x hx).length :=
      Nat.find_min' hex ⟨x, hL, b, hb, _, hp.dropUntil hx, rfl⟩
    have hl := split_len hx
    have hzero : (p.takeUntil x hx).length = 0 := by omega
    exact (SimpleGraph.Walk.eq_of_length_eq_zero hzero).symm
  · intro x hx hR
    have hmin : Nat.find hex ≤ (p.takeUntil x hx).length :=
      Nat.find_min' hex ⟨a, ha, x, hR, _, hp.takeUntil hx, rfl⟩
    have hl := split_len hx
    have hzero : (p.dropUntil x hx).length = 0 := by omega
    exact SimpleGraph.Walk.eq_of_length_eq_zero hzero

/-- A gate-to-gate simple path in actual interface edges. The bottom darts
all have mark one. Any other unpaired dart is unmarked or lies wholly in
one gate. These are tests on individual darts, with no path input. -/
theorem exists_interface_crossing {V F J : Type*} [Fintype J] {n : ℕ}
    (D : DiskDarts V F J n) (mark : F → ℤ) (L R : Set V)
    (hstart : D.rim 0 ∈ L) (hend : D.rim (Fin.last n) ∈ R)
    (hbottom : ∀ i : Fin n, mark (D.face (.inl i)) = 1)
    (hboundary : ∀ j, D.mate j = j →
      mark (D.face (.inr j)) = 0 ∨
      (D.tail (.inr j) ∈ L ∧ D.head (.inr j) ∈ L) ∨
      (D.tail (.inr j) ∈ R ∧ D.head (.inr j) ∈ R)) :
    ∃ a ∈ L, ∃ b ∈ R, ∃ p : (D.interface mark).Walk a b, p.IsPath ∧
      (∀ x ∈ p.support, x ∈ L → x = a) ∧ (∀ x ∈ p.support, x ∈ R → x = b) := by
  classical
  apply path_meeting_gates_only_at_ends
  by_contra hnone
  let seen (x : V) : Prop := ∃ a ∈ L, (D.interface mark).Reachable a x
  let pot (x : V) : ℤ := if seen x then 1 else 0
  have left_one (x : V) (hx : x ∈ L) : pot x = 1 := by
    have h : seen x := ⟨x, hx, SimpleGraph.Reachable.refl _⟩
    simp [pot, h]
  have right_zero (x : V) (hx : x ∈ R) : pot x = 0 := by
    have h : ¬ seen x := by
      rintro ⟨a, ha, hr⟩
      exact hnone ⟨a, ha, x, hx, hr⟩
    simp [pot, h]
  have adj_eq {x y : V} (hxy : (D.interface mark).Adj x y) : pot x = pot y := by
    have hiff : seen x ↔ seen y := by
      constructor
      · rintro ⟨a, ha, h⟩
        exact ⟨a, ha, h.trans hxy.reachable⟩
      · rintro ⟨a, ha, h⟩
        exact ⟨a, ha, h.trans hxy.reachable.symm⟩
    by_cases hx : seen x
    · simp [pot, hx, hiff.mp hx]
    · have hy : ¬ seen y := fun h => hx (hiff.mpr h)
      simp [pot, hx, hy]
  let flux (d : Fin n ⊕ J) : ℤ :=
    mark (D.face d) * (pot (D.head d) - pot (D.tail d))
  have closed : (∑ d, flux d) = 0 := by
    have permuted := Fintype.sum_equiv D.turn
      (fun d => mark (D.face d) * pot (D.head d))
      (fun d => mark (D.face d) * pot (D.tail d))
      (fun d => by rw [D.turn_face, D.turn_tail])
    simpa only [flux, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using permuted
  have paired (j : J) : flux (.inr (D.mate j)) = -flux (.inr j) := by
    by_cases hj : D.mate j = j
    · rw [hj]
      rcases hboundary j hj with hz | ⟨ht, hh⟩ | ⟨ht, hh⟩
      · simp [flux, hz]
      · simp [flux, left_one _ ht, left_one _ hh]
      · simp [flux, right_zero _ ht, right_zero _ hh]
    · obtain ⟨ht, hh⟩ := D.opposite j hj
      by_cases same : mark (D.face (.inr j)) = mark (D.face (.inr (D.mate j)))
      · dsimp only [flux]
        rw [ht, hh, ← same]
        ring
      · have equal : pot (D.tail (.inr j)) = pot (D.head (.inr j)) := by
          by_cases e : D.tail (.inr j) = D.head (.inr j)
          · rw [e]
          · exact adj_eq ⟨e, Or.inl ⟨j, hj, same, rfl, rfl⟩⟩
        simp [flux, ht, hh, equal]
  have permuted_rest : (∑ j, flux (.inr (D.mate j))) = ∑ j, flux (.inr j) :=
    Equiv.sum_comp D.mate (fun j => flux (.inr j))
  have neg_rest : (∑ j, flux (.inr (D.mate j))) = -(∑ j, flux (.inr j)) := by
    simp only [paired, Finset.sum_neg_distrib]
  have rest_zero : (∑ j, flux (.inr j)) = 0 := by omega
  have bottom_sum : (∑ i : Fin n, flux (.inl i)) = -1 := by
    calc
      _ = ∑ i : Fin n, (pot (D.rim i.succ) - pot (D.rim i.castSucc)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [flux, hbottom, D.bottom_head, D.bottom_tail]
      _ = pot (D.rim (Fin.last n)) - pot (D.rim 0) := sum_steps (fun i => pot (D.rim i))
      _ = -1 := by simp [left_one _ hstart, right_zero _ hend]
  rw [Fintype.sum_sum_type, bottom_sum, rest_zero] at closed
  norm_num at closed

/-- The common-vertex certificate tested on one fine body also holds
on every subset of that body, in particular on a surface tile. -/
theorem common_support_subset {X : Type*} (vertices : X → Set X)
    {T W : Set X} (hTW : T ⊆ W) (h : ∃ v, ∀ x ∈ W, v ∈ vertices x) :
    ∃ v, ∀ x ∈ T, v ∈ vertices x := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, fun x hx => hv x (hTW hx)⟩

/-- Old subcomplexes contain the vertex support of every carrier they meet. -/
theorem misses_of_common_support {X : Type*} (vertices : X → Set X)
    {T A B : Set X} (hstar : ∃ v, ∀ x ∈ T, v ∈ vertices x)
    (hA : ∀ x ∈ A, vertices x ⊆ A) (hB : ∀ x ∈ B, vertices x ⊆ B)
    (hsep : Disjoint A B) (hit : (T ∩ A).Nonempty) : Disjoint T B := by
  obtain ⟨v, hv⟩ := hstar
  obtain ⟨x, hxT, hxA⟩ := hit
  exact Set.disjoint_left.mpr fun y hyT hyB =>
    Set.disjoint_left.mp hsep (hA x hxA (hv x hxT)) (hB y hyB (hv y hyT))

noncomputable def bottomMark {X F : Type*} (tile : F → Set X) (A : Set X) (f : F) : ℤ := by
  classical
  exact if (tile f ∩ A).Nonempty then 1 else 0

/-- Build the actual interface graph from contact with the bottom.
The simultaneous-contact prohibition follows from support, and the
path is produced by cancellation of the oriented face boundaries. -/
theorem exists_crossing_of_common_support {X V F J : Type*} [Fintype J] {n : ℕ}
    (D : DiskDarts V F J n) (place : V → X) (tile : F → Set X)
    (vertices : X → Set X) (A B : Set X) (L R : Set V)
    (hstar : ∀ f, ∃ v, ∀ x ∈ tile f, v ∈ vertices x)
    (hA : ∀ x ∈ A, vertices x ⊆ A) (hB : ∀ x ∈ B, vertices x ⊆ B)
    (hsep : Disjoint A B)
    (hinc : ∀ d, place (D.tail d) ∈ tile (D.face d))
    (hstart : D.rim 0 ∈ L) (hend : D.rim (Fin.last n) ∈ R)
    (hbottom : ∀ i : Fin n, place (D.tail (.inl i)) ∈ A)
    (hboundary : ∀ j, D.mate j = j →
      place (D.tail (.inr j)) ∈ B ∨
      (D.tail (.inr j) ∈ L ∧ D.head (.inr j) ∈ L) ∨
      (D.tail (.inr j) ∈ R ∧ D.head (.inr j) ∈ R)) :
    ∃ a ∈ L, ∃ b ∈ R, ∃ p : (D.interface (bottomMark tile A)).Walk a b, p.IsPath ∧
      (∀ x ∈ p.support, x ∈ L → x = a) ∧ (∀ x ∈ p.support, x ∈ R → x = b) := by
  classical
  apply exists_interface_crossing D (bottomMark tile A) L R hstart hend
  · intro i
    have hit : (tile (D.face (.inl i)) ∩ A).Nonempty :=
      ⟨_, hinc (.inl i), hbottom i⟩
    simp [bottomMark, hit]
  · intro j hj
    rcases hboundary j hj with htop | hgate
    · left
      have miss : ¬ (tile (D.face (.inr j)) ∩ A).Nonempty := by
        intro hit
        have dis := misses_of_common_support vertices (hstar (D.face (.inr j))) hA hB hsep hit
        exact Set.disjoint_left.mp dis (hinc (.inr j)) htop
      simp [bottomMark, miss]
    · exact Or.inr hgate

end RauzyN4.PlanarMesh
