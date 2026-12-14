import LiuLiuMath.CRC.Realization
import LiuLiuMath.CRC.Rank
import LiuLiuMath.CRC.Norm

/-!
# Finite patches

A row is a start in the length lattice and a word. Its support is
contained in the half-open interval computed from its successive lengths.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
variable {L T A : Type*} [AddCommGroup L] [AddAction L T] {c : ℕ}

structure Tiles (L T A : Type*) [AddCommGroup L] [AddAction L T] where
  D : Axis L T
  B : L →+ L
  ρ : ℝ
  positive : 0 < ρ
  scale : ∀ v, D.len (B v) = ρ * D.len v
  down : T → T
  cov : ∀ (v : L) t, down (B v +ᵥ t) = v +ᵥ down t
  reduce : ∀ t, ρ * D.time (down t) = D.time t
  ℓ : A → L
  gen : AddSubgroup.closure (Set.range ℓ) = ⊤
  pos : ∀ i, 0 < D.len (ℓ i)
  σ : A → List A
  lengths : ∀ i, total ℓ (σ i) = B (ℓ i)
  label : A → T → ℤ
  support : ∀ i t, D.time t < 0 ∨ D.len (ℓ i) ≤ D.time t → label i t = 0
  refineTile : ∀ i, label i ∘ down = (word ℓ (tile ℓ label) (σ i)).2

abbrev Patch (L A : Type*) (c : ℕ) := Fin c → L × List A

def slide (u : L) (P : Patch L A c) : Patch L A c :=
  fun i => (u + (P i).1, (P i).2)

namespace Tiles
variable (S : Tiles L T A)

abbrev edge := tile S.ℓ S.label
abbrev E := Submodule.span (Laurent L) (Set.range S.edge)
abbrev F := inflate S.B S.down
def row (x : L) (w : List A) : Chain L T := X x • word S.ℓ S.edge w

def expand (P : Patch L A c) : Patch L A c :=
  fun i => (S.B (P i).1, (P i).2.flatMap S.σ)

lemma inj : Function.Injective S.B := by
  intro v w h
  have he := congrArg S.D.len h
  rw [S.scale,S.scale] at he
  exact S.D.faithful (mul_left_cancel₀ S.positive.ne' he)

lemma row_mem (x : L) (w : List A) : S.row x w ∈ S.E :=
  S.E.smul_mem _ (word_mem S.ℓ S.edge (fun i => Submodule.subset_span (Set.mem_range_self i)) w)

lemma row_cons (x : L) (a : A) (w : List A) :
    S.row x (a::w) = X x • S.edge a + S.row (x + S.ℓ a) w := by
  rw [row,word,smul_add, ← mul_smul, ← X_add, row]

lemma row_append (x : L) (u w : List A) :
    S.row x (u ++ w) = S.row x u + S.row (x + total S.ℓ u) w := by
  induction u generalizing x with
  | nil => simp [row,word,total]
  | cons i u ih => rw [List.cons_append, S.row_cons, ih, S.row_cons x i u, total, add_assoc, add_assoc]

lemma row_boundary (x : L) (w : List A) :
    (S.row x w).1 = X x - X (x + total S.ℓ w) := by
  change X x * (word S.ℓ (tile S.ℓ S.label) w).1 = _
  rw [word_boundary, X_add, mul_sub, mul_one]

lemma row_support (x : L) (w : List A) (t : T)
    (h : S.D.time t < S.D.len x ∨ S.D.len (x + total S.ℓ w) ≤ S.D.time t) :
    (S.row x w).2 t = 0 := by
  induction w generalizing x with
  | nil => simp [row,word]
  | cons i w ih =>
    have h₀ (w : List A) : 0 ≤ S.D.len (total S.ℓ w) := by
      induction w with
      | nil => simp [total]
      | cons a w hw => rw [total,map_add]; exact add_nonneg (S.pos a).le hw
    rw [total,map_add,map_add] at h
    have hl := S.pos i
    have e : (X x • S.edge i).2 t = 0 := by
      change (X x • S.label i) t = 0
      rw [X_act]
      apply S.support
      rw [S.D.move,map_neg]
      rcases h with h | h
      · left; linarith
      · right; linarith [h₀ w]
    have r : (S.row (x + S.ℓ i) w).2 t = 0 := by
      apply ih
      simp only [map_add]
      rcases h with h | h
      · left; linarith
      · right; linarith
    rw [S.row_cons,Prod.snd_add,Pi.add_apply,e,r,zero_add]

lemma grow_edge (i : A) : S.F (S.edge i) = word S.ℓ S.edge (S.σ i) := by
  refine Prod.ext ?_ (S.refineTile i)
  change push S.B (1-X (S.ℓ i)) = (word S.ℓ (tile S.ℓ S.label) (S.σ i)).1
  rw [map_sub, map_one, push_X, word_boundary, S.lengths]

lemma grow_row (x : L) (w : List A) :
    S.F (S.row x w) = S.row (S.B x) (w.flatMap S.σ) := by
  induction w generalizing x with
  | nil => simp [row,word]
  | cons a w ih =>
    rw [S.row_cons, map_add, ih, List.flatMap_cons, S.row_append, S.lengths, map_add,
      F, inflate_smul _ _ S.cov, push_X]
    change X (S.B x) • S.F (S.edge a) + _ = _
    rw [S.grow_edge]
    rfl

end Tiles
end LiuLiuMath.CRC
