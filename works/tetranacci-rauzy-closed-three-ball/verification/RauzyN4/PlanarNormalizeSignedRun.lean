import RauzyN4.PlanarConsistentBoundaryRun
import Mathlib.Data.Fin.Rev

/-! Normalize the signed actual boundary run without changing its face
or edge census. All darts are transported by one explicit equivalence;
the requested traversal may start at either end of the parameter interval. -/
noncomputable section
namespace RauzyN4.PlanarNormalizeSignedRun
open PlanarMesh PlanarOriginalBoundaryBalance PlanarConsistentBoundaryRun
set_option autoImplicit false

variable {V F I X : Type} (w : PolygonWords V F I)

def orientedWords : Bool → PolygonWords V F I
  | false => w
  | true => reversed w

def orientDart (reverse : Bool) :
    WordDart w.size ≃ WordDart (orientedWords w reverse).size := by
  cases reverse
  · exact Equiv.refl _
  · exact {
      toFun := flip
      invFun := flip
      left_inv := flip_flip
      right_inv := flip_flip }

theorem oriented_size (reverse : Bool) : (orientedWords w reverse).size = w.size := by
  cases reverse <;> rfl

theorem orientDart_face (reverse : Bool) (a : WordDart w.size) :
    (orientDart w reverse a).1 = a.1 := by
  cases reverse <;> rfl

theorem oriented_edge (reverse : Bool) (a : WordDart w.size) :
    (orientedWords w reverse).edge (orientDart w reverse a) = w.edge a := by
  cases reverse
  · rfl
  · exact reversed_edge w a

theorem oriented_start (reverse : Bool) (a : WordDart w.size) :
    (orientedWords w reverse).start (orientDart w reverse a) =
      if reverse then head w a else w.start a := by
  cases reverse
  · rfl
  · exact reversed_start w a

theorem oriented_head (reverse : Bool) (a : WordDart w.size) :
    head (orientedWords w reverse) (orientDart w reverse a) =
      if reverse then w.start a else head w a := by
  cases reverse
  · rfl
  · exact reversed_head w a

theorem oriented_single_iff (reverse : Bool) (a : WordDart w.size) :
    Single (orientedWords w reverse) (orientDart w reverse a) ↔ Single w a := by
  constructor
  · intro h c hc
    apply (orientDart w reverse).injective
    apply h (orientDart w reverse c)
    simpa only [oriented_edge] using hc
  · intro h c hc
    obtain ⟨z,rfl⟩ := (orientDart w reverse).surjective c
    apply congrArg (orientDart w reverse)
    apply h z
    simpa only [oriented_edge] using hc

def order {n : ℕ} (reverse : Bool) : Equiv.Perm (Fin n) :=
  if reverse then Fin.revPerm else Equiv.refl _

theorem order_zero (n : ℕ) (reverse : Bool) :
    order reverse (0 : Fin (n+1)) = if reverse then Fin.last n else 0 := by
  cases reverse <;> simp [order]

theorem order_last (n : ℕ) (reverse : Bool) :
    order reverse (Fin.last n) = if reverse then 0 else Fin.last n := by
  cases reverse <;> simp [order]

def flipNeeded (back reverse : Bool) : Bool := if reverse then !back else back

def normalizedWords (back reverse : Bool) : PolygonWords V F I :=
  orientedWords w (flipNeeded back reverse)

def normalizedDarts {n : ℕ} (back reverse : Bool) (d : Fin n → WordDart w.size) :
    Fin n → WordDart (normalizedWords w back reverse).size :=
  fun i => orientDart w (flipNeeded back reverse) (d (order reverse i))

theorem normalized_edge {n : ℕ} (back reverse : Bool) (d : Fin n → WordDart w.size)
    (i : Fin n) :
    (normalizedWords w back reverse).edge (normalizedDarts w back reverse d i) =
      w.edge (d (order reverse i)) :=
  oriented_edge w (flipNeeded back reverse) _

theorem normalized_injective {n : ℕ} (back reverse : Bool) (d : Fin n → WordDart w.size)
    (hd : Function.Injective d) : Function.Injective (normalizedDarts w back reverse d) :=
  (orientDart w (flipNeeded back reverse)).injective.comp (hd.comp (order reverse).injective)

theorem normalized_single {n : ℕ} (back reverse : Bool) (d : Fin n → WordDart w.size)
    (hs : ∀ i, Single w (d i)) :
    ∀ i, Single (normalizedWords w back reverse) (normalizedDarts w back reverse d i) :=
  fun i => (oriented_single_iff w (flipNeeded back reverse) _).mpr (hs (order reverse i))

def Direction {n : ℕ} (p : V → X) (v : Fin (n+1) → X)
    (d : Fin n → WordDart w.size) (back : Bool) : Prop :=
  if back then
    ∀ i, p (w.start (d i)) = v i.succ ∧ p (head w (d i)) = v i.castSucc
  else
    ∀ i, p (w.start (d i)) = v i.castSucc ∧ p (head w (d i)) = v i.succ

theorem normalized_direction {n : ℕ} (p : V → X) (v : Fin (n+1) → X)
    (d : Fin n → WordDart w.size) (back reverse : Bool) (h : Direction w p v d back) :
    ∀ i, p ((normalizedWords w back reverse).start (normalizedDarts w back reverse d i)) =
        v (order reverse i.castSucc) ∧
      p (head (normalizedWords w back reverse) (normalizedDarts w back reverse d i)) =
        v (order reverse i.succ) := by
  cases back <;> cases reverse
  · exact h
  · intro i
    have hi := h (Fin.rev i)
    change p ((reversed w).start (flip (d (Fin.rev i)))) = v (Fin.rev i.castSucc) ∧
      p (head (reversed w) (flip (d (Fin.rev i)))) = v (Fin.rev i.succ)
    rw [reversed_start,reversed_head,Fin.rev_castSucc,Fin.rev_succ]
    exact ⟨hi.2,hi.1⟩
  · intro i
    change p ((reversed w).start (flip (d i))) = v i.castSucc ∧
      p (head (reversed w) (flip (d i))) = v i.succ
    rw [reversed_start,reversed_head]
    exact ⟨(h i).2,(h i).1⟩
  · intro i
    change p (w.start (d (Fin.rev i))) = v (Fin.rev i.castSucc) ∧
      p (head w (d (Fin.rev i))) = v (Fin.rev i.succ)
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact h (Fin.rev i)

/-- Choose the word orientation from the proved uniform sign and the
requested traversal. Exact row/census transport is given by the last
conjunct and the full-dart orientDart equivalence above. -/
theorem normalize_signed_run {n : ℕ} (p : V → X) (v : Fin (n+1) → X)
    (d : Fin n → WordDart w.size) (hd : Function.Injective d)
    (hs : ∀ i, Single w (d i))
    (direction :
      (∀ i, p (w.start (d i)) = v i.castSucc ∧ p (head w (d i)) = v i.succ) ∨
      (∀ i, p (w.start (d i)) = v i.succ ∧ p (head w (d i)) = v i.castSucc))
    (reverse : Bool) :
    ∃ back : Bool, Function.Injective (normalizedDarts w back reverse d) ∧
      (∀ i, Single (normalizedWords w back reverse) (normalizedDarts w back reverse d i)) ∧
      (∀ i, p ((normalizedWords w back reverse).start (normalizedDarts w back reverse d i)) =
          v (order reverse i.castSucc) ∧
        p (head (normalizedWords w back reverse) (normalizedDarts w back reverse d i)) =
          v (order reverse i.succ)) ∧
      ∀ i, (normalizedWords w back reverse).edge (normalizedDarts w back reverse d i) =
        w.edge (d (order reverse i)) := by
  rcases direction with hf | hb
  · exact ⟨false,normalized_injective w false reverse d hd,normalized_single w false reverse d hs,
      normalized_direction w p v d false reverse hf,normalized_edge w false reverse d⟩
  · exact ⟨true,normalized_injective w true reverse d hd,normalized_single w true reverse d hs,
      normalized_direction w p v d true reverse hb,normalized_edge w true reverse d⟩

end RauzyN4.PlanarNormalizeSignedRun
