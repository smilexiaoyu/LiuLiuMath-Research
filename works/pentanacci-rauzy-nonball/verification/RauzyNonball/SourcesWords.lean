import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

namespace RauzyNonball.Sources

/-- The least significant digit is at the head of each list. -/
abbrev Word := List Bool

def bits (s : String) : Word := s.toList.map (· == '1')

def U (n : ℕ) : Word := bits "0001111" ++ List.replicate (n-7) false ++
  bits "10010111" ++ List.replicate (n-8) false ++ bits "1110"

def Z (n : ℕ) : Word := bits "111100000" ++ List.replicate (n-7) true ++
  bits "01001010" ++ List.replicate (n-10) true ++ bits "0001"

def A (n : ℕ) : Word :=
  (bits "000011" ++ List.replicate (n-10) false ++ bits "110") ++
  (bits "000001" ++ List.replicate (n-10) false ++ bits "110")

def B (n : ℕ) : Word :=
  (bits "11001" ++ List.replicate (n-7) false ++ [true]) ++
  (bits "11000" ++ List.replicate (n-7) false ++ [true])

def joined (u a : Word) (t : ℕ) : Bool :=
  if t < u.length then u[t]! else a[(t-u.length) % a.length]!

section Polynomials
variable {R : Type*} [CommRing R]

def evalWord (t : R) : Word → R
  | [] => 0
  | b :: w => (if b then 1 else 0) + t * evalWord t w

@[simp] theorem evalWord_append (t : R) (v w : Word) :
    evalWord t (v ++ w) = evalWord t v + t ^ v.length * evalWord t w := by
  induction v with
  | nil => simp [evalWord]
  | cons b v ih => simp [evalWord, ih, pow_succ]; ring

@[simp] theorem evalWord_zeros (t : R) (k : ℕ) :
    evalWord t (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, evalWord, ih]

@[simp] theorem evalWord_ones (t : R) (k : ℕ) :
    evalWord t (List.replicate k true) = ∑ i ∈ Finset.range k, t ^ i := by
  induction k with
  | zero => simp [evalWord]
  | succ k ih => simp [List.replicate_succ, evalWord, ih, Finset.sum_range_succ', pow_succ', Finset.mul_sum]; ring

def characteristic (t : R) (n : ℕ) : R := t^n - ∑ i ∈ Finset.range n, t^i

/-- Part C, equation (6), for the displayed rows of the named witness.
The parameter `k` counts columns beyond order ten; the sums may be empty. -/
theorem marked_row_certificate (t : R) (k : ℕ) :
    let n := 10+k
    let m := ∑ i ∈ Finset.range k, t^i
    let F₀ := 1+t+t^2-t^4-t^5-t^6+t^9+t^10*m
    let F₁ := t-t^5-t^7+t^8+t^10*m
    let F₂ := t^3-1-t-t^2
    let Δ := 1+t-t^5+t^(8+k)-t^(6+k)-t^(7+k)
    let G := (2-t)*F₀+F₁
    let K := t^5*Δ-(t-1)^2*G
    (2-t)*K-(t-1)^2*F₂ = (3-8*t+5*t^2+t^3-t^4)*characteristic t n := by
  dsimp only
  have hm := geom_sum_mul t k
  simp only [characteristic, Finset.sum_range_add, pow_add, ← Finset.mul_sum]
  rw [show ∑ i ∈ Finset.range 10, t ^ i = 1+t+t^2+t^3+t^4+t^5+t^6+t^7+t^8+t^9 by
    norm_num [Finset.sum_range_succ]]
  rw [show t^k = (∑ i ∈ Finset.range k, t^i)*(t-1)+1 by linear_combination -hm]
  ring

end Polynomials

#print axioms marked_row_certificate
end RauzyNonball.Sources
