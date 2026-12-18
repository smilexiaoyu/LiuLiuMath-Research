import Lean.Elab.Tactic.Omega

/-! The two choices of starting letter correspond to complementary primitives.
A Boolean letter is false for 1 and true for 2. -/
namespace SmoothWords

abbrev Word := List Bool

def twos : Word → Nat
  | [] => 0
  | false :: w => twos w
  | true :: w => twos w + 1

def expand (start : Bool) : Word → Word
  | [] => []
  | false :: w => start :: expand (!start) w
  | true :: w => start :: start :: expand (!start) w

def prim (start : Bool) (w : Word) : Word :=
  expand start (false :: (w ++ [false]))

theorem twos_append_false (w : Word) : twos (w ++ [false]) = twos w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [twos, ih]

theorem expand_length (b : Bool) (w : Word) :
    (expand b w).length = w.length + twos w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih => cases a <;> simp [expand, twos, ih] <;> omega

theorem prim_length (b : Bool) (w : Word) :
    (prim b w).length = w.length + twos w + 2 := by
  simp [prim, expand_length, twos, twos_append_false]
  omega

theorem expand_complement (b : Bool) (w : Word) :
    (expand b w).map Bool.not = expand (!b) w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih => cases a <;> simp [expand, ih]

theorem prim_complement (b : Bool) (w : Word) :
    (prim b w).map Bool.not = prim (!b) w :=
  expand_complement b _

theorem twos_complement (w : Word) :
    twos (w.map Bool.not) + twos w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [twos] <;> omega

def bias (w : Word) : Int := 2 * (twos w : Int) - (w.length : Int)
def size (w : Word) : Int := (w.length : Int) + 4

theorem bias_complement (w : Word) : bias (w.map Bool.not) = -bias w := by
  have h := twos_complement w
  simp [bias]
  omega

theorem signed_growth (b : Bool) (w : Word) :
    2 * size (prim b w) = 3 * size w + bias w := by
  simp [size, bias, prim_length]
  omega

theorem sibling_size (w : Word) : size (prim true w) = size (prim false w) := by
  simp [size, prim_length]

theorem sibling_bias (w : Word) : bias (prim true w) = - bias (prim false w) := by
  simpa only [prim_complement, Bool.not_false] using bias_complement (prim false w)

theorem grandchild_pair (b : Bool) (w : Word) :
    (2 * size (prim b (prim false w)), 2 * size (prim b (prim true w))) =
    (3 * size (prim false w) + bias (prim false w),
     3 * size (prim false w) - bias (prim false w)) := by
  simp only [signed_growth, sibling_size, sibling_bias, Prod.mk.injEq, true_and, eq_self]
  omega

def level : Nat → List Word
  | 0 => [[]]
  | h+1 => (level h).flatMap fun w => [prim false w, prim true w]

private theorem double_length (xs : List Word) :
    (xs.flatMap fun w => [prim false w, prim true w]).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]; omega

theorem number_of_addresses (h : Nat) : (level h).length = 2^h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [level,double_length,ih,Nat.pow_succ]; omega

theorem ch_arithmetic :
    46341*18750^2*10^10*375 < 163*152*20000*((18750:Nat)-1)^4 := by decide

theorem rao_arithmetic :
    46341*18800^2*10^10*375 < 162*152*20000*((18800:Nat)-1)^4 := by decide

#print axioms prim_length
#print axioms grandchild_pair
#print axioms number_of_addresses
#print axioms ch_arithmetic
#print axioms rao_arithmetic

end SmoothWords

