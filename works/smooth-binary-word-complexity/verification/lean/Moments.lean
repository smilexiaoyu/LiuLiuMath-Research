import Transfer

namespace SmoothWords

theorem primitive_children_distinct (w : Word) : prim false w ≠ prim true w := by
  simp [prim,expand]

theorem prim_injective (b : Bool) : ∀ {w v : Word}, prim b w = prim b v → w = v := by
  intro w v h
  have h' := congrArg derivative h
  simpa only [derivative_prim, Option.some.injEq] using h'

theorem diff_start {w v : Word} : prim false w ≠ prim true v := by
  simp [prim,expand]

def fourGrowth (w : Word) : List Int :=
  let a := 3 * size (prim false w)
  let z := bias (prim false w)
  [a+z,a+z,a-z,a-z]

/-- A deterministic equality of multisets (in fact lists), before expectations,
valid for every grandparent and every depth; there is no independence assumption. -/
theorem growth_two_levels_list (xs : List Word) :
    (((xs.flatMap (fun w => [prim false w, prim true w])).flatMap
      (fun w => [prim false w, prim true w])).map (fun w => 2 * size w))
       = xs.flatMap fourGrowth := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, ih]
    simp only [fourGrowth, signed_growth, sibling_bias, sibling_size, Int.sub_eq_add_neg, List.cons_append, List.nil_append]

theorem growth_two_levels (h : Nat) :
    ((level (h+2)).map (fun w => 2 * size w)) = (level h).flatMap fourGrowth :=
  growth_two_levels_list (level h)

#print axioms prim_injective
#print axioms growth_two_levels
end SmoothWords
