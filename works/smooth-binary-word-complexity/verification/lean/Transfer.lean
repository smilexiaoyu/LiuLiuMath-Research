import Language

namespace SmoothWords

def value : Bool → Nat | false => 1 | true => 2

def marked (b : Bool) : Word → List (Bool × Nat)
  | [] => []
  | a :: w => (b, value a) :: marked (!b) w

theorem pack_cons (a : Bool) (w : Word) : pack (a :: w) = addRun a (pack w) := rfl

theorem pack_expand (b : Bool) (w : Word) : pack (expand b w) = marked b w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [expand,pack_cons,ih,marked]
    all_goals cases w with
    | nil => cases b <;> rfl
    | cons h t => cases b <;> rfl

theorem map_marked (b : Bool) (w : Word) : (marked b w).map Prod.snd = w.map value := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih => simp [marked,ih]

private theorem small_values (w : Word) :
    (w.map value).all (fun k => k == 1 || k == 2) = true := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [value,ih]

private theorem restore_values (w : Word) :
    (w.map value).map (· == 2) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [value, List.map_cons,ih]

theorem derivative_prim (b : Bool) (w : Word) : derivative (prim b w) = some w := by
  simp only [prim, derivative,pack_expand,map_marked,small_values, ite_true]
  change some ((trimBoth (List.map value (false :: (w ++ [false])))).map (· == 2)) = some w
  simp [trimBoth,trimOne,List.map_cons,List.map_append,value]
  simpa only [List.map_map] using restore_values w

theorem prim_ne_nil (b : Bool) (w : Word) : prim b w ≠ [] := by
  intro he
  have h := prim_length b w
  rw [he] at h
  simp at h

theorem smooth_prim {w : Word} (hw : Smooth w) (b : Bool) : Smooth (prim b w) :=
  .step (prim_ne_nil _ _) (derivative_prim _ _) hw

theorem level_actual_smooth {w : Word} (h : Nat) (hw : w ∈ level h) : Smooth w := by
  induction h generalizing w with
  | zero =>
    have : w = [] := by simpa [level] using hw
    subst w; exact .nil
  | succ h ih =>
    obtain ⟨x,hx,hmem⟩ := List.mem_flatMap.mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1|h2
    · exact h1 ▸ smooth_prim (ih hx) false
    · exact h2 ▸ smooth_prim (ih hx) true

#print axioms derivative_prim
#print axioms level_actual_smooth
end SmoothWords
