import Primitive

/-! Actual finite binary smooth language. No extension to an infinite
Kolakoski sequence is demanded. The target below is a proposition, not a theorem. -/
namespace SmoothWords

def addRun (a : Bool) : List (Bool × Nat) → List (Bool × Nat)
  | [] => [(a,1)]
  | (b,k)::ls => if a == b then (b,k+1)::ls else (a,1)::(b,k)::ls

def pack (w : Word) := w.foldr addRun []

def trimOne : List Nat → List Nat
  | 1 :: ls => ls
  | ls => ls

def trimBoth (ls : List Nat) := (trimOne (trimOne ls).reverse).reverse

def derivative (w : Word) : Option Word := Id.run do
  let ns := (pack w).map Prod.snd
  if ns.all (fun k => k == 1 || k == 2) then
    return some ((trimBoth ns).map (· == 2))
  return none

inductive Smooth : Word → Prop
  | nil : Smooth []
  | step {w v} (hne : w ≠ []) (hd : derivative w = some v) (hv : Smooth v) : Smooth w

theorem smooth_iff {w : Word} (hw : w ≠ []) :
    Smooth w ↔ ∃ v, derivative w = some v ∧ Smooth v := by
  constructor
  · rintro h
    cases h with
    | nil => exact (hw rfl).elim
    | step hne hd hv => exact ⟨_, hd, hv⟩
  · rintro ⟨v,hd,hv⟩
    exact .step hw hd hv

example : derivative [true,true,true] = none := rfl
example : derivative [false,true,true,false] = some [true] := rfl
example : derivative [true] = some [] := rfl
example : derivative [true,true] = some [true] := rfl

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => ((words n).map (false :: ·)) ++ ((words n).map (true :: ·))

theorem mem_words_iff (w : Word) (n : Nat) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [words, List.nodup_append]
    refine ⟨ih.map (false :: ·) (fun _ _ h e => h (List.cons.inj e).2),
            ih.map (true :: ·) (fun _ _ h e => h (List.cons.inj e).2), ?_⟩
    intro a ha b hb e
    obtain ⟨x,_,hx⟩ := List.mem_map.mp ha
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hb
    exact Bool.noConfusion (List.cons.inj (hx.trans (e.trans hy.symm))).1

noncomputable def complexity (n : Nat) : Nat := by
  classical
  exact ((words n).filter (fun w => decide (Smooth w))).length

/-! An exact integer-power endpoint; with D=10^10 and h least such that
n ≤ (3/2)^h one has n^ρ ≤ 3^h < 3 n^ρ for n≥1. Hence this assertion is
equivalent to O(n^(ρ+e/D)); h is NOT a smoothness-height parameter. -/
def IntegerBound (e D : Nat) : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ n h : Nat, 0 < n → n * 2^h ≤ 3^h →
    (complexity n)^D ≤ C^D * 3^(h*D) * n^e

def MainStatement : Prop := IntegerBound 163 (10^10)
def RaoVariant : Prop := IntegerBound 162 (10^10)

#print axioms smooth_iff
#print axioms mem_words_iff
#print axioms words_nodup
end SmoothWords

