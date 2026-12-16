import RauzyN4.Algebra

/-! Full infinite no-1111 language, with no finite-depth substitution. -/
noncomputable section
open Set
namespace RauzyN4

abbrev Digits := ℕ → Bool

def Admissible (d : Digits) : Prop :=
  ∀ k, d k = true → d (k+1) = true → d (k+2) = true → d (k+3) = false

abbrev Address := {d : Digits // Admissible d}

def drop (n : ℕ) (d : Digits) : Digits := fun k => d (n+k)

def cons (a : Bool) (d : Digits) : Digits
  | 0 => a
  | k+1 => d k

@[simp] theorem cons_zero (a : Bool) (d : Digits) : cons a d 0 = a := rfl
@[simp] theorem cons_succ (a : Bool) (d : Digits) (k : ℕ) :
    cons a d (k+1) = d k := rfl

@[simp] theorem drop_one_cons (a : Bool) (d : Digits) : drop 1 (cons a d) = d := by
  funext k
  simp [drop, Nat.add_comm]

theorem admissible_drop {d : Digits} (hd : Admissible d) (n : ℕ) :
    Admissible (drop n d) := by
  intro k h0 h1 h2
  simpa [drop, Nat.add_assoc] using hd (n+k) h0 h1 h2

theorem admissible_cons_iff (a : Bool) (d : Digits) :
    Admissible (cons a d) ↔
      Admissible d ∧ (a = true → d 0 = true → d 1 = true → d 2 = false) := by
  constructor
  · intro h
    exact ⟨fun k => h (k+1), h 0⟩
  · rintro ⟨h, h0⟩ k
    cases k with
    | zero => exact h0
    | succ k => exact h k

@[simp] theorem admissible_cons_false_iff (d : Digits) :
    Admissible (cons false d) ↔ Admissible d := by
  simp [admissible_cons_iff]

@[simp] theorem admissible_cons10_iff (d : Digits) :
    Admissible (cons true (cons false d)) ↔ Admissible d := by
  simp [admissible_cons_iff]

@[simp] theorem admissible_cons110_iff (d : Digits) :
    Admissible (cons true (cons true (cons false d))) ↔ Admissible d := by
  simp [admissible_cons_iff]

theorem admissible_zero : Admissible (fun _ => false) := by simp [Admissible]

@[simp] theorem admissible_cons1110_iff (d : Digits) :
    Admissible (cons true (cons true (cons true (cons false d)))) ↔ Admissible d := by
  simp [admissible_cons_iff]

theorem address_cases {d : Digits} (hd : Admissible d) :
    (∃ e, Admissible e ∧ d = cons false e) ∨
    (∃ e, Admissible e ∧ d = cons true (cons false e)) ∨
    (∃ e, Admissible e ∧ d = cons true (cons true (cons false e))) ∨
    (∃ e, Admissible e ∧ d = cons true (cons true (cons true (cons false e)))) := by
  cases h0 : d 0 with
  | false =>
    left
    refine ⟨drop 1 d, admissible_drop hd 1, ?_⟩
    funext k
    cases k <;> simp [cons, drop, h0, Nat.add_comm]
  | true =>
    right
    cases h1 : d 1 with
    | false =>
      left
      refine ⟨drop 2 d, admissible_drop hd 2, ?_⟩
      funext k
      rcases k with _ | _ | k <;> simp [cons, drop, h0, h1, Nat.add_comm] ; congr 1; omega
    | true =>
      right
      cases h2 : d 2 with
      | false =>
        left
        refine ⟨drop 3 d, admissible_drop hd 3, ?_⟩
        funext k
        rcases k with _ | _ | _ | k <;> simp [cons, drop, h0, h1, h2, Nat.add_comm] ; congr 1; omega
      | true =>
        right
        have h3 : d 3=false := hd 0 h0 h1 h2
        refine ⟨drop 4 d, admissible_drop hd 4, ?_⟩
        funext k
        rcases k with _ | _ | _ | _ | k <;> simp [cons,drop,h0,h1,h2,h3,Nat.add_comm] ; congr 1; omega

theorem admissible_isClosed : IsClosed {d : Digits | Admissible d} := by
  have hk (k : ℕ) :
      IsClosed {d : Digits | d k = true → d (k+1) = true → d (k+2) = true → d (k+3) = false} := by
    have hc : Continuous (fun d : Digits => (d k, d (k+1), d (k+2),d (k+3))) :=
      (continuous_apply k).prodMk ((continuous_apply (k+1)).prodMk ((continuous_apply (k+2)).prodMk (continuous_apply (k+3))))
    exact (isClosed_discrete (s := {p : Bool × Bool × Bool × Bool |
      p.1 = true → p.2.1 = true → p.2.2.1 = true → p.2.2.2 = false})).preimage hc
  convert isClosed_iInter hk using 1
  ext d
  simp [Admissible]

theorem admissible_isCompact : IsCompact {d : Digits | Admissible d} :=
  admissible_isClosed.isCompact

instance : CompactSpace Address := isCompact_iff_compactSpace.mp admissible_isCompact
instance : Nonempty Address := ⟨⟨fun _ => false, admissible_zero⟩⟩

end RauzyN4
