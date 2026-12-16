import RauzyN4.R148CarryInputVectors

/-! Reusable phase semantics for the original no-1111 binary language.

`phaseRun` is a bounded trailing-run window: it remembers only the last
three bits.  The admissibility hypothesis is used exactly once, to exclude
the only transition that could make this bounded window disagree with the
true phase counter.  The finite-prefix theorem is stated for the right hand
bits of a `PairWord`; a diagonal word is accepted explicitly by the
corollary used by the original boundary constructions. -/
noncomputable section
namespace RauzyN4.BinaryRuns
set_option autoImplicit false

def Step (r t : Fin 4) (b : Bool) : Prop :=
  t.val = if b then r.val + 1 else 0

def PhasePath (r0 : Fin 4) (d : Digits) : Prop :=
  ∃ r : ℕ → Fin 4, r 0 = r0 ∧ ∀ n, Step (r n) (r (n + 1)) (d n)

/- The value at time n+1 is the length of the trailing true run ending at n,
   capped at three.  The n=0 and n=1 guards avoid artificial wraparound at
   the left boundary of the sequence. -/
def phaseWindow (d : Digits) (n : ℕ) : Fin 4 :=
  if d n then
    if n = 0 then 1
    else if d (n - 1) then
      if n = 1 then 2
      else if d (n - 2) then 3 else 2
    else 1
  else 0

def phaseRun (d : Digits) : ℕ → Fin 4
  | 0 => 0
  | n + 1 => phaseWindow d n

/- The finite prefix used below is the right-bit prefix followed by zeros. -/
def wordDigits : PairWord → Digits
  | [] => fun _ => false
  | a :: w => cons a.2 (wordDigits w)

theorem phaseRun_step_of_no1111 (d : Digits) (n : ℕ)
    (hd : Admissible d) :
    Step (phaseRun d n) (phaseRun d (n + 1)) (d n) := by
  cases n with
  | zero =>
      cases h0 : d 0 <;> simp [phaseRun, phaseWindow, Step, h0]
  | succ n =>
      cases n with
      | zero =>
          cases h0 : d 0 <;> cases h1 : d 1 <;>
            simp [phaseRun, phaseWindow, Step, h0, h1]
      | succ n =>
          cases n with
          | zero =>
              cases h0 : d 0 <;> cases h1 : d 1 <;> cases h2 : d 2 <;>
                simp [phaseRun, phaseWindow, Step, h0, h1, h2]
          | succ n =>
              have hno : ¬ (d n = true ∧ d (n+1) = true ∧
                  d (n+2) = true ∧ d (n+3) = true) := by
                rintro ⟨h0,h1,h2,h3⟩
                have hf := hd n h0 h1 h2
                rw [h3] at hf
                cases hf
              have hn20 : n + 2 ≠ 0 := by omega
              have hn21 : n + 2 ≠ 1 := by omega
              have hn30 : n + 3 ≠ 0 := by omega
              have hn31 : n + 3 ≠ 1 := by omega
              have hs21 : n + 2 - 1 = n + 1 := by omega
              have hs22 : n + 2 - 2 = n := by omega
              have hs31 : n + 3 - 1 = n + 2 := by omega
              have hs32 : n + 3 - 2 = n + 1 := by omega
              change Step (phaseWindow d (n + 2))
                (phaseWindow d (n + 3)) (d (n + 3))
              cases h0 : d n <;> cases h1 : d (n + 1) <;>
                cases h2 : d (n + 2) <;> cases h3 : d (n + 3) <;>
                simp_all [phaseWindow, Step, hn20, hn21, hn30, hn31,
                  hs21, hs22, hs31, hs32]

theorem phasePath_admissible {r0 : Fin 4} {d : Digits}
    (hp : PhasePath r0 d) : Admissible d := by
  rcases hp with ⟨r, hr0, hstep⟩
  intro k h0 h1 h2
  cases h3 : d (k + 3) with
  | false => rfl
  | true =>
      have hs0 := hstep k
      have hs1 := hstep (k + 1)
      have hs2 := hstep (k + 2)
      have hs3 := hstep (k + 3)
      simp [Step, h0, h1, h2, h3, Nat.add_assoc] at hs0 hs1 hs2 hs3
      have hlt := (r (k + 4)).isLt
      omega

theorem admissible_phasePath {d : Digits} (hd : Admissible d) :
    PhasePath (0 : Fin 4) d := by
  refine ⟨phaseRun d, rfl, ?_⟩
  intro n
  exact phaseRun_step_of_no1111 d n hd

theorem wordDigits_at_lt (w : PairWord) (d : Digits) {n : ℕ}
    (hn : n < w.length) : prefixRight w d n = wordDigits w n := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero => rfl
      | succ n =>
          simp only [prefixRight, wordDigits, cons_succ]
          apply ih
          simpa using hn

theorem prefixRight_at_offset (w : PairWord) (d : Digits) (k : ℕ) :
    prefixRight w d (w.length + k) = d k := by
  induction w with
  | nil => simp [prefixRight]
  | cons a w ih =>
      change cons a.2 (prefixRight w d) ((w.length + 1) + k) = d k
      rw [show (w.length + 1) + k = (w.length + k) + 1 by omega,
        cons_succ]
      exact ih

/- A finite legal phase word is represented by q on all natural indices;
   only its first `w.length` transitions are used.  The terminal equation
   makes the tail phase match at the prefix boundary. -/
theorem phasePath_prefixRight
    (w : PairWord) (tail : Digits) (r0 r1 : Fin 4)
    (q : ℕ → Fin 4)
    (hq0 : q 0 = r0)
    (hq : ∀ n < w.length,
      Step (q n) (q (n + 1)) (wordDigits w n))
    (hterminal : q w.length = r1)
    (htail : PhasePath r1 tail) :
    PhasePath r0 (prefixRight w tail) := by
  rcases htail with ⟨s, hs0, hss⟩
  let r : ℕ → Fin 4 := fun n =>
    if n ≤ w.length then q n else s (n - w.length)
  refine ⟨r, ?_, ?_⟩
  · dsimp [r]
    simp [hq0]
  · intro n
    by_cases hn : n < w.length
    · have hnle : n ≤ w.length := by omega
      have hn1le : n + 1 ≤ w.length := by omega
      have hqstep := hq n hn
      have hpref := wordDigits_at_lt w tail hn
      dsimp [r]
      rw [if_pos hnle, if_pos hn1le, hpref]
      exact hqstep
    · have hge : w.length ≤ n := by omega
      by_cases heq : n = w.length
      · subst n
        have hqeq : q w.length = s 0 := hterminal.trans hs0.symm
        have hpref : prefixRight w tail w.length = tail 0 := by
          simpa using prefixRight_at_offset w tail 0
        have hsstep := hss 0
        simpa [r, hqeq, hpref] using hsstep
      · have hgt : w.length < n := by omega
        let k := n - w.length
        have hsub : n - w.length = k := by rfl
        have hsub1 : n + 1 - w.length = k + 1 := by
          dsimp [k]
          omega
        have hrepr : n = w.length + k := by
          dsimp [k]
          omega
        have hpref : prefixRight w tail n = tail k := by
          rw [hrepr]
          exact prefixRight_at_offset w tail k
        have hrn : r n = s k := by
          simp [r, not_le.mpr hgt, hsub]
        have hrn1 : r (n + 1) = s (k + 1) := by
          have hgt1 : w.length < n + 1 := by omega
          simp [r, not_le.mpr hgt1, hsub1]
        rw [hrn, hrn1, hpref]
        exact hss k

theorem phasePath_prefixRight_diagonal
    (w : PairWord) (hw : DiagonalWord w) (tail : Digits)
    (r0 r1 : Fin 4) (q : ℕ → Fin 4)
    (hq0 : q 0 = r0)
    (hq : ∀ n < w.length,
      Step (q n) (q (n + 1)) (wordDigits w n))
    (hterminal : q w.length = r1)
    (htail : PhasePath r1 tail) :
    PhasePath r0 (prefixRight w tail) := by
  exact phasePath_prefixRight w tail r0 r1 q hq0 hq hterminal htail

end RauzyN4.BinaryRuns
