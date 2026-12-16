import RauzyN4.LiveCarryCertificate

/-! Consequences of the certified outer carry invariant. Legal addresses are
not replaced by unrestricted graph paths. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem intCarry_mem_twentyEight (q : Z4) (d e : Digits)
    (hq : q ∈ twentyEightCarries) (hb : ∀ n j,|intCarry q d e n j| ≤ 4) (n : ℕ) :
    intCarry q d e n ∈ twentyEightCarries := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    obtain ⟨i,hi⟩ := signedStep_digits (intCarry q d e n) (d n) (e n)
    have hs := intCarry_survives_at q d e hb (n+1)
    rw [intCarry,hi] at hs ⊢
    exact live_successor ih i hs

theorem actual_carry_mem {q : Z4} {d e : Digits} (hq : q ∈ eighteenShifts)
    (h : originalCode e-originalCode d=P (latticeVec q)) (n : ℕ) :
    intCarry q d e n ∈ twentyEightCarries :=
  intCarry_mem_twentyEight q d e (eighteen_subset_carries hq)
    (intCarry_finite_bound (neighbor_expansion_bound hq) h) n

def ZeroRun : ℕ → Z4 → Prop
  | 0,q => q ∈ twentyEightCarries
  | n+1,q => q ∈ twentyEightCarries ∧ ∃ e : Bool,ZeroRun n (carryNext q false e)

instance zeroRunDecidable (n : ℕ) (q : Z4) : Decidable (ZeroRun n q) := by
  induction n generalizing q with
  | zero => unfold ZeroRun; infer_instance
  | succ n ih => unfold ZeroRun; infer_instance

theorem seven_zero_extinct {q : Z4} (hq : q ∈ twentyEightCarries) : ¬ZeroRun 7 q := by
  simp only [twentyEightCarries,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem zeroRun_of_path {q : Z4} {d e : Digits}
    (hl : ∀ n,intCarry q d e n ∈ twentyEightCarries) (len n : ℕ)
    (hz : ∀ k<len,d (n+k)=false) : ZeroRun len (intCarry q d e n) := by
  induction len generalizing n with
  | zero => exact hl n
  | succ len ih =>
    refine ⟨hl n,e n,?_⟩
    have hd : d n=false := by simpa using hz 0 (Nat.zero_lt_succ len)
    have he : carryNext (intCarry q d e n) false (e n)=intCarry q d e (n+1) := by rw [intCarry,hd]
    rw [he]
    apply ih (n+1)
    intro k hk
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz (k+1) (by omega)

theorem no_seven_zeros {q : Z4} {d e : Digits} (hq : q ∈ eighteenShifts)
    (h : originalCode e-originalCode d=P (latticeVec q)) (n : ℕ) :
    ¬(∀ k<7,d (n+k)=false) := by
  intro hz
  have hl := actual_carry_mem hq h
  exact seven_zero_extinct (hl n) (zeroRun_of_path hl 7 n hz)

def rotate (q : Z4) : Z4 := ![q 1,q 2,q 3,q 0]

theorem balanced_subset_eighteen : sixBalanced ⊆ eighteenShifts := by decide

theorem rotate_balanced {q : Z4} (hq : q ∈ sixBalanced) : rotate q ∈ sixBalanced := by
  simp only [sixBalanced,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem balanced_next {q : Z4} (hq : q ∈ sixBalanced) (a e : Bool)
    (hl : carryNext q a e ∈ twentyEightCarries) : carryNext q a e=rotate q := by
  revert a e
  simp only [sixBalanced,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem balanced_digits {q : Z4} (hq : q ∈ sixBalanced) (a e a' e' : Bool)
    (h1 : carryNext q a e ∈ twentyEightCarries) (h2 : carryNext q a' e' ∈ twentyEightCarries) :
    a=a' ∧ e=e' := by
  revert a e a' e'
  simp only [sixBalanced,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end RauzyN4
