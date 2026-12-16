import RauzyN4.CarryConsequences

/-! The six non-root original lattice contacts are exactly single points. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000

theorem balanced_address_uniqueness {q : Z4} {d e d' e' : Digits} (hq : q ∈ sixBalanced)
    (h : originalCode e-originalCode d=P (latticeVec q))
    (h' : originalCode e'-originalCode d'=P (latticeVec q)) : d=d' ∧ e=e' := by
  have hl := actual_carry_mem (balanced_subset_eighteen hq) h
  have hl' := actual_carry_mem (balanced_subset_eighteen hq) h'
  have hs (n : ℕ) : intCarry q d e n=intCarry q d' e' n ∧ intCarry q d e n ∈ sixBalanced := by
    induction n with
    | zero => exact ⟨rfl,hq⟩
    | succ n ih =>
      have h1 : carryNext (intCarry q d e n) (d n) (e n) ∈ twentyEightCarries := hl (n+1)
      have h2 : carryNext (intCarry q d e n) (d' n) (e' n) ∈ twentyEightCarries := by
        rw [ih.1]
        exact hl' (n+1)
      change carryNext (intCarry q d e n) (d n) (e n)=
        carryNext (intCarry q d' e' n) (d' n) (e' n) ∧ _
      rw [← ih.1,balanced_next ih.2 _ _ h1,balanced_next ih.2 _ _ h2]
      refine ⟨rfl,?_⟩
      rw [intCarry,balanced_next ih.2 _ _ h1]
      exact rotate_balanced ih.2
  have hdig (n : ℕ) : d n=d' n ∧ e n=e' n := by
    have h2 : carryNext (intCarry q d e n) (d' n) (e' n) ∈ twentyEightCarries := by
      rw [(hs n).1]
      exact hl' (n+1)
    exact balanced_digits (hs n).2 _ _ _ _ (hl (n+1)) h2
  exact ⟨funext (fun n => (hdig n).1),funext (fun n => (hdig n).2)⟩

theorem balanced_contact_subsingleton {q : Z4} (hq : q ∈ sixBalanced) :
    (originalTile ∩ translatedTile q).Subsingleton := by
  rintro x ⟨⟨e,he,hex⟩,⟨d,hd,hdx⟩⟩ y ⟨⟨e',he',hey⟩,⟨d',hd',hdy⟩⟩
  have ha := (eighteen_a3_ne_zero (balanced_subset_eighteen hq)).1
  have hh : originalCode e-originalCode d=P (latticeVec q) := by
    rw [hex,hdx,P_eq_self (latticeVec_mem ha)]
    abel
  have hh' : originalCode e'-originalCode d'=P (latticeVec q) := by
    rw [hey,hdy,P_eq_self (latticeVec_mem ha)]
    abel
  have heq := (balanced_address_uniqueness hq hh hh').2
  rw [← hex,← hey,heq]

def positiveMask (q : Z4) (i : Fin 4) : Bool := decide (q i=1)
def negativeMask (q : Z4) (i : Fin 4) : Bool := decide (q i= -1)
def balancedPoint (q : Z4) : R4 := periodicPoint (positiveMask q)

theorem balancedPoint_mem {q : Z4} (hq : q ∈ sixBalanced) :
    balancedPoint q ∈ originalTile ∩ translatedTile q := by
  have hz1 : ∃ i,positiveMask q i=false := by
    simp only [sixBalanced,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hz2 : ∃ i,negativeMask q i=false := by
    simp only [sixBalanced,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hm : total (bitVector (positiveMask q))=total (bitVector (negativeMask q)) := by
    simp only [sixBalanced,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [total,bitVector,positiveMask,negativeMask]
  have hv : bitVector (positiveMask q)-bitVector (negativeMask q)=latticeVec q := by
    simp only [sixBalanced,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> ext i <;> fin_cases i <;>
      norm_num [bitVector,positiveMask,negativeMask,latticeVec]
  have hd := periodicPoint_difference _ _ hm
  rw [hv] at hd
  refine ⟨periodicPoint_mem_tile _ hz1,?_⟩
  change periodicPoint (positiveMask q)-latticeVec q ∈ originalTile
  rw [← hd]
  simpa using periodicPoint_mem_tile _ hz2

/-- Exact original intersection, with no assumption that it is finite. -/
theorem balanced_contact_eq_singleton {q : Z4} (hq : q ∈ sixBalanced) :
    originalTile ∩ translatedTile q={balancedPoint q} := by
  ext x
  constructor
  · intro hx
    exact balanced_contact_subsingleton hq hx (balancedPoint_mem hq)
  · rintro rfl
    exact balancedPoint_mem hq

end RauzyN4
