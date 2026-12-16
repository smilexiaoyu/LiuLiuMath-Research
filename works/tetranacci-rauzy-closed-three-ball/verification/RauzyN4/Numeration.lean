import RauzyN4.Neighbors

/-! Finite no-1111 representations of every nonnegative integer. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 2000000

def weight : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | n+4 => weight (n+3)+weight (n+2)+weight (n+1)+weight n

@[simp] theorem weight_rec (n : ℕ) :
    weight (n+4)=weight (n+3)+weight (n+2)+weight (n+1)+weight n := rfl

def TailZero (n : ℕ) (d : Digits) : Prop := ∀ k,n ≤ k → d k=false

def wordValue (n : ℕ) (d : Digits) : ℕ := ∑ k ∈ Finset.range n,if d k then weight k else 0

def addHigh (n len : ℕ) (d : Digits) : Digits := fun k => if n<k ∧ k≤n+len then true else d k

theorem tailZero_mono {n m : ℕ} {d : Digits} (h : TailZero n d) (hnm : n ≤ m) :
    TailZero m d := fun k hk => h k (hnm.trans hk)

theorem wordValue_extend {n m : ℕ} {d : Digits} (h : TailZero n d) (hnm : n ≤ m) :
    wordValue m d=wordValue n d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [wordValue,Nat.add_succ,Finset.sum_range_succ] at ih ⊢
    rw [h (n+r) (by omega)]
    simpa using ih

theorem addHigh_admissible {n len : ℕ} {d : Digits} (hl : len≤3)
    (hd : Admissible d) (hz : TailZero n d) : Admissible (addHigh n len d) := by
  intro k h0 h1 h2
  by_cases hs : k+3<n
  · have hsmall (j : ℕ) (hj : j≤k+3) : addHigh n len d j=d j := by
      simp [addHigh,show ¬n<j by omega]
    rw [hsmall k (by omega)] at h0
    rw [hsmall (k+1) (by omega)] at h1
    rw [hsmall (k+2) (by omega)] at h2
    rw [hsmall (k+3) le_rfl]
    exact hd k h0 h1 h2
  · by_cases hk : n<k
    · simp [addHigh,show ¬k+3≤n+len by omega,hz (k+3) (by omega)]
    · have he : n=k ∨ n=k+1 ∨ n=k+2 ∨ n=k+3 := by omega
      have hn : addHigh n len d n=false := by simp [addHigh,hz n le_rfl]
      rcases he with he|he|he|he
      · rw [← he,hn] at h0; contradiction
      · rw [← he,hn] at h1; contradiction
      · rw [← he,hn] at h2; contradiction
      · rwa [← he]

theorem addHigh_tail {n len : ℕ} {d : Digits} (hz : TailZero n d) :
    TailZero (n+len+1) (addHigh n len d) := by
  intro k hk
  simp [addHigh,show ¬k≤n+len by omega,hz k (by omega)]

theorem addHigh_prefix (n len : ℕ) (d : Digits) : wordValue n (addHigh n len d)=wordValue n d := by
  apply Finset.sum_congr rfl
  intro k hk
  simp [addHigh,show ¬n<k by have := Finset.mem_range.mp hk; omega]

theorem addHigh_value1 {n : ℕ} {d : Digits} (hz : TailZero n d) :
    wordValue (n+2) (addHigh n 1 d)=wordValue n d+weight (n+1) := by
  have hs := addHigh_prefix n 1 d
  simp only [wordValue,Finset.sum_range_succ] at hs ⊢
  rw [hs]
  simp [addHigh,hz n le_rfl]

theorem addHigh_value2 {n : ℕ} {d : Digits} (hz : TailZero n d) :
    wordValue (n+3) (addHigh n 2 d)=wordValue n d+weight (n+1)+weight (n+2) := by
  have hs := addHigh_prefix n 2 d
  simp only [wordValue,Finset.sum_range_succ] at hs ⊢
  rw [hs]
  simp [addHigh,hz n le_rfl]

theorem addHigh_value3 {n : ℕ} {d : Digits} (hz : TailZero n d) :
    wordValue (n+4) (addHigh n 3 d)=wordValue n d+weight (n+1)+weight (n+2)+weight (n+3) := by
  have hs := addHigh_prefix n 3 d
  simp only [wordValue,Finset.sum_range_succ] at hs ⊢
  rw [hs]
  simp [addHigh,hz n le_rfl]

def threeBits (a c e : Bool) : Digits := cons a (cons c (cons e (fun _ => false)))

theorem threeBits_admissible (a c e : Bool) : Admissible (threeBits a c e) := by
  simp [threeBits,admissible_cons_iff,Admissible]

theorem threeBits_tail (a c e : Bool) : TailZero 3 (threeBits a c e) := by
  intro k hk
  rcases k with _|_|_|k <;> simp_all [threeBits,cons]

theorem threeBits_value (a c e : Bool) :
    wordValue 3 (threeBits a c e)=(if a then 1 else 0)+(if c then 2 else 0)+(if e then 4 else 0) := by
  cases a <;> cases c <;> cases e <;> norm_num [wordValue,Finset.sum_range_succ,threeBits,weight]

theorem bounded_representation (n m : ℕ) (hm : m<weight n) :
    ∃ d : Digits,Admissible d ∧ TailZero n d ∧ wordValue n d=m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    rcases n with _|_|_|_|n
    · change m<1 at hm
      interval_cases m
      · refine ⟨(fun _ => false),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rfl
        · simp [wordValue,Finset.sum_range_succ,weight]
    · change m<2 at hm
      interval_cases m
      · refine ⟨(cons false (fun _ => false)),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
      · refine ⟨(cons true (fun _ => false)),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
    · change m<4 at hm
      interval_cases m
      · refine ⟨(cons false (cons false (fun _ => false))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
      · refine ⟨(cons true (cons false (fun _ => false))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
      · refine ⟨(cons false (cons true (fun _ => false))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
      · refine ⟨(cons true (cons true (fun _ => false))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
    · change m<8 at hm
      interval_cases m
      · refine ⟨(cons false (cons false (cons false (fun _ => false)))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
      · refine ⟨(cons true (cons false (cons false (fun _ => false)))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
      · refine ⟨(cons false (cons true (cons false (fun _ => false)))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
      · refine ⟨(cons true (cons true (cons false (fun _ => false)))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
      · refine ⟨(cons false (cons false (cons true (fun _ => false)))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
      · refine ⟨(cons true (cons false (cons true (fun _ => false)))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
      · refine ⟨(cons false (cons true (cons true (fun _ => false)))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
      · refine ⟨(cons true (cons true (cons true (fun _ => false)))),?_,?_,?_⟩
        · simp [admissible_cons_iff,Admissible]
        · intro k hk
          rcases k with _|_|_|k <;> simp_all [cons]
        · simp [wordValue,Finset.sum_range_succ,weight]
    · change m<weight (n+3)+weight (n+2)+weight (n+1)+weight n at hm
      by_cases h0 : m<weight (n+3)
      · obtain ⟨d,hd,hz,hv⟩ := ih (n+3) (by omega) m h0
        exact ⟨d,hd,tailZero_mono hz (by omega),(wordValue_extend hz (by omega)).trans hv⟩
      · by_cases h1 : m<weight (n+3)+weight (n+2)
        · obtain ⟨d,hd,hz,hv⟩ := ih (n+2) (by omega) (m-weight (n+3)) (by omega)
          refine ⟨addHigh (n+2) 1 d,addHigh_admissible (by decide) hd hz,?_,?_⟩
          · simpa [Nat.add_assoc] using addHigh_tail (len := 1) hz
          · rw [addHigh_value1 hz,hv]
            simp only [Nat.add_assoc,show (2+1 : ℕ)=3 by decide]
            omega
        · by_cases h2 : m<weight (n+3)+weight (n+2)+weight (n+1)
          · obtain ⟨d,hd,hz,hv⟩ := ih (n+1) (by omega) (m-weight (n+3)-weight (n+2)) (by omega)
            refine ⟨addHigh (n+1) 2 d,addHigh_admissible (by decide) hd hz,?_,?_⟩
            · simpa [Nat.add_assoc] using addHigh_tail (len := 2) hz
            · rw [addHigh_value2 hz,hv]
              simp only [Nat.add_assoc,show (1+1 : ℕ)=2 by decide,show (1+2 : ℕ)=3 by decide]
              omega
          · obtain ⟨d,hd,hz,hv⟩ := ih n (by omega)
              (m-weight (n+3)-weight (n+2)-weight (n+1)) (by omega)
            refine ⟨addHigh n 3 d,addHigh_admissible (by decide) hd hz,?_,?_⟩
            · simpa [Nat.add_assoc] using addHigh_tail (len := 3) hz
            · rw [addHigh_value3 hz,hv]
              omega

theorem weight_ge (n : ℕ) : n+1≤weight n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|_|_|n
    · decide
    · decide
    · decide
    · decide
    · rw [weight_rec]
      have h3 := ih (n+3) (by omega)
      have h2 := ih (n+2) (by omega)
      have h1 := ih (n+1) (by omega)
      have h0 := ih n (by omega)
      omega

theorem every_nat_representation (m : ℕ) : ∃ n d,Admissible d ∧ TailZero n d ∧ wordValue n d=m :=
  ⟨m,bounded_representation m m (by have := weight_ge m; omega)⟩

end RauzyN4
