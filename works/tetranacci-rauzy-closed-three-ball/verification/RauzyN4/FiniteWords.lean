import RauzyN4.Numeration

/-! Every nonnegative lattice mass has a finite original address witness. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 2000000

def mass (q : Z4) : ℤ := q 0+q 1+q 2+q 3

theorem counts_quartic (n : ℕ) : counts (n+4)=counts (n+3)+counts (n+2)+counts (n+1)+counts n := by
  ext i
  fin_cases i <;> simp [counts] <;> ring

theorem mass_add (q r : Z4) : mass (q+r)=mass q+mass r := by simp [mass]; ring

theorem mass_sub (q r : Z4) : mass (q-r)=mass q-mass r := by simp [mass]; ring

theorem mass_counts (n : ℕ) : mass (counts n)=(weight n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|_|_|n
    · norm_num [mass,counts,weight]
    · norm_num [mass,counts,weight]
    · norm_num [mass,counts,weight]
    · norm_num [mass,counts,weight]
    · rw [counts_quartic,mass_add,mass_add,mass_add,weight_rec]
      rw [ih (n+3) (by omega),ih (n+2) (by omega),ih (n+1) (by omega),ih n (by omega)]
      push_cast
      rfl

def prefixCount (n : ℕ) (d : Digits) : Z4 := ∑ k ∈ Finset.range n,if d k then counts k else 0

theorem prefixCount_mass (n : ℕ) (d : Digits) : mass (prefixCount n d)=(wordValue n d : ℤ) := by
  induction n with
  | zero => simp [prefixCount,wordValue,mass]
  | succ n ih =>
    simp only [prefixCount,wordValue,Finset.sum_range_succ] at ih ⊢
    rw [mass_add,ih]
    have hz : mass (0 : Z4)=0 := rfl
    cases h : d n <;> simp [h,mass_counts,hz]

theorem latticeVec_add (q r : Z4) : latticeVec (q+r)=latticeVec q+latticeVec r := by
  ext i; simp [latticeVec]

theorem latticeVec_sub (q r : Z4) : latticeVec (q-r)=latticeVec q-latticeVec r := by
  ext i; simp [latticeVec]

@[simp] theorem latticeVec_zero : latticeVec 0=0 := by ext i; simp [latticeVec]

theorem total_sub (x y : R4) : total (x-y)=total x-total y := by simp [total]; ring

theorem total_latticeVec (q : Z4) : total (latticeVec q)=(mass q : ℝ) := by simp [total,latticeVec,mass]

theorem projection_prefixCount (n : ℕ) (d : Digits) :
    P (latticeVec (prefixCount n d))=originalPartial d n := by
  induction n with
  | zero => simp [prefixCount,originalPartial]
  | succ n ih =>
    simp only [prefixCount,originalPartial,Finset.sum_range_succ] at ih ⊢
    rw [latticeVec_add,P_add,ih]
    congr 1
    cases h : d n
    · simp [h,originalTerm]
    · simp only [h,ite_true,originalTerm,one_smul]
      exact (iterate_v_counts n).symm

theorem code_eq_partial_of_tailZero {n : ℕ} {d : Digits} (hz : TailZero n d) :
    originalCode d=originalPartial d n := by
  have he : drop n d=(fun _ => false) := by funext k; exact hz (n+k) (by omega)
  rw [originalCode_split d n,he,code_zero]
  have hh : (H^[n]) (0 : R4)=0 := by simpa only [Hn_apply] using (Hn n).map_zero
  rw [hh,add_zero]

theorem finite_word_original {n : ℕ} {d : Digits} (hz : TailZero n d) :
    originalCode d=P (latticeVec (prefixCount n d)) := by
  rw [code_eq_partial_of_tailZero hz,projection_prefixCount]

theorem every_nonnegative_mass (m : ℕ) :
    ∃ q : Z4,mass q=(m : ℤ) ∧ P (latticeVec q) ∈ originalTile := by
  obtain ⟨n,d,hd,hz,hv⟩ := every_nat_representation m
  refine ⟨prefixCount n d,?_,?_⟩
  · rw [prefixCount_mass,hv]
  · exact ⟨d,hd,finite_word_original hz⟩

theorem IsA3_sub {q r : Z4} (hq : IsA3 q) (hr : IsA3 r) : IsA3 (q-r) := by
  change mass (q-r)=0
  rw [mass_sub]
  change mass q=0 at hq
  change mass r=0 at hr
  rw [hq,hr,sub_self]

theorem IsA3_neg {q : Z4} (hq : IsA3 q) : IsA3 (-q) := by
  simpa only [zero_sub] using IsA3_sub (show IsA3 (0 : Z4) by decide) hq

end RauzyN4
