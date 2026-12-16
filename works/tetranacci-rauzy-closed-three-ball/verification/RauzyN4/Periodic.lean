import RauzyN4.Diameter

/-! Every four-periodic binary address is evaluated EXACTLY in original
coordinates. Nonconstant words provide genuine legal common-point witnesses. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def period4 (a : Fin 4 → Bool) : Digits := fun n => a ⟨n%4,by omega⟩

theorem drop_period4 (a : Fin 4 → Bool) : drop 4 (period4 a)=period4 a := by
  funext n
  simp [drop,period4,Nat.add_mod]

def cycleIndex (r : Fin 4) (k : ℕ) : Fin 4 := ⟨(r.val+k)%4,by omega⟩

theorem period4_language_test : ∀ a : Fin 4 → Bool, (∃ i,a i=false) → ∀ r : Fin 4,
    a (cycleIndex r 0)=true → a (cycleIndex r 1)=true →
    a (cycleIndex r 2)=true → a (cycleIndex r 3)=false := by decide

theorem admissible_period4 (a : Fin 4 → Bool) (ha : ∃ i,a i=false) : Admissible (period4 a) := by
  intro n h0 h1 h2
  have hh := period4_language_test a ha ⟨n%4,by omega⟩
  have ht (k : ℕ) : a (cycleIndex ⟨n%4,by omega⟩ k)=period4 a (n+k) := by
    congr 1
    apply Fin.ext
    simp [cycleIndex,period4,Nat.add_mod]
  rw [ht 0,ht 1,ht 2,ht 3] at hh
  simpa only [Nat.add_zero] using hh h0 h1 h2

def bitVector (a : Fin 4 → Bool) : R4 := fun i => if a i then 1 else 0

def ones : R4 := fun _ => 1

def pointCoeff (a : R4) : R4 := a-(total a/3) • ones

def periodicPoint (a : Fin 4 → Bool) : R4 := P (pointCoeff (bitVector a))

theorem periodicPoint_mem_plane (a : Fin 4 → Bool) : periodicPoint a ∈ stablePlane := total_P _

def periodPolynomial (a : R4) : R4 :=
  a 0 • countR 0+a 1 • countR 1+a 2 • countR 2+a 3 • countR 3

theorem cycleCoeff_identity (a : R4) :
    pointCoeff a=periodPolynomial a+(M^[4]) (pointCoeff a) := by
  have ha2 : a (⟨2,by decide⟩ : Fin 4)=a 2 := rfl
  have ha3 : a (⟨3,by decide⟩ : Fin 4)=a 3 := rfl
  rw [M_iterate_4]
  ext i
  fin_cases i <;>
    norm_num [Matrix.vecHead,Matrix.vecTail,periodPolynomial,countR,latticeVec,
      counts_eval_0,counts_eval_1,counts_eval_2,counts_eval_3,pointCoeff,total,ones] <;>
    (try simp only [ha2,ha3]) <;> ring

theorem partial_period4 (a : Fin 4 → Bool) :
    originalPartial (period4 a) 4=P (periodPolynomial (bitVector a)) := by
  simp only [originalPartial,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    originalTerm,iterate_v_counts,zero_add,periodPolynomial,P_add,P_smul]
  rfl

theorem periodicPoint_fixed (a : Fin 4 → Bool) :
    periodicPoint a=originalPartial (period4 a) 4+(H^[4]) (periodicPoint a) := by
  unfold periodicPoint
  rw [H_iterate_P,partial_period4,← P_add,← cycleCoeff_identity]

theorem fixed_four_unique {x y a : R4} (hx : x ∈ stablePlane) (hy : y ∈ stablePlane)
    (hxf : x=a+(H^[4]) x) (hyf : y=a+(H^[4]) y) : x=y := by
  have h4 : (H^[4]) (x-y)=x-y := by
    rw [iterate_sub]
    have he : x-y=(a+(H^[4]) x)-(a+(H^[4]) y) := by rw [← hxf,← hyf]
    rw [he]
    abel
  have h8 : (H^[8]) (x-y)=x-y := by
    rw [show (8 : ℕ)=4+4 by decide,Function.iterate_add_apply,h4,h4]
  have h16 : (H^[16]) (x-y)=x-y := by
    rw [show (16 : ℕ)=8+8 by decide,Function.iterate_add_apply,h8,h8]
  exact sub_eq_zero.mp (H_fixed_sixteen_zero (stable_difference hx hy) h16)

/-- An equality with the original infinite series; no truncation or rational
point-table assumption is used. The statement includes all 16 binary periods. -/
theorem code_period4 (a : Fin 4 → Bool) : originalCode (period4 a)=periodicPoint a := by
  have hc := originalCode_split (period4 a) 4
  rw [drop_period4] at hc
  exact fixed_four_unique (originalCode_mem_plane _) (periodicPoint_mem_plane a) hc
    (periodicPoint_fixed a)

theorem periodicPoint_mem_tile (a : Fin 4 → Bool) (ha : ∃ i,a i=false) :
    periodicPoint a ∈ originalTile := ⟨period4 a,admissible_period4 a ha,code_period4 a⟩

/-- Equal-weight binary periods differ by the exact ORIGINAL integer vector. -/
theorem periodicPoint_difference (a c : Fin 4 → Bool) (h : total (bitVector a)=total (bitVector c)) :
    periodicPoint a-periodicPoint c=bitVector a-bitVector c := by
  unfold periodicPoint
  rw [← P_sub]
  have he : pointCoeff (bitVector a)-pointCoeff (bitVector c)=bitVector a-bitVector c := by
    unfold pointCoeff
    rw [h]
    abel
  rw [he]
  apply P_eq_self
  have ht : total (bitVector a-bitVector c)=total (bitVector a)-total (bitVector c) := by simp [total]; ring
  rw [ht,h,sub_self]

end RauzyN4
