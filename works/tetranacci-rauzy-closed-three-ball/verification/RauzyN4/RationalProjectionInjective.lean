import RauzyN4.ColouredPairKernel

/-! Exact injectivity of the original stable projection on integer vectors.
The reciprocal root is irrational by the monic integral-root theorem. Thus
unequal rational point certificates cannot collapse in the original space. -/
noncomputable section
open Set Polynomial
namespace RauzyN4
set_option maxHeartbeats 3000000

theorem reciprocal_root_irrational : Irrational b := by
  rintro ⟨q,hq⟩
  let p : ℤ[X] := X^4+X^3+X^2+X-1
  have hp : p.Monic := by dsimp [p]; monicity <;> norm_num
  have hreal : (q:ℝ)^4+(q:ℝ)^3+(q:ℝ)^2+(q:ℝ)-1=0 := by rw [hq]; linarith [b_quartic]
  have hrat : q^4+q^3+q^2+q-1=0 := by exact_mod_cast hreal
  have hr : aeval q p=0 := by simpa [p] using hrat
  obtain ⟨n,hn⟩ := isInteger_of_is_root_of_monic hp hr
  have hnreal : (n:ℝ)=b := by
    have hnc : (n:ℚ)=q := hn
    have hh : (n:ℝ)=(q:ℝ) := by exact_mod_cast hnc
    exact hh.trans hq
  have hn0 : (0:ℤ)<n := by exact_mod_cast (show (0:ℝ)<(n:ℝ) by rw [hnreal]; exact b_pos)
  have hn1 : n<(1:ℤ) := by exact_mod_cast (show (n:ℝ)<(1:ℝ) by rw [hnreal]; exact b_lt_one)
  omega

theorem proj_integer_kernel {q : Z4} (hq : proj q=0) : q=0 := by
  by_cases hm : mass q=0
  · have ha : IsA3 q := hm
    have h := P_eq_self (latticeVec_mem ha)
    change P (latticeVec q)=0 at hq
    rw [h] at hq
    ext i
    have hi := congrFun hq i
    change (q i:ℝ)=0 at hi
    exact_mod_cast hi
  · have hmR : (mass q:ℝ) ≠ 0 := by exact_mod_cast hm
    have h0 := congrFun hq (0:Fin 4)
    have ht : total (latticeVec q)=(mass q:ℝ) := total_latticeVec q
    change (q 0:ℝ)-total (latticeVec q)*b=0 at h0
    rw [ht] at h0
    have hb : (((q 0:ℚ)/(mass q:ℚ)):ℝ)=b := by
      push_cast
      apply (div_eq_iff hmR).mpr
      nlinarith
    exact (reciprocal_root_irrational ⟨(q 0:ℚ)/(mass q:ℚ),by push_cast; exact hb⟩).elim

theorem proj_integer_injective : Function.Injective proj := by
  intro q r h
  have hz : proj (q-r)=0 := by rw [proj_sub,h,sub_self]
  exact sub_eq_zero.mp (proj_integer_kernel hz)

theorem certified_rationalPoint_injective :
    Function.Injective Coloured.Kernel.rationalPoint := by
  intro q r h
  apply proj_integer_injective
  have hh := congrArg (fun x : R4 => (3:ℝ) • x) h
  simpa [Coloured.Kernel.rationalPoint,Coloured.Kernel.witnessDenominator,smul_smul] using hh

end RauzyN4
