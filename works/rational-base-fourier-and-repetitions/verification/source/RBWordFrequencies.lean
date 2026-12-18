import RBJointMain
import RBWordFrequencyAbstract
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped Topology
open Filter

namespace RationalBase

def Base.digitResidues (b : Base) (m n : Nat) : ZMod m := b.digitSum n

theorem Base.digitResidues_uniform_offset_frequencies (b : Base) (hc : Nat.Coprime b.p b.q)
    (m : Nat) [NeZero m] : HasUniformOffsetFrequencies (b.digitResidues m) := by
  classical
  intro k
  cases k with
  | zero =>
    intro h t
    have hzero (X N : Nat) : normOffsetCount (b.digitResidues m) h t X N=1 := by
      have E : offsetCount (b.digitResidues m) h t X (N+1)=N+1 := by
        unfold offsetCount
        rw [Finset.filter_true_of_mem]
        · exact Finset.card_range _
        · intro j hj l
          exact Fin.elim0 l
      rw [normOffsetCount,E,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))]
    exact ⟨1,fun ε hε=>⟨0,fun X N _=>by simpa only [hzero,sub_self,abs_zero] using hε⟩,by norm_num⟩
  | succ k =>
    intro h t
    let H := (Finset.univ : Finset (Fin (k+1))).sup h
    let u : JointState (k+1) H m := Base.initialJointState
      (fun i=>⟨h i,Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩)
    let i : Fin (k+1) := 0
    obtain ⟨δ,C,hδ,hδ',hC,hRate⟩ := b.joint_count_rate_nat hc m H
    let f := (b.jointHarmonic t i u:ℝ)
    have hpat (n : Nat) :
        b.jointPatternAt u t n ↔ offsetOccurs (b.digitResidues m) h t n := by
      simp only [Base.jointPatternAt,u,Base.initialJointState,add_zero,offsetOccurs,Base.digitResidues]
    have hcount (X L : Nat) :
        b.jointCount u t X L=offsetCount (b.digitResidues m) h t X L := by
      simp only [Base.jointCount,offsetCount,hpat]
    refine ⟨f,fun ε he=>?_,fun ⟨n,hn⟩=>?_⟩
    · have hl := (tendsto_rpow_neg_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
      have hl : Tendsto (fun N : Nat=>C*((N+1:Nat):ℝ)^(-δ)) atTop (𝓝 0) := by
        have hl' := hl.comp (tendsto_add_atTop_nat 1)
        simpa only [Function.comp_apply,mul_zero] using tendsto_const_nhds.mul hl'
      have ev := hl.eventually (Iio_mem_nhds he)
      obtain ⟨B,hB⟩ := eventually_atTop.mp ev
      refine ⟨B,fun X N hN=>?_⟩
      have h0 : (0:ℝ)<((N+1:Nat):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hR := hRate (k+1) u t i X (N+1) (Nat.succ_pos _)
      rw [hcount] at hR
      have hmul := mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr h0.le)
      change _ ≤ ((N+1:Nat):ℝ)⁻¹*(C*((N+1:Nat):ℝ)^(1-δ)) at hmul
      have hleft :
          |normOffsetCount (b.digitResidues m) h t X N-f| =
            ((N+1:Nat):ℝ)⁻¹*|(offsetCount (b.digitResidues m) h t X (N+1):ℝ)-((N+1:Nat):ℝ)*f| := by
        rw [←abs_of_nonneg (inv_nonneg.mpr h0.le),←abs_mul,mul_sub,
          ←mul_assoc,inv_mul_cancel₀ (ne_of_gt h0),one_mul]
        rfl
      have hright :
          ((N+1:Nat):ℝ)⁻¹*(C*((N+1:Nat):ℝ)^(1-δ)) = C*((N+1:Nat):ℝ)^(-δ) := by
        let N' := ((N+1:Nat):ℝ)
        change N'⁻¹*(C*N'^(1-δ))=_
        rw [mul_left_comm,←Real.rpow_neg_one,←Real.rpow_add h0,
          show (-1:ℝ)+(1-δ)=-δ by ring]
      exact ((hleft.trans_le hmul).trans_eq hright).trans_lt (hB N hN)
    · change 0<(b.jointHarmonic t i u:ℝ)
      exact_mod_cast b.harmonic_actual_occurrence_positive (k+1) H m t i u n ((hpat n).mpr hn) _
        (b.jointHarmonic_eq_step t i) (b.jointHarmonic_eq_boundary t i)

#print axioms Base.digitResidues_uniform_offset_frequencies
end RationalBase
