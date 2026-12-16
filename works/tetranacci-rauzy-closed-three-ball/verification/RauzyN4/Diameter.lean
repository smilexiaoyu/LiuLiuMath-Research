import RauzyN4.Coding

/-! Uniform differences for ALL infinite binary codes. The sharp coordinate
bound rules out every unlisted integer lattice neighbour, not just a search box. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 2000000

theorem term_difference_norm (d e : Digits) (k : ℕ) :
    ‖originalTerm d k-originalTerm e k‖ ≤ ‖(H^[k]) v‖ := by
  cases hd : d k <;> cases he : e k <;> simp [originalTerm,hd,he]

theorem term_difference_coordinate (d e : Digits) (k : ℕ) (i : Fin 4) :
    |originalTerm d k i-originalTerm e k i| ≤ |(H^[k]) v i| := by
  cases hd : d k <;> cases he : e k <;> simp [originalTerm,hd,he]

theorem partial_difference_norm (d e : Digits) (n : ℕ) (hn : n≤32) :
    ‖originalPartial d n-originalPartial e n‖ ≤ n := by
  simp only [originalPartial,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range n,‖originalTerm d k-originalTerm e k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n,(1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      exact (term_difference_norm d e k).trans (initial_iterate_norm k (by simpa using lt_of_lt_of_le (Finset.mem_range.mp hk) hn))
    _ = (n : ℝ) := by simp

theorem difference_split (d e : Digits) (n : ℕ) :
    originalCode d-originalCode e=(originalPartial d n-originalPartial e n)+
      (H^[n]) (originalCode (drop n d)-originalCode (drop n e)) := by
  rw [originalCode_split d n,originalCode_split e n,iterate_sub]
  abel

/-- Compactness supplies a true maximum over all binary addresses.
The same maximum controls all dropped tails; no finite-depth stopping occurs. -/
theorem code_difference_norm (d e : Digits) : ‖originalCode d-originalCode e‖ ≤ 18 := by
  let dif : Digits × Digits → R4 := fun p => originalCode p.1-originalCode p.2
  have hc : Continuous dif :=
    (continuous_originalCode.comp continuous_fst).sub (continuous_originalCode.comp continuous_snd)
  have hK : IsCompact (range dif) := isCompact_range hc
  have hn : (range dif).Nonempty := ⟨dif (d,e),(d,e),rfl⟩
  obtain ⟨m,⟨⟨a,b⟩,rfl⟩,hmax⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
  have htail : ‖originalCode (drop 16 a)-originalCode (drop 16 b)‖ ≤ ‖dif (a,b)‖ :=
    hmax ⟨(drop 16 a,drop 16 b),rfl⟩
  have hcon := H_sixteen_norm (stable_difference (originalCode_mem_plane (drop 16 a))
    (originalCode_mem_plane (drop 16 b)))
  have hp := partial_difference_norm a b 16 (by decide)
  norm_num at hp
  have hbound : ‖dif (a,b)‖ ≤ 16+(1/9 : ℝ)*‖dif (a,b)‖ := by
    change ‖originalCode a-originalCode b‖ ≤ _
    rw [difference_split a b 16]
    have ha := norm_add_le (originalPartial a 16-originalPartial b 16)
      ((H^[16]) (originalCode (drop 16 a)-originalCode (drop 16 b)))
    change ‖(originalPartial a 16-originalPartial b 16)+
      (H^[16]) (originalCode (drop 16 a)-originalCode (drop 16 b))‖ ≤ _
    exact ha.trans (add_le_add hp (hcon.trans (mul_le_mul_of_nonneg_left htail (by norm_num))))
  have h18 : ‖dif (a,b)‖ ≤ 18 := by linarith
  exact (hmax ⟨(d,e),rfl⟩).trans h18

theorem originalCode_norm (d : Digits) : ‖originalCode d‖ ≤ 18 := by
  simpa only [code_zero,sub_zero] using code_difference_norm d (fun _ => false)

theorem partial_coordinate_variation (d e : Digits) (i : Fin 4) :
    |originalPartial d 32 i-originalPartial e 32 i| ≤ (7/4 : ℝ) := by
  simp only [originalPartial,Finset.sum_apply,← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.range 32,(originalTerm d k i-originalTerm e k i)| ≤
        ∑ k ∈ Finset.range 32,|originalTerm d k i-originalTerm e k i| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range 32)
        (fun k => originalTerm d k i-originalTerm e k i)
    _ ≤ ∑ k ∈ Finset.range 32,|(H^[k]) v i| :=
      Finset.sum_le_sum (fun k _ => term_difference_coordinate d e k i)
    _ = ∑ k : Fin 32,|(H^[k.val]) v i| := (Fin.sum_univ_eq_sum_range _ 32).symm
    _ ≤ ∑ k : Fin 32,initialBound k i := Finset.sum_le_sum (fun k _ => initial_coeff_bound k i)
    _ ≤ 7/4 := initial_sum_bound i

theorem coordinate_oscillation (d e : Digits) (i : Fin 4) :
    |originalCode d i-originalCode e i| < 2 := by
  have hp := partial_coordinate_variation d e i
  have ht := H_thirtytwo_norm (stable_difference (originalCode_mem_plane (drop 32 d))
    (originalCode_mem_plane (drop 32 e)))
  have hb := code_difference_norm (drop 32 d) (drop 32 e)
  have hc := norm_le_pi_norm ((H^[32]) (originalCode (drop 32 d)-originalCode (drop 32 e))) i
  rw [Real.norm_eq_abs] at hc
  have he := congrArg (fun x : R4 => x i) (difference_split d e 32)
  simp only [Pi.sub_apply,Pi.add_apply] at he
  rw [he]
  have ha := abs_add_le (originalPartial d 32 i-originalPartial e 32 i)
    ((H^[32]) (originalCode (drop 32 d)-originalCode (drop 32 e)) i)
  linarith

theorem originalTile_coordinate_oscillation {x y : R4}
    (hx : x ∈ originalTile) (hy : y ∈ originalTile) (i : Fin 4) : |x i-y i|<2 := by
  rcases hx with ⟨d,_,rfl⟩
  rcases hy with ⟨e,_,rfl⟩
  exact coordinate_oscillation d e i

end RauzyN4
