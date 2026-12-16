import RauzyN4.ColouredPairKernelData

/-! Kernel-checked finite certificates interpreted in unchanged original
coloured pair contacts. Positive and negative claims have separate proofs. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Kernel
set_option maxHeartbeats 4000000

/-- Any actual point admits a true successor, so a positive decreasing rank
cannot support a point. No finite-depth picture is used as the set. -/
theorem pair_empty_of_rank_pos (s : StateId) (hs : 0 < rank s) :
    pairSet (state s)=∅ := by
  have aux : ∀ n : ℕ,∀ t : StateId,rank t=n → 0<n →
      ∀ x : R4,x ∉ pairSet (state t) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht hn x hx
      obtain ⟨a,b,hc,y,hy,hxy⟩ := pair_forward (state t) hx
      have hq := pair_child_carry_mem (state t) a b (carryVector_mem t.2.1) ⟨y,hy⟩
      have hd := rank_decreases t a b (by omega) hc hq
      have hchild : y ∈ pairSet (state (successor t a b)) := by
        rwa [successor_spec t a b hq]
      exact ih (rank (successor t a b)) (by omega) (successor t a b) rfl hd.1 y hchild
  apply eq_empty_iff_forall_notMem.mpr
  exact aux (rank s) s rfl hs

theorem proj_zsmul (n : ℤ) (q : Z4) : proj (n • q)=(n : ℝ) • proj q := by
  have he : latticeVec (n • q)=(n : ℝ) • latticeVec q := by
    ext i
    simp [latticeVec,zsmul_eq_mul]
  rw [proj,he,P_smul]
  rfl

def rationalPoint (q : Z4) : R4 := (witnessDenominator : ℝ)⁻¹ • proj q

theorem rationalPoint_plane (q : Z4) : rationalPoint q ∈ stablePlane := by
  change total ((witnessDenominator : ℝ)⁻¹ • proj q)=0
  rw [total_smul,proj,total_P,mul_zero]

theorem rationalPoint_step {q r : Z4} {a : Bool}
    (h : q=(witnessDenominator : ℤ) • digitVector a+integerM r) :
    rationalPoint q=digitMap a (rationalPoint r) := by
  have hn : (witnessDenominator : ℝ) ≠ 0 := by norm_num [witnessDenominator]
  unfold rationalPoint digitMap
  rw [h,proj_add,proj_zsmul,proj_digitVector,proj_integerM,smul_add,smul_smul]
  push_cast
  rw [inv_mul_cancel₀ hn,one_smul,H_smul]

def witnessPoint (k : WitnessId) : R4 := rationalPoint (witnessNum k)

theorem witnessPoint_left_recurrence (k : WitnessId) :
    witnessPoint k=digitMap (edgeDigit (witnessA k)) (witnessPoint (witnessNext k)) :=
  rationalPoint_step (witness_arithmetic k)

theorem witnessPoint_left (k : WitnessId) :
    witnessPoint k ∈ tile (state (witnessState k)).1 := by
  apply finite_coloured_coding_witness witnessPoint witnessNext
    (fun n => (state (witnessState n)).1) witnessA
    (fun n => (witness_edges n).1.1)
  · intro n
    have h := congrArg (fun s : PairState => s.1) (witness_edges n).2
    exact h
  · exact fun n => rationalPoint_plane (witnessNum n)
  · exact witnessPoint_left_recurrence

theorem witnessPoint_right_recurrence (k : WitnessId) :
    witnessPoint k-proj (state (witnessState k)).2.1=
    digitMap (edgeDigit (witnessB k))
      (witnessPoint (witnessNext k)-proj (state (witnessState (witnessNext k))).2.1) := by
  have h := pair_carry_identity (state (witnessState k)) (witnessA k) (witnessB k)
  rw [(witness_edges k).2] at h
  rw [witnessPoint_left_recurrence]
  unfold digitMap
  have hsub : H (witnessPoint (witnessNext k)-proj (state (witnessState (witnessNext k))).2.1)=
      H (witnessPoint (witnessNext k))-H (proj (state (witnessState (witnessNext k))).2.1) := by
    simp [H,M_sub,P_sub]
  rw [hsub]
  have hid : proj (state (witnessState k)).2.1=
      (if edgeDigit (witnessA k) then (1:ℝ) else 0) • v+
      H (proj (state (witnessState (witnessNext k))).2.1)-
      (if edgeDigit (witnessB k) then (1:ℝ) else 0) • v := by rw [← h]; abel
  rw [hid]
  abel

theorem witnessPoint_right (k : WitnessId) :
    witnessPoint k-proj (state (witnessState k)).2.1 ∈ tile (state (witnessState k)).2.2 := by
  apply finite_coloured_coding_witness
    (fun n => witnessPoint n-proj (state (witnessState n)).2.1) witnessNext
    (fun n => (state (witnessState n)).2.2) witnessB
    (fun n => (witness_edges n).1.2)
  · intro n
    exact congrArg (fun s : PairState => s.2.2) (witness_edges n).2
  · intro n
    exact stable_difference (rationalPoint_plane _) (total_P _)
  · exact witnessPoint_right_recurrence

/-- A real point in BOTH prescribed coloured translates, not a graph node. -/
theorem witnessPoint_mem (k : WitnessId) :
    witnessPoint k ∈ pairSet (state (witnessState k)) :=
  ⟨witnessPoint_left k,witnessPoint_right k⟩

theorem pair_nonempty_iff_rank_zero (s : StateId) :
    (pairSet (state s)).Nonempty ↔ rank s=0 := by
  constructor
  · intro h
    by_contra hn
    rw [pair_empty_of_rank_pos s (Nat.pos_of_ne_zero hn)] at h
    exact not_nonempty_empty h
  · intro h
    obtain ⟨k,hk⟩ := (rank_zero_iff_live s).mp h
    refine ⟨witnessPoint (referenceWitness k),?_⟩
    have hm := witnessPoint_mem (referenceWitness k)
    rwa [referenceWitness_state,hk] at hm

end RauzyN4.Coloured.Kernel
