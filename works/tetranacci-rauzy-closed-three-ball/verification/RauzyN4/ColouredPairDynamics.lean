import RauzyN4.ColouredRootCharts
import RauzyN4.Diameter

/-! The certified finite graph denotes complete original coloured contacts.
Every infinite compatible path is evaluated in the actual two colours.
No eventual periodicity is assumed by the infinite-path theorem. -/
noncomputable section
open Set Metric
namespace RauzyN4.Coloured.Kernel
set_option maxHeartbeats 4000000

def LiveBranch (s : StateId) (a b : Fin 7) : Prop :=
  PairCompatible (state s) a b ∧ (pairChild (state s) a b).2.1 ∈ binaryCarries ∧
    rank (successor s a b)=0

instance (s : StateId) (a b : Fin 7) : Decidable (LiveBranch s a b) := by
  unfold LiveBranch
  infer_instance

/-- The finite graph's full family equation is an ORIGINAL-set equality. -/
theorem original_pair_graph_equation (s : StateId) :
    pairSet (state s)=⋃ a : Fin 7,⋃ b : Fin 7,⋃ (_ : LiveBranch s a b),
      digitMap (edgeDigit a) '' pairSet (state (successor s a b)) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨a,b,hc,y,hy,hxy⟩ := pair_forward (state s) hx
    have hq := pair_child_carry_mem (state s) a b (carryVector_mem s.2.1) ⟨y,hy⟩
    have hy' : y ∈ pairSet (state (successor s a b)) := by rwa [successor_spec s a b hq]
    have hr := (pair_nonempty_iff_rank_zero _).mp ⟨y,hy'⟩
    exact mem_iUnion.mpr ⟨a,mem_iUnion₂.mpr ⟨b,⟨hc,hq,hr⟩,y,hy',hxy⟩⟩
  · intro x hx
    obtain ⟨a,hx⟩ := mem_iUnion.mp hx
    obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hx
    rw [successor_spec s a b hb.2.1] at hx
    exact pair_reverse (state s) a b hb.1 hx

/-- A bounded backward orbit under the contracting stable action is zero.
Taking the closure keeps all possible accumulation points in the proof. -/
theorem bounded_H_orbit_zero (z : ℕ → R4) (hb : Bornology.IsBounded (range z))
    (hp : ∀ n,z n ∈ stablePlane) (hstep : ∀ n,z n=H (z (n+1))) : ∀ n,z n=0 := by
  let W := closure (range z)
  have hW : IsCompact W := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hWP : W ⊆ stablePlane := closure_minimal (by rintro x ⟨n,rfl⟩; exact hp n) stablePlane_isClosed
  have hHW : W ⊆ H '' W := by
    apply closure_minimal
    · rintro x ⟨n,rfl⟩
      exact ⟨z (n+1),subset_closure ⟨n+1,rfl⟩,(hstep n).symm⟩
    · exact (hW.image continuous_H).isClosed
  have hz := compact_H_postfixed_zero hW hWP (by
    intro x hx
    obtain ⟨y,hy,he⟩ := hHW hx
    exact ⟨y,hy,he.symm⟩)
  intro n
  exact hz _ (subset_closure ⟨n,rfl⟩)

/-- All compatible infinite graph paths, not just certificate witness cycles,
land in BOTH required original coloured translates. -/
theorem infinite_pair_path_mem (s : ℕ → StateId) (a b : ℕ → Fin 7)
    (hc : ∀ n,PairCompatible (state (s n)) (a n) (b n))
    (ht : ∀ n,pairChild (state (s n)) (a n) (b n)=state (s (n+1))) :
    originalCode (fun n => edgeDigit (a n)) ∈ pairSet (state (s 0)) := by
  let da : Digits := fun n => edgeDigit (a n)
  let db : Digits := fun n => edgeDigit (b n)
  have hca : ∀ n,edgeSource (a n)=(state (s n)).1 := fun n => (hc n).1
  have hcb : ∀ n,edgeSource (b n)=(state (s n)).2.2 := fun n => (hc n).2
  have hta : ∀ n,edgeTarget (a n)=(state (s (n+1))).1 :=
    fun n => congrArg (fun t : PairState => t.1) (ht n)
  have htb : ∀ n,edgeTarget (b n)=(state (s (n+1))).2.2 :=
    fun n => congrArg (fun t : PairState => t.2.2) (ht n)
  have hleft := infinite_path_code_mem (fun n => (state (s n)).1) a hca hta
  have hright := infinite_path_code_mem (fun n => (state (s n)).2.2) b hcb htb
  let z : ℕ → R4 := fun n => originalCode (drop n da)-originalCode (drop n db)-proj (state (s n)).2.1
  have hzP : ∀ n,z n ∈ stablePlane := fun n =>
    stable_difference (stable_difference (originalCode_mem_plane _) (originalCode_mem_plane _)) (total_P _)
  obtain ⟨M,hM⟩ := (Set.finite_range (fun t : StateId => proj (state t).2.1)).isCompact.isBounded.exists_norm_le
  have hzb : Bornology.IsBounded (range z) := by
    apply (Metric.isBounded_closedBall (x := (0:R4)) (r := 18+M)).subset
    rintro x ⟨n,rfl⟩
    change dist (z n) 0≤18+M
    rw [dist_zero_right]
    exact (norm_sub_le _ _).trans (add_le_add (code_difference_norm _ _) (hM _ ⟨s n,rfl⟩))
  have hzs : ∀ n,z n=H (z (n+1)) := by
    intro n
    have hq := pair_carry_identity (state (s n)) (a n) (b n)
    rw [ht n] at hq
    have heq : proj (state (s n)).2.1=
        (if edgeDigit (a n) then (1:ℝ) else 0) • v+H (proj (state (s (n+1))).2.1)-
        (if edgeDigit (b n) then (1:ℝ) else 0) • v := by rw [← hq]; abel
    dsimp only [z]
    rw [code_tail_step da n,code_tail_step db n,heq]
    simp only [H,M_sub,P_sub]
    dsimp only [da,db]
    abel
  have hz0 := bounded_H_orbit_zero z hzb hzP hzs 0
  have hdrop (d : Digits) : drop 0 d=d := by funext n; simp [drop]
  have hid : originalCode da-proj (state (s 0)).2.1=originalCode db := by
    dsimp only [z] at hz0
    rw [hdrop,hdrop] at hz0
    have he := sub_eq_zero.mp hz0
    calc
      _=(originalCode da-originalCode db-proj (state (s 0)).2.1)+originalCode db := by abel
      _=originalCode db := by rw [hz0,zero_add]
  exact ⟨hleft,hid.symm ▸ hright⟩

end RauzyN4.Coloured.Kernel
