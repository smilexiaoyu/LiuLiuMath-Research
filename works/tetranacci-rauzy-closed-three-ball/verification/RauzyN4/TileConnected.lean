import RauzyN4.RootConnected

/-! Connectedness of the actual full tile from its complete binary equation.
No connectedness or ball structure of its interior is assumed. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

def tileChild (b : Bool) : Set R4 := digitMap b '' originalTile

theorem tileChild_subset (b : Bool) : tileChild b ⊆ originalTile := by
  rintro x ⟨y,hy,rfl⟩
  exact binary_step_mem b hy

theorem tileChildren_cover (x : R4) (hx : x ∈ originalTile) : ∃ b : Bool,x ∈ tileChild b := by
  rw [originalTile_binary_equation] at hx
  rcases hx with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem v_mem_tile : v ∈ originalTile := by
  have hh := binary_step_mem true zero_mem_tile
  simpa [digitMap] using hh

theorem iterate_v_mem_tile (n : ℕ) : (H^[n]) v ∈ originalTile := by
  induction n with
  | zero => exact v_mem_tile
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simpa [digitMap] using binary_step_mem false ih

theorem H_quartic_v : (H^[4]) v=v+H v+(H^[2]) v+(H^[3]) v := by
  have hh : counts 4=counts 0+counts 1+counts 2+counts 3 := by decide
  have hp := congrArg proj hh
  simp only [proj_add] at hp
  change P (countR 4)=P (countR 0)+P (countR 1)+P (countR 2)+P (countR 3) at hp
  simpa only [← iterate_v_counts,Function.iterate_zero_apply,Function.iterate_one] using hp

theorem tileChildren_meet : (tileChild false ∩ tileChild true).Nonempty := by
  refine ⟨(H^[4]) v,?_,?_⟩
  · refine ⟨(H^[3]) v,iterate_v_mem_tile 3,?_⟩
    simp [digitMap,Function.iterate_succ_apply']
  · let y := digitMap true (digitMap true v)
    refine ⟨y,binary_step_mem true (binary_step_mem true v_mem_tile),?_⟩
    rw [H_quartic_v]
    simp only [y,digitMap,ite_true,one_smul,H_add,Function.iterate_succ_apply',Function.iterate_zero_apply]
    abel

theorem tile_mixed_child (u v : Set R4) (hc : originalTile ⊆ u ∪ v)
    (hu : (originalTile ∩ u).Nonempty) (hv : (originalTile ∩ v).Nonempty) :
    ∃ b : Bool,(tileChild b ∩ u).Nonempty ∧ (tileChild b ∩ v).Nonempty := by
  by_contra hn
  obtain ⟨x,hx,hxu⟩ := hu
  obtain ⟨y,hy,hyv⟩ := hv
  obtain ⟨a,hxa⟩ := tileChildren_cover x hx
  obtain ⟨b,hyb⟩ := tileChildren_cover y hy
  by_cases he : a=b
  · exact hn ⟨b,⟨x,he ▸ hxa,hxu⟩,⟨y,hyb,hyv⟩⟩
  · have hab : (tileChild a ∩ tileChild b).Nonempty := by
      cases a <;> cases b
      · exact (he rfl).elim
      · exact tileChildren_meet
      · simpa only [inter_comm] using tileChildren_meet
      · exact (he rfl).elim
    obtain ⟨z,hza,hzb⟩ := hab
    rcases hc (tileChild_subset a hza) with hzu|hzv
    · exact hn ⟨b,⟨z,hzb,hzu⟩,⟨y,hyb,hyv⟩⟩
    · exact hn ⟨a,⟨x,hxa,hxu⟩,⟨z,hza,hzv⟩⟩

theorem digitMap_difference (b : Bool) (x y : R4) : digitMap b x-digitMap b y=H (x-y) := by
  simp only [digitMap,H,M_sub,P_sub]
  abel

theorem tile_cross_difference (n : ℕ) (u v : Set R4) (hc : originalTile ⊆ u ∪ v)
    (hu : (originalTile ∩ u).Nonempty) (hv : (originalTile ∩ v).Nonempty) :
    ∃ x ∈ originalTile ∩ u,∃ y ∈ originalTile ∩ v,
      ∃ z ∈ stablePlane,‖z‖ ≤ 18 ∧ x-y=(H^[n]) z := by
  induction n generalizing u v with
  | zero =>
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,hy⟩ := hv
    exact ⟨x,hx,y,hy,x-y,stable_difference (originalTile_subset_plane hx.1)
      (originalTile_subset_plane hy.1),tile_difference_norm hx.1 hy.1,rfl⟩
  | succ n ih =>
    obtain ⟨b,hbu,hbv⟩ := tile_mixed_child u v hc hu hv
    have hc' : originalTile ⊆ digitMap b ⁻¹' u ∪ digitMap b ⁻¹' v := by
      intro x hx
      exact hc (binary_step_mem b hx)
    obtain ⟨x,⟨a,ha,rfl⟩,hax⟩ := hbu
    obtain ⟨y,⟨c,hc,rfl⟩,hcy⟩ := hbv
    obtain ⟨x,hx,y,hy,z,hz,hbound,he⟩ := ih _ _ hc' ⟨a,ha,hax⟩ ⟨c,hc,hcy⟩
    refine ⟨digitMap b x,⟨binary_step_mem b hx.1,hx.2⟩,digitMap b y,
      ⟨binary_step_mem b hy.1,hy.2⟩,z,hz,hbound,?_⟩
    rw [digitMap_difference,he,Function.iterate_succ_apply']

theorem originalTile_isPreconnected : IsPreconnected originalTile := by
  intro u v hu hv hc hU hV
  let cover : Bool → Set R4 := fun b => if b then u else v
  have hopen : ∀ b,IsOpen (cover b) := by intro b; cases b <;> assumption
  have hcov : originalTile ⊆ ⋃ b,cover b := by
    intro x hx
    rcases hc hx with h|h
    · exact mem_iUnion.mpr ⟨true,h⟩
    · exact mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨δ,hδ,hballs⟩ := lebesgue_number_lemma_of_metric originalTile_isCompact hopen hcov
  have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9 : ℝ)|<1)
    simpa using h.mul_const 18
  obtain ⟨n,hn⟩ := (hp.eventually (Iio_mem_nhds hδ)).exists
  obtain ⟨x,hx,y,hy,z,hz,hbound,he⟩ := tile_cross_difference (16*n) u v hc hU hV
  have hxy : dist x y<δ := by
    rw [dist_eq_norm,he]
    exact lt_of_le_of_lt ((H_block_norm n hz).trans
      (mul_le_mul_of_nonneg_left hbound (by positivity))) hn
  obtain ⟨b,hb⟩ := hballs x hx.1
  cases b
  · change Metric.ball x δ ⊆ v at hb
    exact ⟨x,hx.1,hx.2,hb (Metric.mem_ball_self hδ)⟩
  · change Metric.ball x δ ⊆ u at hb
    exact ⟨y,hy.1,hb (by rwa [Metric.mem_ball,dist_comm]),hy.2⟩

theorem originalTile_isConnected : IsConnected originalTile := ⟨⟨0,zero_mem_tile⟩,originalTile_isPreconnected⟩

end RauzyN4
