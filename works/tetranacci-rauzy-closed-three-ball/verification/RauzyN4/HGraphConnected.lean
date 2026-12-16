import RauzyN4.RootConnected
import RauzyN4.GraphDirectedComparison

/-! Connectedness of finite original H-affine systems from exact child cover
and positive spanning-tree intersections. No child is assumed connected. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.HConnected
set_option maxHeartbeats 4000000
variable {S : Type*} [Fintype S]

structure Data (S : Type*) where
  K : S → Set R4
  compact : ∀ s,IsCompact (K s)
  nonempty : ∀ s,(K s).Nonempty
  plane : ∀ s,K s ⊆ stablePlane
  bound : ∀ s,∀ x ∈ K s,∀ y ∈ K s,‖x-y‖ ≤ 18
  target : S → Fin 5 → S
  label : S → Fin 5 → Z4
  equation : ∀ s,K s=⋃ j : Fin 5,branchAffine (label s j) '' K (target s j)
  previous : S → Fin 4 → Fin 5
  previous_lt : ∀ s k,(previous s k).val<k.val+1
  joins : ∀ s k,(branchAffine (label s (previous s k)) '' K (target s (previous s k)) ∩
    branchAffine (label s k.succ) '' K (target s k.succ)).Nonempty

variable (D : Data S)
def child (s : S) (j : Fin 5) : Set R4 := branchAffine (D.label s j) '' D.K (D.target s j)

theorem child_subset (s : S) (j : Fin 5) : child D s j ⊆ D.K s := by
  intro x hx
  rw [D.equation]
  exact mem_iUnion.mpr ⟨j,hx⟩

theorem child_cover (s : S) {x : R4} (hx : x ∈ D.K s) : ∃ j : Fin 5,x ∈ child D s j := by
  rw [D.equation] at hx
  exact mem_iUnion.mp hx

theorem mixed_child (s : S) (u v : Set R4) (hc : D.K s ⊆ u ∪ v)
    (hu : (D.K s ∩ u).Nonempty) (hv : (D.K s ∩ v).Nonempty) :
    ∃ j : Fin 5,(child D s j ∩ u).Nonempty ∧ (child D s j ∩ v).Nonempty := by
  by_contra hn
  have propagate (U V : Set R4) (hcover : D.K s ⊆ U ∪ V)
      (hbad : ∀ j,¬((child D s j ∩ U).Nonempty ∧ (child D s j ∩ V).Nonempty))
      (h0 : (child D s 0 ∩ U).Nonempty) : ∀ j,(child D s j ∩ U).Nonempty := by
    have pure (j : Fin 5) (hj : (child D s j ∩ U).Nonempty) : child D s j ⊆ U := by
      intro x hx
      rcases hcover (child_subset D s j hx) with hxU|hxV
      · exact hxU
      · exact (hbad j ⟨hj,⟨x,hx,hxV⟩⟩).elim
    have all : ∀ n : ℕ,∀ j : Fin 5,j.val=n → (child D s j ∩ U).Nonempty := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro j hj
        by_cases hz : j.val=0
        · have hj0 : j=0 := Fin.ext hz
          rwa [hj0]
        · let k : Fin 4 := ⟨j.val-1,by have := j.isLt; omega⟩
          have hjk : k.succ=j := by apply Fin.ext; dsimp [k]; omega
          have hlt : (D.previous s k).val<n := by
            have h := D.previous_lt s k
            have he : k.val+1=n := by dsimp [k]; omega
            exact h.trans_eq he
          have hp := ih (D.previous s k).val hlt (D.previous s k) rfl
          obtain ⟨x,hxp,hxj⟩ := D.joins s k
          rw [hjk] at hxj
          exact ⟨x,hxj,pure _ hp hxp⟩
    exact fun j => all j.val j rfl
  have hbad (j : Fin 5) := fun h => hn ⟨j,h⟩
  obtain ⟨z,hz⟩ := (D.nonempty (D.target s 0)).image (branchAffine (D.label s 0))
  rcases hc (child_subset D s 0 hz) with hzu|hzv
  · have h := propagate u v hc hbad ⟨z,hz,hzu⟩
    obtain ⟨x,hx,hxv⟩ := hv
    obtain ⟨j,hj⟩ := child_cover D s hx
    exact hn ⟨j,h j,⟨x,hj,hxv⟩⟩
  · have h := propagate v u (by simpa only [union_comm] using hc)
      (fun j hh => hbad j ⟨hh.2,hh.1⟩) ⟨z,hz,hzv⟩
    obtain ⟨x,hx,hxu⟩ := hu
    obtain ⟨j,hj⟩ := child_cover D s hx
    exact hn ⟨j,⟨x,hj,hxu⟩,h j⟩

theorem cross_difference (n : ℕ) (s : S) (u v : Set R4) (hc : D.K s ⊆ u ∪ v)
    (hu : (D.K s ∩ u).Nonempty) (hv : (D.K s ∩ v).Nonempty) :
    ∃ x ∈ D.K s ∩ u,∃ y ∈ D.K s ∩ v,∃ z ∈ stablePlane,‖z‖ ≤ 18 ∧ x-y=(H^[n]) z := by
  induction n generalizing s u v with
  | zero =>
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,hy⟩ := hv
    exact ⟨x,hx,y,hy,x-y,stable_difference (D.plane s hx.1) (D.plane s hy.1),D.bound s x hx.1 y hy.1,rfl⟩
  | succ n ih =>
    obtain ⟨j,hju,hjv⟩ := mixed_child D s u v hc hu hv
    let F := branchAffine (D.label s j)
    have hc' : D.K (D.target s j) ⊆ F ⁻¹' u ∪ F ⁻¹' v := by
      intro x hx
      exact hc (child_subset D s j ⟨x,hx,rfl⟩)
    obtain ⟨_,⟨a,ha,rfl⟩,hau⟩ := hju
    obtain ⟨_,⟨b,hb,rfl⟩,hbv⟩ := hjv
    obtain ⟨x,hx,y,hy,z,hz,hbound,he⟩ := ih (D.target s j) _ _ hc' ⟨a,ha,hau⟩ ⟨b,hb,hbv⟩
    refine ⟨F x,⟨child_subset D s j ⟨x,hx.1,rfl⟩,hx.2⟩,F y,
      ⟨child_subset D s j ⟨y,hy.1,rfl⟩,hy.2⟩,z,hz,hbound,?_⟩
    rw [branchAffine_difference,he,Function.iterate_succ_apply']

theorem K_connected (s : S) : IsConnected (D.K s) := by
  refine ⟨D.nonempty s,?_⟩
  intro u v hu hv hc hU hV
  let cover : Bool → Set R4 := fun b => if b then u else v
  have hopen : ∀ b,IsOpen (cover b) := by intro b; cases b <;> assumption
  have hcov : D.K s ⊆ ⋃ b,cover b := by
    intro x hx
    rcases hc hx with h|h
    · exact mem_iUnion.mpr ⟨true,h⟩
    · exact mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨δ,hδ,hballs⟩ := lebesgue_number_lemma_of_metric (D.compact s) hopen hcov
  have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9 : ℝ)|<1)
    simpa using h.mul_const 18
  obtain ⟨n,hn⟩ := (hp.eventually (Iio_mem_nhds hδ)).exists
  obtain ⟨x,hx,y,hy,z,hz,hbound,he⟩ := cross_difference D (16*n) s u v hc hU hV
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

end RauzyN4.HConnected
