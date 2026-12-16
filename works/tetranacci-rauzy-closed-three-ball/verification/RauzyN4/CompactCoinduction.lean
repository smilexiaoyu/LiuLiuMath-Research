import RauzyN4.BinaryCarry

/-! Compact coinduction in the ORIGINAL stable plane.
Only the proved 16-step contraction is needed; one-step Euclidean contraction
is neither assumed nor required. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 3000000

theorem compact_H_postfixed_zero {W : Set R4} (hW : IsCompact W)
    (hp : W ⊆ stablePlane) (hs : ∀ x ∈ W,∃ y ∈ W,x=H y) : ∀ x ∈ W,x=0 := by
  have hi (n : ℕ) : ∀ x ∈ W,∃ y ∈ W,x=(H^[n]) y := by
    induction n with
    | zero => intro x hx; exact ⟨x,hx,rfl⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y,hy,hxy⟩ := hs x hx
      obtain ⟨z,hz,hyz⟩ := ih y hy
      refine ⟨z,hz,?_⟩
      rw [Function.iterate_succ_apply']
      exact hxy.trans (congrArg H hyz)
  intro x hx
  obtain ⟨m,hm,hmax⟩ := hW.exists_isMaxOn ⟨x,hx⟩ continuous_norm.continuousOn
  obtain ⟨u,hu,hmu⟩ := hi 16 m hm
  have hM : ‖m‖ ≤ (1/9 : ℝ)*‖m‖ := by
    calc
      ‖m‖ = ‖(H^[16]) u‖ := congrArg norm hmu
      _ ≤ (1/9 : ℝ)*‖u‖ := H_sixteen_norm (hp hu)
      _ ≤ (1/9 : ℝ)*‖m‖ := mul_le_mul_of_nonneg_left (hmax hu) (by norm_num)
  apply norm_eq_zero.mp
  have hxm : ‖x‖ ≤ ‖m‖ := hmax hx
  have hx0 := norm_nonneg x
  linarith

/-- A finite rational-state coding witness yields membership in the unchanged
original tile. All infinite tails are certified by compact coinduction. -/
theorem finite_coding_witness {S : Type*} [Finite S] (p : S → R4) (next : S → S)
    (digit : S → Bool) (hp : ∀ s,p s ∈ stablePlane)
    (he : ∀ s,p s=(if digit s then (1 : ℝ) else 0) • v+H (p (next s))) :
    ∀ s,p s ∈ originalTile := by
  let d : S → Digits := fun s n => digit ((next^[n]) s)
  have hd (s : S) : d s=cons (digit s) (d (next s)) := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change digit ((next^[n+1]) s)=digit ((next^[n]) (next s))
      rw [Function.iterate_succ_apply]
  have hc (s : S) : originalCode (d s)=(if digit s then (1 : ℝ) else 0) • v+
      H (originalCode (d (next s))) := by rw [hd,code_cons]
  let err : S → R4 := fun s => p s-originalCode (d s)
  have hs (s : S) : err s=H (err (next s)) := by
    dsimp only [err]
    have hsub : H (p (next s)-originalCode (d (next s)))=
        H (p (next s))-H (originalCode (d (next s))) := by simp [H,M_sub,P_sub]
    rw [hsub,he s,hc s]
    abel
  have hzero : ∀ x ∈ range err,x=0 := by
    apply compact_H_postfixed_zero (Set.finite_range err).isCompact
    · rintro x ⟨s,rfl⟩
      exact stable_difference (hp s) (originalCode_mem_plane _)
    · rintro x ⟨s,rfl⟩
      exact ⟨err (next s),⟨next s,rfl⟩,hs s⟩
  intro s
  have hh : p s=originalCode (d s) := sub_eq_zero.mp (hzero _ ⟨s,rfl⟩)
  rw [hh]
  exact binary_code_mem_tile _

end RauzyN4
