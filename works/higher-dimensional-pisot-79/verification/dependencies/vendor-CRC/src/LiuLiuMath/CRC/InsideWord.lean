import LiuLiuMath.CRC.ProperModelCRC

/-! # Arbitrarily accurate two-vertex returns inside one supertile -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.Charts
open Set Filter Topology List
variable {A Y : Type} [MetricSpace Y] [CompactSpace Y] {S : RealSubstitution A}
  (T : S.Charts Y) {v : Flow ℝ Y}

omit [CompactSpace Y] in
lemma prefix_at {x : Y} {i : A} (hi : T.occ x 0 i) (n : ℕ) (s : ℝ)
    {p : ℝ} {a : A} (hp : T.occ (T.move s (T.inflate n x)) p a)
    (h : s+p ∈ Ioo 0 (S.ρ^n * S.ℓ i)) :
    ∃ l, l <+: blockWord S.σ n i ∧ s+p = total S.ℓ l := by
  let k : S.lattice × A := (0,i)
  let t := (s+p)/S.ρ^n
  have pos := pow_pos S.positive n
  have hc : S.geometry.Covers t k := by
    change (0 : ℝ) ≤ t ∧ t < (0:ℝ)+S.ℓ i
    rw [zero_add]
    exact ⟨(div_pos h.1 pos).le,(div_lt_iff₀ pos).mpr (by rw [mul_comm];exact h.2)⟩
  have hv : S.ρ^n * t - s ∈ Ico p (p + S.ℓ a) := by
    unfold t
    rw [mul_div_cancel₀ _ pos.ne',add_sub_cancel_left]
    exact ⟨le_rfl,lt_add_of_pos_right _ (S.pos a)⟩
  obtain ⟨j,⟨l,r,he,hj,_⟩,eq,_⟩ := matchInterior (T := T) (p := k) hi hc hp hv
  rw [descendant_word] at he
  refine ⟨l,⟨j.2 :: r,he.symm⟩,?_⟩
  have e : j.1.val = S.ρ^n * k.1.val + total S.ℓ l := by
    rw [← hj,← descendant_pos,← S.lift_total]
    rfl
  change j.1.val = S.ρ^n * 0 + total S.ℓ l at e
  rw [mul_zero,zero_add] at e
  linarith

lemma approx_pairs (hρ : 1 < S.ρ) (act : T.move = v.toFun)
    (minimal : ∀ x, DenseRange (fun t => v t x))
    {x : Y} {a b : A} {u w : ℝ} (ha : T.occ x u a) (hb : T.occ x w b)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ n l r, l <+: blockWord S.σ n a ∧ r <+: blockWord S.σ n a ∧
      |(total S.ℓ l - total S.ℓ r) - (u-w)| < δ := by
  let U := {z | ∃ p, T.occ z p a ∧ |p-u| < δ/2}
  let V := {z | ∃ p, T.occ z p b ∧ |p-w| < δ/2}
  let O := interior (U ∩ V)
  have ox : x ∈ O := mem_interior_iff_mem_nhds.mpr
    (inter_mem (T.localMatch ha _ (half_pos hd)) (T.localMatch hb _ (half_pos hd)))
  let F t := v t ⁻¹' O
  have cover : univ ⊆ ⋃ t, F t := by
    intro y _
    obtain ⟨t,ht⟩ := (minimal y).exists_mem_open isOpen_interior ⟨x,ox⟩
    exact mem_iUnion.mpr ⟨t,ht⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover F
    (fun t => isOpen_interior.preimage (v.continuous_toFun t)) cover
  obtain ⟨R,hR⟩ := (s.finite_toSet.image (fun t : ℝ => |t|)).bddAbove
  obtain ⟨z,hz⟩ := T.realizes a
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hρ).eventually
    (eventually_gt_atTop ((2*(R+|u|+|w|+δ))/S.ℓ a))).exists
  have hn' := (div_lt_iff₀ (S.pos a)).mp hn
  let L := S.ρ^n * S.ℓ a / 2
  obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp (hs (mem_univ (v L (T.inflate n z))))
  have bound := abs_le.mp (hR ⟨t,ht,rfl⟩)
  have oh : T.move (t+L) (T.inflate n z) ∈ O := by rw [act,v.map_add];exact h
  obtain ⟨⟨p,hp,ep⟩,q,hq,eq⟩ := (show T.move (t+L) (T.inflate n z) ∈ U ∩ V from interior_subset oh)
  have el := abs_lt.mp ep
  have er := abs_lt.mp eq
  have hu := abs_le.mp (le_refl |u|)
  have hw := abs_le.mp (le_refl |w|)
  obtain ⟨l,hl,pl⟩ := T.prefix_at hz n _ hp (by unfold L;constructor <;> linarith [abs_nonneg w])
  obtain ⟨r,hr,qr⟩ := T.prefix_at hz n _ hq (by unfold L;constructor <;> linarith [abs_nonneg u])
  refine ⟨n,l,r,hl,hr,?_⟩
  rw [abs_lt]
  constructor <;> linarith

end LiuLiuMath.CRC.RealSubstitution.Charts
