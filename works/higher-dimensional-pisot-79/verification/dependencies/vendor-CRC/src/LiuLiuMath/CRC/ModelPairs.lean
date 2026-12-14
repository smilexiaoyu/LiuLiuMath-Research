import LiuLiuMath.CRC.InsideWord

/-! # Minimality forces the legal-pair condition -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.Charts
open Set Filter Topology List
variable {A Y : Type} [MetricSpace Y] [CompactSpace Y] [Finite A] {S : RealSubstitution A}
  (T : S.Charts Y) {v : Flow ℝ Y}

theorem model_pairs (hρ : 1 < S.ρ) (prim : Primitive S.σ) (pis : S.Conjugates)
    (act : T.move = v.toFun) (minimal : ∀ x, DenseRange (fun t => v t x)) :
    T.LegalPairs := by
  intro x u a w b ha hb
  let M := S.lengthAction a
  let J := M.pisotInternal prim pis
  let P : Patch S.lattice A 1 := fun _ => (0,[a])
  let k : S.lattice × A := (0,a)
  have eq (n : ℕ) : M.level n P 0 = S.geometry.descendants k n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : M.level (n+1) P = M.expand (M.level n P) := Function.iterate_succ_apply' _ _ _
      rw [h,Tiles.expand,ih,Geometry.descendants]
      rfl
  obtain ⟨R,hR⟩ := J.uniform P
  have bound (n : ℕ) (l : List A) (hl : l <+: blockWord S.σ n a) :
      J.size (total S.liftLength l) ≤ R := by
    have h := hR n 0 l
    have z : (S.geometry.descendants k n).1 = 0 := by
      apply Subtype.ext
      rw [descendant_pos]
      change S.ρ ^ n * (0:ℝ) = 0
      rw [mul_zero]
    rw [eq,z,zero_add,descendant_word] at h
    exact h hl
  let d : S.lattice := ⟨u-w,T.lattice ha hb⟩
  let C := R+R+J.size d
  let F := {e : S.lattice | |M.D.len e| < 1 ∧ J.size e ≤ C}
  have hf : (M.D.len '' F \ {0}).Finite := ((J.finite C).image M.D.len).sdiff
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp
    (hf.isClosed.isOpen_compl.mem_nhds (show (0:ℝ) ∈ (M.D.len '' F \ {0})ᶜ by simp))
  obtain ⟨n,l,r,hl,hr,h⟩ := T.approx_pairs hρ act minimal ha hb _ (lt_min one_pos hd)
  refine ⟨a,n,l,r,hl,hr,?_⟩
  by_contra ne
  have ho := hδ (show total S.ℓ l-total S.ℓ r-(u-w) ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (lt_min_iff.mp h).2)
  apply ho
  refine ⟨?_,sub_ne_zero.mpr (Ne.symm ne)⟩
  rw [← S.lift_total,← S.lift_total]
  refine ⟨total S.liftLength l - total S.liftLength r - d,⟨?_,?_⟩,rfl⟩
  · rw [← S.lift_total,← S.lift_total] at h
    exact (lt_min_iff.mp h).1
  · exact (J.sub _ _).trans (add_le_add
      ((J.sub _ _).trans (add_le_add (bound _ _ hl) (bound _ _ hr))) le_rfl)

end LiuLiuMath.CRC.RealSubstitution.Charts
