import LiuLiuMath.CRC.RecognizableCRC

/-! # Two neighbouring tiles determine an arbitrarily precise inflated view -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.RealSubstitution
open Set Topology Filter
variable {A Y : Type} [MetricSpace Y] {S : RealSubstitution A} (T : S.Charts Y)

lemma total_join {u w : List A} (l : A → ℝ) :
    total l (u ++ w) = total l u + total l w := by
  induction u with
  | nil => simp [total]
  | cons a u h => rw [List.cons_append,total,h,total,add_assoc]

omit [MetricSpace Y] in
lemma Reads.join {o : Y → ℝ → A → Prop} {x : Y} {p : ℝ} {u w : List A}
    (hu : S.Reads o x p u) (hw : S.Reads o x (p+total S.ℓ u) w) :
    S.Reads o x p (u++w) := by
  intro l r a h
  rcases List.append_eq_append_iff.mp h with ⟨b,rfl,e⟩|⟨b,e,hb⟩
  · rw [total_join,← add_assoc]
    exact hw b r a e
  · cases b with
    | nil =>
      rw [List.append_nil] at e
      subst l
      simpa only [total,add_zero] using hw [] r a (by simpa using hb.symm)
    | cons j b =>
      rw [List.cons_append] at hb
      obtain ⟨rfl,rfl⟩ := List.cons.inj hb
      exact hu l b _ e

namespace Charts

lemma pair_read {x : Y} {p : ℝ} {a b : A} (h : T.occ x p a)
    (k : T.occ x (p+S.ℓ a) b) (n : ℕ) :
    S.Reads T.occ (T.inflate n x) (S.ρ^n*p) (blockWord S.σ n a ++ blockWord S.σ n b) := by
  apply (T.expand h n).join
  rw [physical_block,← mul_add]
  exact T.expand k n

variable [Finite A]
lemma two_tiles (hρ : 1 < S.ρ) (M : T.PatchMetric) (ε : ℝ) (he : 0 < ε) :
    ∃ (n : ℕ) (t : ℝ), ∀ x y u a b, u ≤ 0 → 0 < u + S.ℓ a →
      T.occ x u a → T.occ y u a → T.occ x (u+S.ℓ a) b → T.occ y (u+S.ℓ a) b →
      dist (T.move t (T.inflate n x)) (T.move t (T.inflate n y)) < ε := by
  obtain ⟨R,hR,H⟩ := M ε he
  have h : ∀ᶠ n : ℕ in atTop, ∀ b, 3*R < S.ρ ^ n * S.ℓ b := by
    apply eventually_all.mpr
    intro b
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hρ).eventually
      (eventually_gt_atTop (3*R/S.ℓ b))] with n hn
    exact (div_lt_iff₀ (S.pos b)).mp hn
  obtain ⟨n,hn⟩ := h.exists
  refine ⟨n,2*R,?_⟩
  intro x y u a b hu hv h₁ h₂ h₃ h₄
  have l := mul_nonpos_of_nonneg_of_nonpos (pow_pos S.positive n).le hu
  have r := mul_pos (pow_pos S.positive n) hv
  rw [mul_add] at r
  have e := H _ _ _ _ _ (2*R-S.ρ^n*u)
    (T.pair_read h₁ h₃ n) (T.pair_read h₂ h₄ n)
    (by linarith) (by rw [total_join,physical_block,physical_block];linarith [hn b])
  rwa [add_sub_cancel] at e

end Charts
end LiuLiuMath.CRC.RealSubstitution
