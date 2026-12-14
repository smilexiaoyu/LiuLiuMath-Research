import LiuLiuMath.CRC.PhysicalCharts

/-! # Proper starts force all translations by expanded lengths to vanish in phase -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC
open Set Filter Topology

variable {G : Type*} [MetricSpace G]

def Approach (x y : ℕ → G) := Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0)

namespace Approach
variable {x y z : ℕ → G}
lemma refl (x : ℕ → G) : Approach x x := by simp [Approach]
lemma symm (h : Approach x y) : Approach y x := by simpa only [Approach, dist_comm] using h
lemma trans (h : Approach x y) (k : Approach y z) : Approach x z := by
  unfold Approach at *
  have a := h.add k
  rw [zero_add] at a
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (y n) _) a
lemma moved (h : Approach x y) (D : Phase G) (s : ℕ → ℝ) :
    Approach (fun n => D.move (s n) (x n)) (fun n => D.move (s n) (y n)) := by
  simpa only [Approach, (D.iso _).dist_eq] using h
end Approach

lemma Phase.zero_action (D : Phase G) (x : G) : D.move 0 x = x := by
  apply (D.iso 0).injective
  rw [← D.add, zero_add]

namespace RealSubstitution
variable {A Y : Type*} [TopologicalSpace Y] {S : RealSubstitution A}

lemma physical_block (S : RealSubstitution A) (a : A) (n : ℕ) :
    total S.ℓ (blockWord S.σ n a) = S.ρ^n * S.ℓ a := by
  induction n with
  | zero => simp [blockWord,total]
  | succ n ih =>
    have e : blockWord S.σ (n+1) a = (blockWord S.σ n a).flatMap S.σ := by
      exact (Charts.descendant_word (S := S) (0,a) (n+1)).symm.trans
        (congrArg (List.flatMap S.σ) (Charts.descendant_word (S := S) (0,a) n))
    rw [e,← S.lift_total]
    change S.geometry.len (total S.geometry.ℓ ((blockWord S.σ n a).flatMap S.geometry.σ)) = _
    rw [S.geometry.total_flat,S.geometry.scale]
    change S.ρ * S.lattice.subtype (total S.liftLength (blockWord S.σ n a)) = _
    rw [S.lift_total,ih,pow_succ',mul_assoc]

namespace Charts
variable {T : S.Charts Y}

/-- Uniform continuity in tiling charts, expressed by a long common word
and isometric changes of origin. -/
structure Factor (T : S.Charts Y) (D : Phase G) (g : Y → G) : Prop where
  cont : Continuous g
  translation : ∀ x t, g (T.move t x) = D.move t (g x)
  patch : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x y u v w, R < total S.ℓ w →
    S.Reads T.occ x u w → S.Reads T.occ y v w →
    dist (D.move u (g x)) (D.move v (g y)) < ε

namespace Factor
variable {D : Phase G} {g : Y → G} (F : T.Factor D g)
  (hρ : 1 < S.ρ) (proper : ProperEnds S.σ)

include F hρ proper
lemma common {x y : Y} {a b u v} (hx : T.occ x u a) (hy : T.occ y v b) :
    Approach (fun n => D.move (S.ρ^n * u) (g (T.inflate n x)))
      (fun n => D.move (S.ρ^n * v) (g (T.inflate n y))) := by
  obtain ⟨i,_,hi⟩ := proper
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨R,hR⟩ := F.patch ε he
  have large := (tendsto_pow_atTop_atTop_of_one_lt hρ).eventually (eventually_gt_atTop (R/S.ℓ i))
  obtain ⟨N,hN⟩ := eventually_atTop.1 large
  filter_upwards [eventually_ge_atTop (N+1)] with m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have h (x : Y) (a : A) (u : ℝ) (ho : T.occ x u a) :
      S.Reads T.occ (T.inflate (n+1) x) (S.ρ^(n+1) * u) (blockWord S.σ n i) := by
    obtain ⟨w,hw⟩ := (hi a).1
    intro l r c e
    apply T.expand ho (n+1) l (r ++ w.flatMap (blockWord S.σ n)) c
    simp only [blockWord,hw,List.flatMap_cons,e,List.append_assoc,List.cons_append]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  apply hR _ _ _ _ _ _ (h _ _ _ hx) (h _ _ _ hy)
  rw [physical_block]
  exact (div_lt_iff₀ (S.pos i)).mp (hN n (by omega))

lemma based {x y : Y} {a b u} (hx : T.occ x u a) (hy : T.occ y 0 b) :
    Approach (fun n => D.move (S.ρ^n * u) (g (T.inflate n x)))
      (fun n => g (T.inflate n y)) := by
  simpa only [mul_zero,D.zero_action] using F.common hρ proper hx hy

lemma group {y : Y} {b} (hy : T.occ y 0 b) {u : ℝ} (hu : u ∈ S.lattice) :
    Approach (fun n => D.move (S.ρ^n * u) (g (T.inflate n y)))
      (fun n => g (T.inflate n y)) := by
  let z := fun n => g (T.inflate n y)
  change u ∈ AddSubgroup.closure (Set.range S.ℓ) at hu
  induction hu using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨a,rfl⟩ := hu
    obtain ⟨x,hx⟩ := T.realizes a
    obtain ⟨c,hc⟩ := T.next hx
    rw [zero_add] at hc
    have near : Approach (fun n => g (T.inflate n x)) z := by
      simpa only [mul_zero,D.zero_action,z] using F.based hρ proper hx hy
    exact (near.symm.moved D (fun n => S.ρ^n * S.ℓ a)).trans (F.based hρ proper hc hy)
  | zero => simpa only [mul_zero,D.zero_action,z] using Approach.refl z
  | add u v _ _ h k =>
    simpa only [mul_add,D.add] using (k.moved D (fun n => S.ρ^n * u)).trans h
  | neg u _ h =>
    simpa only [mul_neg,← D.add,neg_add_cancel,D.zero_action] using
      (h.moved D (fun n => -(S.ρ^n * u))).symm

lemma near_origin {x y : Y} {a b} {u : S.lattice}
    (hx : T.occ x u.val a) (hy : T.occ y 0 b) :
    Approach (fun n => g (T.inflate n x)) (fun n => g (T.inflate n y)) := by
  have h := (F.based hρ proper hx hy).trans (F.group hρ proper hy u.property).symm
  simpa only [Approach, (D.iso _).dist_eq] using h

lemma near {x y : Y} {a b} {u v : S.lattice}
    (hx : T.occ x u.val a) (hy : T.occ y v.val b) :
    Approach (fun n => g (T.inflate n x)) (fun n => g (T.inflate n y)) := by
  obtain ⟨z,hz⟩ := T.realizes a
  exact (F.near_origin hρ proper hx hz).trans (F.near_origin hρ proper hy hz).symm

end Factor
end Charts
end RealSubstitution
end LiuLiuMath.CRC
