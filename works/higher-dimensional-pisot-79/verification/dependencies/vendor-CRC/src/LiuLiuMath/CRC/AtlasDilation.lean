import LiuLiuMath.CRC.TileAtlas

/-! # Canonical chart expansion and metrization of the physical suspension -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Suspension Set Filter Topology
variable {A B : Type} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {S : RealSubstitution A} {v : Flow ℝ S.hull}

open TopologicalSpace Function

theorem hull_countable [Finite A] (S : RealSubstitution A) : SecondCountableTopology S.hull := by
  let : SecondCountableTopology (Subshift S.σ) := by
    exact Topology.IsInducing.secondCountableTopology
      (f := fun x : Subshift S.σ => x.val) ⟨rfl⟩
  let := metrizableSpaceMetric (Subshift S.σ)
  apply factor_countable (continuous_arc (symbolic S.σ).shift S.physicalRoof)
  intro p
  obtain ⟨x,t,h⟩ := arc_surjective (symbolic S.σ).shift S.physicalRoof p
  exact ⟨(x,t),h⟩

abbrev hullMetric [Finite A] (S : RealSubstitution A) : MetricSpace S.hull := by
  let := S.hull_countable
  exact metrizableSpaceMetric S.hull

structure Dilation (S : RealSubstitution A) (v : Flow ℝ S.hull) where
  f : S.hull → S.hull
  cont : Continuous f
  scale : ∀ t x, f (v t x) = v (S.ρ*t) (f x)
  read : ∀ {x t i}, S.At v x t i → S.Reads (S.At v) (f x) (S.ρ*t) (S.σ i)

namespace Dilation
variable (P : S.Dilation v)

theorem iter_scale (n : ℕ) (t : ℝ) (x : S.hull) :
    P.f^[n] (v t x) = v (S.ρ^n*t) (P.f^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,P.scale,pow_succ',mul_assoc,iterate_succ_apply']

theorem iter_read (n : ℕ) {x t i} (h : S.At v x t i) :
    S.Reads (S.At v) (P.f^[n] x) (S.ρ^n * t) (blockWord S.σ n i) := by
  induction n generalizing x t i with
  | zero =>
    intro l r j he
    rw [blockWord] at he
    cases l with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj he
      simpa only [iterate_zero_apply,total,add_zero,pow_zero,one_mul] using h
    | cons a l => simp at he
  | succ n ih =>
    have aux (w : List A) (u : ℝ) (hw : S.Reads (S.At v) (P.f x) u w) :
        S.Reads (S.At v) (P.f^[n] (P.f x)) (S.ρ^n * u) (w.flatMap (blockWord S.σ n)) := by
      induction w generalizing u with
      | nil => intro l r a e; simp at e
      | cons a w j =>
        rw [List.flatMap_cons]
        apply (ih (read_front hw)).join
        rw [physical_block,← mul_add]
        exact j _ (read_tail hw)
    rw [iterate_succ_apply,pow_succ,mul_assoc,blockWord]
    exact aux _ _ (P.read h)

def charts (H : S.Atlas v) : S.Charts S.hull where
  occ := S.At v
  center := H.center
  realizes := H.realizes
  next := H.next
  unique := H.unique
  lattice := H.lattice
  localMatch := H.localMatch
  move := v.toFun
  moved h := h.moved
  inflate n := P.f^[n]
  expand h n := P.iter_read n h

theorem recognize [Finite A] (H : S.Atlas v) (h : Bijective P.f) (n : ℕ) :
    ∃ p : S.hull ≃ₜ S.hull, (P.charts H).inflate n = p ∧
      ∀ t x, p (v t x) = v (S.ρ^n*t) (p x) := by
  let e := Equiv.ofBijective _ (h.iterate n)
  have c : Continuous e := P.cont.iterate n
  exact ⟨Continuous.homeoOfEquivCompactToT2 c,rfl,P.iter_scale n⟩
end Dilation

end LiuLiuMath.CRC.RealSubstitution
