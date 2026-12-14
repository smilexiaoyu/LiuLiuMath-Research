import Mathlib.Topology.UniformSpace.HeineCantor
import LiuLiuMath.CRC.MinFibre
import LiuLiuMath.CRC.BoundaryPhase

/-! # Separation of each minimum fibre from the Baire theorem -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.RealSubstitution.Charts
open Set Filter Topology
variable {A Y G : Type*} [MetricSpace Y] [MetricSpace G] {S : RealSubstitution A}
  {T : S.Charts Y} {D : Phase G} {g : Y → G} {c : ℕ}

/-- Compatibility of the metric with the local tiling topology.
Observe two copies of a patch at the same location inside the patch. -/
def PatchMetric (T : S.Charts Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x y u v w t,
    S.Reads T.occ x u w → S.Reads T.occ y v w → R < t → t + R < total S.ℓ w →
    dist (T.move (u+t) x) (T.move (v+t) y) < ε

variable [CompactSpace Y]
theorem PatchMetric.factor (M : T.PatchMetric) (hg : Continuous g)
    (equiv : ∀ x t, g (T.move t x) = D.move t (g x)) : T.Factor D g := by
  refine ⟨hg,equiv,?_⟩
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg) ε he
  obtain ⟨R,hR,hh⟩ := M δ hd
  refine ⟨3*R,?_⟩
  intro x y u v w hw hx hy
  have e := h (hh _ _ _ _ _ (2*R) hx hy (by linarith) (by linarith))
  rw [equiv,equiv,add_comm u,add_comm v,D.add,D.add,(D.iso _).dist_eq] at e
  exact e

variable [CompactSpace G]
theorem separated_at_zero (M : T.PatchMetric) (F : T.Factor D g)
    (hρ : 1 < S.ρ) (lower : ∀ a, Nonempty (Fin c ↪ {y // g y = a}))
    (moves : ∀ t, Function.Bijective (T.move t))
    (infl : ∀ n, Function.Bijective (T.inflate n))
    (respect : ∀ n x y, g (T.inflate n x) = g (T.inflate n y) ↔ g x = g y)
    {x : Fin c → Y} (hx : ListsFibre g x) (i j : Fin c) (u : ℝ) (b : A)
    (hi : T.occ (x i) u b) (hj : T.occ (x j) u b) : i = j := by
  by_contra ne
  let : Nonempty G := ⟨g (x i)⟩
  obtain ⟨ε,he,z,hz⟩ := spread_open g F.cont lower
  obtain ⟨δ,hd,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨B,visit⟩ := D.uniform_visit z hd
  obtain ⟨R,hR,patch⟩ := M ε he
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((2*B+2*R)/S.ℓ b) hρ
  have long := (div_lt_iff₀ (S.pos b)).mp hm
  let t := (S.ρ^m * S.ℓ b)/2
  obtain ⟨s,hs,hs'⟩ := visit (D.move (S.ρ^m * u + t) (g (T.inflate m (x i))))
  let w := S.ρ^m * u + (t+s)
  have hit : g (T.move w (T.inflate m (x i))) ∈ Spread g c ε := by
    apply hball
    rw [F.translation,Metric.mem_ball,show w = s + (S.ρ^m * u + t) by unfold w;ring,D.add]
    exact hs'
  have hlist := (hx.map _ (infl m) (respect m)).map _ (moves w) (by
    intro a a'
    rw [F.translation,F.translation]
    exact (D.iso w).injective.eq_iff)
  have apart := hlist.separation he i hit i j ne
  have close := patch _ _ _ _ _ (t+s) (T.expand hi m) (T.expand hj m)
    (by unfold t;linarith [(abs_le.mp hs).1])
    (by rw [physical_block];unfold t;linarith [(abs_le.mp hs).2])
  exact apart.not_gt close

theorem separated_every_level (M : T.PatchMetric) (F : T.Factor D g)
    (hρ : 1 < S.ρ) (lower : ∀ a, Nonempty (Fin c ↪ {y // g y = a}))
    (moves : ∀ t, Function.Bijective (T.move t))
    (infl : ∀ n, Function.Bijective (T.inflate n))
    (respect : ∀ n x y, g (T.inflate n x) = g (T.inflate n y) ↔ g x = g y)
    {x : Fin c → Y} (hx : ListsFibre g x) (i j : Fin c) (n : ℕ) (u : ℝ) (b : A)
    (hi : T.occ (T.inflate n (x i)) u b) (hj : T.occ (T.inflate n (x j)) u b) : i = j :=
  separated_at_zero M F hρ lower moves infl respect (hx.map _ (infl n) (respect n))
    i j u b hi hj

end LiuLiuMath.CRC.RealSubstitution.Charts
