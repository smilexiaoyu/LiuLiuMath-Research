import LiuLiuMath.CRC.PhysicalRank
import LiuLiuMath.CRC.PhysicalSeparation

/-! # From minimum phase rank to divisibility by a norm power
No choice of a separated fibre or prior local multiplicity formula is required.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.RealSubstitution
open Suspension
variable {A Y G : Type*} [Finite A] [MetricSpace Y] [CompactSpace Y]
  [MetricSpace G] [CompactSpace G]
  {S : RealSubstitution A} {T : S.Charts Y} {D : Phase G} {g : Y → G} {c : ℕ}

/-- Minimal size counts infinite fibres correctly. -/
def Minimum (g : Y → G) (c : ℕ) : Prop :=
  (∀ a, Nonempty (Fin c ↪ {y // g y = a})) ∧
    ∃ a, Nonempty (Fin c ≃ {y // g y = a})

/-- The tiling action, a minimal isometric factor, and the common vertex
consequence of strong regional proximality. -/
structure PhysicalFactor (T : S.Charts Y) (D : Phase G) (g : Y → G) : Prop where
  metric : T.PatchMetric
  moves : ∀ t, Function.Bijective (T.move t)
  infl : ∀ n, Function.Bijective (T.inflate n)
  cont : Continuous g
  equiv : ∀ x t, g (T.move t x) = D.move t (g x)
  respect : ∀ n x y, g (T.inflate n x) = g (T.inflate n y) ↔ g x = g y
  vertex : ∀ x y, g x = g y → T.JointVertex x y

theorem PhysicalFactor.width (F : PhysicalFactor T D g) (hρ : 1 < S.ρ)
    (prim : Primitive S.σ) (pis : S.Conjugates) (proper : ProperEnds S.σ)
    (hc : 0 < c) (minRank : Minimum g c) : IsGreatest S.geometry.widths c := by
  obtain ⟨low,a,⟨e⟩⟩ := minRank
  let x := fun i => (e i).val
  have eq (i : Fin c) : g (x i) = a := (e i).property
  have hx : ListsFibre g x := by
    refine ⟨Subtype.val_injective.comp e.injective,fun i j => (eq i).trans (eq j).symm,?_⟩
    intro i y hy
    obtain ⟨j,hj⟩ := e.surjective ⟨y,hy.trans (eq i)⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  have H := F.metric.factor F.cont F.equiv
  exact H.width hρ prim pis proper hc a e.symm.toEmbedding x
    (fun i j => F.vertex _ _ (hx.2.1 i j))
    (Charts.separated_every_level F.metric H hρ low F.moves F.infl F.respect hx)

theorem minimum_power [TopologicalSpace A] [DiscreteTopology A]
    (F : PhysicalFactor T D g) (hρ : 1 < S.ρ)
    (prim : Primitive S.σ) (pis : S.Conjugates) (proper : ProperEnds S.σ)
    [Module.Finite ℚ (Cech.H S.hull)]
    (dim : Module.finrank ℚ (Cech.H S.hull) ≤ (minpoly ℤ S.ρ).natDegree)
    (hc : 0 < c) (minRank : Minimum g c) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k :=
  S.cech_width_power hc hρ prim proper dim (F.width hρ prim pis proper hc minRank)

end LiuLiuMath.CRC.RealSubstitution
