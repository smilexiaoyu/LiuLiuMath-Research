import LiuLiuMath.CRC.PhysicalUpper

/-! # Power divisibility from the classical tiling factor data -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Set Filter Topology Suspension
variable {A Y G : Type*} [Finite A] [TopologicalSpace Y] [CompactSpace Y]
  [FirstCountableTopology Y] [MetricSpace G] [CompactSpace G]
  {S : RealSubstitution A} {T : S.Charts Y} {D : Phase G} {g : Y → G} {c : ℕ}

/-- If a phase fibre has size at most c and there are c pairwise disjoint
tilings at all substitution levels in a strongly regionally proximal family,
then the persistent width is c. No width or genericity hypothesis is needed. -/
theorem Charts.Factor.width (F : T.Factor D g) (hρ : 1 < S.ρ)
    (prim : Primitive S.σ) (pis : S.Conjugates) (proper : ProperEnds S.σ)
    (hc : 0 < c) (a : G) (small : {x // g x = a} ↪ Fin c)
    (x : Fin c → Y) (align : ∀ i j, T.JointVertex (x i) (x j))
    (disjoint : ∀ i j n u b, T.occ (T.inflate n (x i)) u b →
      T.occ (T.inflate n (x j)) u b → i = j) :
    IsGreatest S.geometry.widths c :=
  ⟨T.lower hc x align disjoint,fun _ h => F.upper hρ prim pis proper a small _ h⟩

theorem phase_power [TopologicalSpace A] [DiscreteTopology A]
    (F : T.Factor D g) (hρ : 1 < S.ρ)
    (prim : Primitive S.σ) (pis : S.Conjugates) (proper : ProperEnds S.σ)
    [Module.Finite ℚ (Cech.H S.hull)]
    (dim : Module.finrank ℚ (Cech.H S.hull) ≤ (minpoly ℤ S.ρ).natDegree)
    (hc : 0 < c) (a : G) (small : {x // g x = a} ↪ Fin c)
    (x : Fin c → Y) (align : ∀ i j, T.JointVertex (x i) (x j))
    (disjoint : ∀ i j n u b, T.occ (T.inflate n (x i)) u b →
      T.occ (T.inflate n (x j)) u b → i = j) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k :=
  S.cech_width_power hc hρ prim proper dim
    (F.width hρ prim pis proper hc a small x align disjoint)

end LiuLiuMath.CRC.RealSubstitution
