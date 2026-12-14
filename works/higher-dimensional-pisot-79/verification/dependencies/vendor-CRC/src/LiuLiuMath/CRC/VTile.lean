import LiuLiuMath.CRC.VTileExt
import LiuLiuMath.CRC.VTileLocal
import LiuLiuMath.CRC.VTileMetric
import LiuLiuMath.CRC.VTileMinimal

/-! # Physical charts on the suspension of a real substitution -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VTile
open Set Filter Topology Suspension
variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}

/-- Assemble the physical chart once the inflation map and its patch law are given. -/
def charts (hv : S.Physical v) (prim : Primitive S.σ) (hρ : 1 < S.ρ)
    (inflate : ℕ → S.hull → S.hull)
    (expand : ∀ {x u a}, S.At v x u a → ∀ n, S.Reads (S.At v) (inflate n x)
      (S.ρ^n * u) (blockWord S.σ n a)) : S.Charts S.hull where
  occ := S.At v
  center := center hv
  realizes := realizes v prim hρ
  next := next hv
  unique := unique hv
  lattice := lattice hv
  localMatch := localMatch hv
  move := v.toFun
  moved := moved
  inflate := inflate
  expand := expand

end LiuLiuMath.CRC.RealSubstitution.VTile
