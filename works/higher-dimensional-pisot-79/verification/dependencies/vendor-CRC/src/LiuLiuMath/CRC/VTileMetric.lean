import LiuLiuMath.CRC.VTileWindow
import LiuLiuMath.CRC.VTileWords

/-! # Uniform control of continuous observables inside a repeated patch -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VTile
open Set Filter Topology Suspension
variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}

theorem metric (hv : S.Physical v) {Y : Type} [MetricSpace Y] (g : S.hull → Y)
    (hg : Continuous g) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x y u w' w t,
      S.Reads (S.At v) x u w → S.Reads (S.At v) y w' w →
      R < t → t + R < total S.ℓ w →
      dist (g (v (u+t) x)) (g (v (w'+t) y)) < ε := by
  obtain ⟨k,hk⟩ := arc_window g hg ε he
  obtain ⟨R,hR,cut⟩ := deep_cut S k
  refine ⟨R,hR,?_⟩
  intro x y u w' w t hx hy ht ht'
  obtain ⟨l,r,a,s,rfl,hl,hr,rfl⟩ := cut w t ht ht'
  have hw : l ++ a :: r ≠ [] := by simp
  obtain ⟨z,hz,hzx⟩ := reads_lift hv hx hw
  obtain ⟨z',hz',hzy⟩ := reads_lift hv hy hw
  rw [read_arc hv hz hzx,read_arc hv hz' hzy]
  exact hk _ _ s (read_window hzx hzy hl hr)

end LiuLiuMath.CRC.RealSubstitution.VTile
