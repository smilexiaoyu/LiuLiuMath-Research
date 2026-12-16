import RauzyN4.BrownRadialFoundation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Finite radial squeezing with an actual fixed inner ball and compact
support. Used twice, by conjugation, to protect an arbitrary compact subset. -/
noncomputable section
open Set Metric Topology Classical
namespace RauzyN4.BrownRadialSqueeze
open BrownRadialFoundation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]

theorem exists_squeeze (K:Set E)(hK:IsCompact K)(a b:ℝ)(ha:0<a)(hab:a<b):
    ∃h:E≃ₜE,∃C:Set E,IsCompact C ∧ EqOn h id Cᶜ ∧
      EqOn h id (closedBall 0 a) ∧ h '' K⊆ball 0 b:=by
  obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0:E)
  let P:ℝ:=max R b+1
  let Q:ℝ:=(a+b)/2
  have haP:a<P:=by dsimp [P];linarith [le_max_right R b]
  have hQP:Q<P:=by dsimp [Q,P];linarith [le_max_right R b]
  have haQ:a<Q:=by dsimp [Q];linarith
  have hQb:Q<b:=by dsimp [Q];linarith
  have hPK:∀x∈K,‖x‖≤P:=by
    intro x hx
    have hh:=mem_closedBall_zero_iff.mp (hR hx)
    dsimp [P];linarith [le_max_left R b]
  obtain ⟨σ,_,_,hσ⟩:=exists_radialBandPush_family (E := E) (b := P+1)
    (P := fun (_ : ℝ × E) => P) (Q := fun (_ : ℝ × E) => Q) ha continuous_const continuous_const
    (fun _=>⟨haP,by linarith⟩) (fun _=>⟨haQ,by linarith⟩)
  refine ⟨σ 0,closedBall 0 (P+1),isCompact_closedBall _ _,?_,?_,?_⟩
  · intro x hx
    rw [(hσ 0 x).1]
    exact radialBandPush_of_le_norm (fun _=>by linarith)
      (le_of_lt (not_le.mp (fun h=>hx (mem_closedBall_zero_iff.mpr h))))
  · intro x hx
    rw [(hσ 0 x).1]
    exact radialBandPush_of_norm_le (fun _=>haP) (mem_closedBall_zero_iff.mp hx)
  · rintro y ⟨x,hx,rfl⟩
    rw [mem_ball_zero_iff,(hσ 0 x).1]
    exact (norm_radialBandPush_le ha (fun _=>⟨haP,by linarith⟩)
      (fun _=>⟨haQ,by linarith⟩) (hPK x hx)).trans_lt hQb

end RauzyN4.BrownRadialSqueeze
