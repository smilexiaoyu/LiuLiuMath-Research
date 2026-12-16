import RauzyN4.OriginalBallConfinement

/-! First geometric consumption of the terminal sphere-filling input in
this line: the SAME global filling is forced into the SAME labelled open
end, uniformly after one compact anchor. The simply-connected ambient
branch is explicitly separated and remains a distinct obligation. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalTerminalTailFilling
open R148ActualSphereCompactification SphericalCoreDomains
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalFiniteTails FiniteCapDecomposition OriginalSphereConfinementGoal OriginalBallConfinement
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem tail_filling_of_confined (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(hSF:ChartwiseSphereFilling O)(C:EndSurfaceCore O hO p)
    (hconf:AllFillingsConfined O hO p C) : TailSphereFilling O hO p C := by
  intro i S hS hSi
  have hSO:S⊆chartDomain O p:=fun x hx=>(hSi ⟨x,hx,rfl⟩).2
  obtain ⟨B,hBc,hBS,hB,hBO⟩:=hSF p hp S hS hSO
  have hBimage:chartMap p '' B⊆O:=by
    rintro x ⟨y,hy,rfl⟩;exact hBO hy
  refine ⟨B,hBc,hBS,hB,hconf i B hBc hB hBimage ?_⟩
  rwa [hBS]

theorem original_frozen_confinement_goal : FrozenOriginalSphereConfinement := by
  intro O hO p hp b hn
  letI:=hn
  exact one_anchor_for_all_later_fillings O hO p hp b

theorem original_frozen_terminal_filling_goal : FrozenOriginalTerminalTailFilling := by
  intro O hO p hp b hSF
  rcases subsingleton_or_nontrivial (FundamentalGroup O b) with htriv|hnt
  · exact Or.inl htriv
  · right
    letI:=hnt
    obtain ⟨N,hN⟩:=one_anchor_for_all_later_fillings O hO p hp b
    exact ⟨N,fun n hn=>tail_filling_of_confined O hO p hp hSF _ (hN n hn)⟩

theorem actual_uniform_nontrivial_terminal_tails
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (b:O)[Nontrivial (FundamentalGroup O b)](hSF:ChartwiseSphereFilling O) :
    ∃N:ℕ,∀n:ℕ,N≤n →
      AllFillingsConfined O hO p (sequence O hO p hp n) ∧
      TailSphereFilling O hO p (sequence O hO p hp n) := by
  obtain ⟨N,hN⟩:=one_anchor_for_all_later_fillings O hO p hp b
  exact ⟨N,fun n hn=>⟨hN n hn,tail_filling_of_confined O hO p hp hSF _ (hN n hn)⟩⟩

end RauzyN4.OriginalTerminalTailFilling
