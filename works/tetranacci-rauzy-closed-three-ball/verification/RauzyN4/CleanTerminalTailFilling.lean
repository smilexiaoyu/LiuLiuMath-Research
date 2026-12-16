import RauzyN4.OriginalTerminalTailFilling

/-! The earlier clean-core construction is retained exactly. Filling its
compact cavities changes neither labelled tail, so the new sphere filling
confinement transfers to the already accepted clean PL exhaustion. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.CleanTerminalTailFilling
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalCleanEndExhaustion OriginalComplementComponents OriginalFiniteTails
open OriginalSphereConfinementGoal OriginalTerminalTailFilling FiniteCapDecomposition
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem confinement_clean (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)
    (hp:p∉O)(C:EndSurfaceCore O hO p)(h:AllFillingsConfined O hO p C) :
    AllFillingsConfined O hO p (clean C hp) := by
  intro i B hBc hB hBO hfr
  rw [clean_tail] at hfr ⊢
  exact h i B hBc hB hBO hfr

theorem filling_clean (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)
    (hp:p∉O)(C:EndSurfaceCore O hO p)(h:TailSphereFilling O hO p C) :
    TailSphereFilling O hO p (clean C hp) := by
  intro i S hS hfr
  rw [clean_tail] at hfr
  obtain ⟨B,hB,hBS,hPL,hBi⟩:=h i S hS hfr
  refine ⟨B,hB,hBS,hPL,?_⟩
  rwa [clean_tail]

theorem actual_clean_uniform_terminal_tails
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (b:O)[Nontrivial (FundamentalGroup O b)](hSF:ChartwiseSphereFilling O) :
    ∃N:ℕ,∀n:ℕ,N≤n →
      AllFillingsConfined O hO p (cleanSequence O hO p hp n) ∧
      TailSphereFilling O hO p (cleanSequence O hO p hp n) := by
  obtain ⟨N,hN⟩:=actual_uniform_nontrivial_terminal_tails O hO p hp b hSF
  exact ⟨N,fun n hn=>⟨confinement_clean O hO p hp _ (hN n hn).1,
    filling_clean O hO p hp _ (hN n hn).2⟩⟩

end RauzyN4.CleanTerminalTailFilling
