import RauzyN4.OriginalCompactLayersCertified

/-! Frozen actual-object target. Existing controlled domains and original
end-core/label/surface types are retained. The new output must be a sequence
of genuine finite connected exterior-saturated PL three-manifolds, not a
sequence of compact sets or an assumed end compactification. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.CleanEndCoreGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalFiniteTails
set_option autoImplicit false
set_option Elab.async false

def FrozenCleanEndCoreGoal : Prop :=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ∃E:ℕ→EndSurfaceCore O hO p,
      (∀n,(E n).carrier=filledCore O (sequence O hO p hp n).carrier) ∧
      (∀n,(E n).carrier⊆interior (E (n+1)).carrier) ∧
      (∀K:Set SphereThree,IsCompact K → K⊆O → ∃n,K⊆interior (E n).carrier) ∧
      (∀n,Function.Bijective (surfaceIndex (E n))) ∧
      (∀n,filledCore O (E n).carrier=(E n).carrier) ∧
      (∀n i,OriginalFiniteTails.region O (E n).carrier i=
        OriginalFiniteTails.region O (sequence O hO p hp n).carrier i) ∧
      (∀n i,surface (E n) i=surface (sequence O hO p hp n) i)

end RauzyN4.CleanEndCoreGoal
