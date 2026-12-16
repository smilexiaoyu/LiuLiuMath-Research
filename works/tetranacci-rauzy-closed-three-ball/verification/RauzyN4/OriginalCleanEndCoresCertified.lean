import RauzyN4.FrozenCleanEndCoreGoal
import RauzyN4.OriginalCleanEndExhaustion

/-! Verified original-domain production, not an assumed clean exhaustion.
TerminalCompletion and Bing are deliberately not inputs to these results. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCleanEndCoresCertified
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFiniteTails OriginalSurfaceCoreExhaustion
open OriginalCleanCoreGeometry OriginalCleanEndExhaustion CleanEndCoreGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
local instance : DecidableEq R3Coordinates := Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

theorem original_frozen_clean_end_core_goal : FrozenCleanEndCoreGoal := by
  intro O hO p hp
  refine ⟨cleanSequence O hO p hp,cleanSequence_carrier O hO p hp,
    cleanSequence_nested O hO p hp,cleanSequence_cofinal O hO p hp,?_,?_,?_,?_⟩
  · intro n;exact clean_boundary_bijective _ hp
  · intro n;exact clean_filling_fixed _ hp
  · intro n i;exact clean_region _ hp i
  · intro n i;exact clean_surface _ hp i

theorem actual_cofinal_clean_core (O:Set SphereThree) (hO:ControlledDomain O)
    (p:SphereThree) (hp:p∉O) (Q:Set SphereThree) (hQ:IsCompact Q) (hQO:Q⊆O) :
    ∃C:EndSurfaceCore O hO p,Q⊆interior C.carrier ∧
      Function.Bijective (surfaceIndex C) ∧ filledCore O C.carrier=C.carrier := by
  obtain ⟨C,hC⟩:=exists_cofinal_end_surface_core O hO p hp Q hQ hQO
  refine ⟨clean C hp,?_,clean_boundary_bijective C hp,clean_filling_fixed C hp⟩
  rw [clean_carrier]
  exact hC.trans (interior_mono (core_in_filled C))

theorem actual_all_boundary_components_counted (O:Set SphereThree) (hO:ControlledDomain O)
    (p:SphereThree) (hp:p∉O) (n:ℕ) :
    Nat.card (ConnectedComponents (boundaryComplex 3 (cleanSequence O hO p hp n).complex).space)=
      Nat.card (Index O) :=
  (Nat.card_congr (Equiv.ofBijective (surfaceIndex (cleanSequence O hO p hp n))
    (clean_boundary_bijective _ hp))).symm

theorem no_unlabelled_ambient_components (O:Set SphereThree) (hO:ControlledDomain O)
    (p:SphereThree) (hp:p∉O) (n:ℕ) (x:SphereThree)
    (hx:x∉(cleanSequence O hO p hp n).carrier) :
    ∃i:Index O,connectedComponentIn ((cleanSequence O hO p hp n).carrier)ᶜ x=
      OriginalFiniteTails.region O (cleanSequence O hO p hp n).carrier i := by
  have hfix:=clean_filling_fixed (sequence O hO p hp n) hp
  have hx':x∈⋃i:Index O,OriginalFiniteTails.region O (cleanSequence O hO p hp n).carrier i:=by
    by_contra hn
    have hh:x∈filledCore O (cleanSequence O hO p hp n).carrier:=hn
    exact hx (hfix.subset hh)
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx'
  exact ⟨i,(connectedComponentIn_eq hi).symm⟩

theorem no_compact_cavity_left (O:Set SphereThree) (hO:ControlledDomain O)
    (p:SphereThree) (hp:p∉O) (n:ℕ) (x:SphereThree)
    (hx:x∉(cleanSequence O hO p hp n).carrier) :
    ¬ closure (connectedComponentIn ((cleanSequence O hO p hp n).carrier)ᶜ x)⊆O := by
  letI:=actualComplementFinite O hO
  obtain ⟨i,hi⟩:=no_unlabelled_ambient_components O hO p hp n x hx
  rw [hi]
  intro hc
  apply (representative O i).property
  apply hc
  exact subset_closure (mem_connectedComponentIn
    (representative_outside_core O _ (cleanSequence O hO p hp n).inside i))

theorem actual_n4_component_clean_exhaustion
    (q:ℕ) (A:Finset GlobalPairEmbedding.GCell) (hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)
    (x:stablePlane) (hx:x∈interior (GlobalSafeRemainder.carrier A))
    (p:SphereThree)
    (hp:p∉R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x) :
    let O:=R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
    let hO:=actual_component_controlled q A hA x hx
    ∃E:ℕ→EndSurfaceCore O hO p,
      (∀n,(E n).carrier⊆interior (E (n+1)).carrier) ∧
      (∀K:Set SphereThree,IsCompact K → K⊆O → ∃n,K⊆interior (E n).carrier) ∧
      (∀n,Function.Bijective (surfaceIndex (E n))) ∧
      (∀n,filledCore O (E n).carrier=(E n).carrier) := by
  dsimp only
  let O:=R148ActualSphereCompactification.planeToSphere ''
    pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
  let hO:=actual_component_controlled q A hA x hx
  obtain ⟨E,_,hn,hc,hb,hf,_,_⟩:=original_frozen_clean_end_core_goal O hO p hp
  exact ⟨E,hn,hc,hb,hf⟩

end RauzyN4.OriginalCleanEndCoresCertified
