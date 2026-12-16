import RauzyN4.FrozenRetainedInnerCoreGoal

/-! The actual old prism cut and all untouched siblings give a connected
boundary-attached deletion of the WHOLE carrier. No selected component is
discarded and no sphere-filling assumption is used in the construction. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.ActualCutRetention
open MixedCoreGoal BoundaryDeletionRetention
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {U:Set E}
local instance (C:MultiCoreIn U)(a:ConnectedComponents C.carrier):
    Finite (connectedComponentComplex C.complex a).faces :=
  (connectedComponentComplex_faces_finite C.complex a).to_subtype

theorem actual_whole_cut_deletion (hdim:Module.finrank ℝ E=3)
    (C T:MultiCoreIn U)(a:ConnectedComponents C.carrier)
    (B:Geometry.SimplicialComplex ℝ E)(hB:B.space=C.carrier\(connectedComponentComplex C.complex a).space)
    (D:Set E)(r:(Fin 3→ℝ)→E)
    (d:InteriorCompressionGoal.ActualInteriorCompressionData (connectedComponentComplex C.complex a) D U r)
    (hnext:T.carrier=d.cut.space∪B.space)
    (hmeet:(d.ball∩frontier C.carrier).Nonempty):Deletion C.carrier T.carrier:=by
  let A:=connectedComponentComplex C.complex a
  have hAC:A.space⊆C.carrier:=ActualCoreComponents.component_subset C.complex a
  have hTA:T.carrier⊆C.carrier:=by
    rw [hnext]
    exact union_subset (d.cut_in_core.trans hAC) (hB.subset.trans sdiff_subset)
  refine ⟨d.ball,d.ball_isPLBall.isConnected,d.ball_isPLBall.closure_interior_of_finrank hdim,
    d.ball_in_core.trans hAC,hTA,?_,?_,hmeet⟩
  · rintro x ⟨hx,hnb⟩
    rw [hnext]
    by_cases ha:x∈A.space
    · exact Or.inl ((d.restoration.symm.subset ha).resolve_right hnb)
    · exact Or.inr (hB.symm.subset ⟨hx,ha⟩)
  · intro x hx
    rcases hnext.subset hx with hc|hb
    · have hcl:d.cut.space⊆closure d.ballᶜ:=by
        rw [d.cut_eq]
        exact closure_mono (fun _ hz=>hz.2)
      have hh:=hcl hc
      rwa [closure_compl] at hh
    · exact fun hi=>(hB.subset hb).2 (d.ball_in_core (interior_subset hi))

end RauzyN4.ActualCutRetention
