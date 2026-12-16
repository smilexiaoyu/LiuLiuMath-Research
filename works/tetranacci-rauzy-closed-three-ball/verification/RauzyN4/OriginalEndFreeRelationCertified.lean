import RauzyN4.CyclicOrderRelations
import RauzyN4.OriginalEndFreeRelations
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Actual original-end exact sequence with a free MIXED relation kernel.
The fixed geometric parent remains OriginalClosedEndCarrierCertified.
No connected compact core, finite rank or end compactification is claimed. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalEndFreeRelationCertified
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalLayerPolyhedron OriginalIncompressibleEndSurfaces OriginalTwoSidedReduction
open OriginalEndRelativePresentation OriginalEndFreeRelations OriginalFreeRelationGoal
open OriginalLayerExhaustion OriginalRelativeTwoSidedCertified
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_frozen_goal:FrozenOriginalFreeRelationKernel:=by
  intro O hO p hp C D i b d
  exact ⟨original_normalized_evaluation_surjective C D i b d hp,original_relation_kernel_free C D i b d hp⟩

variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b)

def originalQuotientEquiv (hp:p∉O):
    (Source C D i b d⧸(evaluation C D i b d).ker)≃*EndGroup C D i b d:=
  QuotientGroup.quotientKerEquivOfSurjective (evaluation C D i b d)
    (original_normalized_evaluation_surjective C D i b d hp)

theorem originalQuotientEquiv_value (hp:p∉O)(w:Source C D i b d):
    originalQuotientEquiv C D i b d hp (QuotientGroup.mk w)=evaluation C D i b d w:=rfl

theorem raw_relation_kernel_exact :
    (rawEvaluation C D i b d).ker=(evaluation C D i b d).ker.comap (normalization C D i b d):=
  CyclicNormalizedPresentation.raw_kernel_exact_comap _ _ _

theorem original_normalization_exact_local_relators :
    (normalization C D i b d).ker=
      Subgroup.normalClosure (Set.range (CyclicOrderRelations.orderRelator
        (PieceGroup C D i b d) (supplement C D i b d))) :=
  CyclicOrderRelations.normalization_kernel_finite_order_relators _ _

theorem original_normalization_relators_finite :
    (Set.range (CyclicOrderRelations.orderRelator (PieceGroup C D i b d) (supplement C D i b d))).Finite :=
  CyclicOrderRelations.normalization_relators_finite _ _

theorem original_raw_relation_projects_surjectively :
    Function.Surjective (CyclicNormalizedPresentation.relationNormalization
      (PieceGroup C D i b d) (pieceMap C D i b d) (supplement C D i b d)) :=
  CyclicNormalizedPresentation.relationNormalization_surjective _ _ _

theorem actual_uniform_original_free_relations
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(m:ℕ):
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,
    ∀b:coordinateCarrier (core O hO p hp m) (core O hO p hp k) i,
    ∃d:Reduction (core O hO p hp m) (core O hO p hp k) i b,
      Function.Surjective (evaluation (core O hO p hp m) (core O hO p hp k) i b d) ∧
      IsFreeGroup (evaluation (core O hO p hp m) (core O hO p hp k) i b d).ker:=by
  obtain ⟨n,hmn,hn⟩:=actual_uniform_original_two_sided_reduction O hO p hp m
  refine ⟨n,hmn,?_⟩
  intro k hnk i b
  obtain ⟨d⟩:=hn k hnk i b
  exact ⟨d,original_frozen_goal O hO p hp _ _ i b d⟩

theorem actual_n4_component_free_relations
    (q:ℕ)(A:Finset GlobalPairEmbedding.GCell)(hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (GlobalSafeRemainder.carrier A))(p:SphereThree)
    (hp:p∉R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x)(m:ℕ):
    let O:=R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
    let hO:=actual_component_controlled q A hA x hx
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,
    ∀b:coordinateCarrier (core O hO p hp m) (core O hO p hp k) i,
    ∃d:Reduction (core O hO p hp m) (core O hO p hp k) i b,
      Function.Surjective (evaluation (core O hO p hp m) (core O hO p hp k) i b d) ∧
      IsFreeGroup (evaluation (core O hO p hp m) (core O hO p hp k) i b d).ker:=
  actual_uniform_original_free_relations _ (actual_component_controlled q A hA x hx) p hp m

end RauzyN4.OriginalEndFreeRelationCertified
