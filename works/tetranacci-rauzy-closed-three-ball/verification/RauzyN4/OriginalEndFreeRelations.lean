import RauzyN4.FrozenOriginalFreeRelationGoal
import RauzyN4.FaithfulCoproductKernelFree

/-! A relative presentation of the actual original end with a FREE mixed
relation kernel. Neither finite normal generation, finite rank, nor
vanishing of this kernel is asserted. Original local perfect kernels are
different objects and are not silently substituted for this kernel. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalEndFreeRelations
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalLayerPolyhedron OriginalIncompressibleEndSurfaces OriginalTwoSidedReduction
open OriginalEndRelativePresentation FaithfulOriginalEndGenerators
open MixedTraceCarriedLoops MixedTraceComponentSources RelativeInnerPresentation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b)

theorem actual_generators_eq :
    OrdinarySourcePresentation.generators (PieceGroup C D i b d) (pieceMap C D i b d)
      (supplement C D i b d)=
    (toEnd C D i b d) '' generators d.data.terminal _ d.data.anchors d.data.connectors d.data.loops := by
  ext g
  constructor
  · rintro (⟨a,v,rfl⟩|⟨j,rfl⟩)
    · exact ⟨transportedMap (componentToAmbient d.data.terminal a) (d.data.anchors a)
        (d.data.connectors a) v,Or.inl ⟨a,v,rfl⟩,rfl⟩
    · exact ⟨d.data.loops.get j,Or.inr (List.get_mem _ j),rfl⟩
  · rintro ⟨g,hg,rfl⟩
    rcases hg with ⟨a,v,hv⟩|hg
    · exact Or.inl ⟨a,v,congrArg (toEnd C D i b d) hv⟩
    · obtain ⟨j,hj⟩:=List.mem_iff_get.mp hg
      exact Or.inr ⟨j,congrArg (toEnd C D i b d) hj⟩

theorem original_normalized_evaluation_surjective (hp:p∉O):
    Function.Surjective (evaluation C D i b d) := by
  apply CyclicNormalizedPresentation.evaluation_surjective
  rw [actual_generators_eq]
  exact original_end_generation C D hp i b d

theorem original_relation_kernel_free (hp:p∉O):IsFreeGroup (evaluation C D i b d).ker :=
  FaithfulCoproductKernelFree.kernel_isFree
    (CyclicNormalizedPresentation.factorMap (PieceGroup C D i b d)
      (pieceMap C D i b d) (supplement C D i b d))
    (CyclicNormalizedPresentation.factorMap_injective _ _ _ (original_factor_injective C D i b d hp))

def original_relation_code:(evaluation C D i b d).ker→*
    FaithfulFactorCocycle.FreeTarget (PieceIndex C D i b d⊕Fin d.data.loops.length) (EndGroup C D i b d):=
  FaithfulCoproductKernelFree.kernelCode
    (CyclicNormalizedPresentation.factorMap (PieceGroup C D i b d)
      (pieceMap C D i b d) (supplement C D i b d))

theorem original_relation_code_injective (hp:p∉O):
    Function.Injective (original_relation_code C D i b d) :=
  FaithfulCoproductKernelFree.kernelCode_injective _
    (CyclicNormalizedPresentation.factorMap_injective _ _ _ (original_factor_injective C D i b d hp))

theorem original_component_relations_not_lost (hp:p∉O)(a:PieceIndex C D i b d)
    (g:PieceGroup C D i b d a) :
    pieceOf C D i b d a g∈(evaluation C D i b d).ker ↔ g=1 := by
  change originalFactorMap C D i b d a g=1 ↔ g=1
  constructor
  · intro h;exact original_factor_injective C D i b d hp a (h.trans (map_one _).symm)
  · intro h;rw [h,map_one]

theorem actual_relation_kernel_noPerfect (hp:p∉O):
    EndImageFillingGoal.NoPerfectSubgroups (evaluation C D i b d).ker := by
  letI:=original_relation_kernel_free C D i b d hp
  exact FreeTargetImageDetection.noPerfectSubgroups_of_free _

end RauzyN4.OriginalEndFreeRelations
