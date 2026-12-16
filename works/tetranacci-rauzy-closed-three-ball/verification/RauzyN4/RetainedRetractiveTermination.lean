import RauzyN4.ShrinkingStepRetractions
import RauzyN4.ComponentRetractionComposition

/-! The same actual finite inner-cut producer now carries continuous
component retractions, in addition to literal sphere-filling retention,
root-germ identity and the old cost descent. No geometric surgery is redone. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RetainedRetractiveTermination
open MixedCoreGoal RelativeInnerCoreGoal BoundaryDeletionRetention RetractiveCompressionGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{U:Set E}

theorem produce (hdim:Module.finrank ℝ E=3)(S:Set E)(C:MultiCoreIn U)(hS:Protected S C):
    ∃(n:ℕ)(T:MultiCoreIn U),ActualMixedTrace C T n ∧ Retains C.carrier T.carrier ∧
      ComponentRetractions C T ∧ Protected S T ∧ InnerIncompressible T ∧
      ∃V:Set E,IsOpen V ∧ S⊆V ∧ T.carrier∩V=C.carrier∩V:=by
  have hall:∀A:MultiCoreIn U,Protected S A →
      ∃(n:ℕ)(T:MultiCoreIn U),ActualMixedTrace A T n ∧ Retains A.carrier T.carrier ∧
        ComponentRetractions A T ∧ Protected S T ∧ InnerIncompressible T ∧
        ∃V:Set E,IsOpen V ∧ S⊆V ∧ T.carrier∩V=A.carrier∩V:=by
    intro A
    apply (MixedCoreSaturationCertified.actual_steps_wellFounded (U:=U) hdim).induction A
    intro B ih hB
    by_cases hI:InnerIncompressible B
    · exact ⟨0,B,ActualMixedTrace.refl B,retains_refl _,ComponentRetractionComposition.reflexive B,
        hB,hI,univ,isOpen_univ,subset_univ _,rfl⟩
    · obtain ⟨D,hDB,hret,hD,V,hV,hSV,hg⟩:=
        RetainedRelativeInnerStep.exists_step_retaining_fillings_and_surface hdim S B hB hI
      have hrBD:=ShrinkingStepRetractions.actual_shrinking_step B D hDB hret.1
      obtain ⟨n,T,ht,hretT,hrDT,hST,hIT,W,hW,hSW,hw⟩:=ih D hDB hD
      refine ⟨n+1,T,ActualMixedTrace.cons hDB ht,retains_trans hret hretT,
        ComponentRetractionComposition.transitive hrBD hrDT,hST,hIT,
        V∩W,hV.inter hW,subset_inter hSV hSW,?_⟩
      ext x
      constructor
      · rintro ⟨hx,hv,hw'⟩
        exact ⟨(hg.subset ⟨(hw.subset ⟨hx,hw'⟩).1,hv⟩).1,hv,hw'⟩
      · rintro ⟨hx,hv,hw'⟩
        exact ⟨(hw.symm.subset ⟨(hg.symm.subset ⟨hx,hv⟩).1,hw'⟩).1,hv,hw'⟩
  exact hall C hS

theorem original_frozen_terminal:FrozenRetainedRetractiveTermination (E:=E):=by
  intro U hdim S C hS
  obtain ⟨n,T,ht,hret,hr,hST,hI,V,hV,hSV,hg⟩:=produce hdim S C hS
  exact ⟨n,T,ht,hret,hr,hST,hI,
    MixedCoreSaturationCertified.actual_trace_length_add_final_le_initial hdim ht,V,hV,hSV,hg⟩

theorem produce_retained_record (hdim:Module.finrank ℝ E=3)(S:Set E)(C:MultiCoreIn U)
    (hc:IsConnected C.carrier)(he:C.carrier=U)(hS:Protected S C)(x:C.carrier):
    ∃d:RetainedInnerPresentation.RetainedResult S C x,ComponentRetractions C d.terminal:=by
  obtain ⟨n,T,ht,hret,hr,hST,hI,V,hV,hSV,hg⟩:=produce hdim S C hS
  obtain ⟨d,_,hT⟩:=RetainedCompressionContinuation.package_terminal_data hdim S C hc he x
    n T ht hret hST hI V hV hSV hg
  exact ⟨d,hT.symm ▸ hr⟩

/-- Finish after the SAME supplied first step. Its old retraction and all
literal suffix geometry remain in the new record. -/
theorem finish_given_step (hdim:Module.finrank ℝ E=3)(S:Set E)(C:MultiCoreIn U)
    (hc:IsConnected C.carrier)(he:C.carrier=U)(x:C.carrier)(T:MultiCoreIn U)
    (hstep:ActualComponentMixedStep T C)(hret:Retains C.carrier T.carrier)(hST:Protected S T)
    (V:Set E)(hV:IsOpen V)(hSV:S⊆V)(hg:T.carrier∩V=C.carrier∩V):
    ∃d:RetainedInnerPresentation.RetainedResult S C x,
      ComponentRetractions C d.terminal ∧ ∃n:ℕ,d.steps=n+1 ∧ ActualMixedTrace T d.terminal n:=by
  have hCT:=ShrinkingStepRetractions.actual_shrinking_step C T hstep hret.1
  obtain ⟨n,Z,ht,hretZ,hTZ,hSZ,hIZ,W,hW,hSW,hw⟩:=produce hdim S T hST
  have hCZ:=ComponentRetractionComposition.transitive hCT hTZ
  have heq:Z.carrier∩(V∩W)=C.carrier∩(V∩W):=by
    ext y
    constructor
    · rintro ⟨hy,hv,hw'⟩
      exact ⟨(hg.subset ⟨(hw.subset ⟨hy,hw'⟩).1,hv⟩).1,hv,hw'⟩
    · rintro ⟨hy,hv,hw'⟩
      exact ⟨(hw.symm.subset ⟨(hg.symm.subset ⟨hy,hv⟩).1,hw'⟩).1,hv,hw'⟩
  obtain ⟨d,hdn,hdT⟩:=RetainedCompressionContinuation.package_terminal_data hdim S C hc he x
    (n+1) Z (ActualMixedTrace.cons hstep ht) (retains_trans hret hretZ) hSZ hIZ
    (V∩W) (hV.inter hW) (subset_inter hSV hSW) heq
  exact ⟨d,hdT.symm ▸ hCZ,n,hdn,hdT.symm ▸ ht⟩

end RauzyN4.RetainedRetractiveTermination
