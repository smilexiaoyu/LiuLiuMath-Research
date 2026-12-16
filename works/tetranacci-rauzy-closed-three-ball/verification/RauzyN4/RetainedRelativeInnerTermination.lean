import RauzyN4.RetainedRelativeInnerStep

/-! An actual finite inner compression procedure now carries a NEW
same-filling invariant. It retains the old geometric trace, all cut
components, protected original germ and proved strict cost descent. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RetainedRelativeInnerTermination
open MixedCoreGoal RelativeInnerCoreGoal BoundaryDeletionRetention
open RetainedRelativeInnerStep RetainedInnerCoreGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{U:Set E}

theorem exists_retained_terminal (hdim:Module.finrank ℝ E=3)
    (S:Set E)(C:MultiCoreIn U)(hS:Protected S C):
    ∃(n:ℕ)(T:MultiCoreIn U),ActualMixedTrace C T n ∧ Retains C.carrier T.carrier ∧
      Protected S T ∧ InnerIncompressible T ∧
      ∃V:Set E,IsOpen V ∧ S⊆V ∧ T.carrier∩V=C.carrier∩V:=by
  have hall:∀A:MultiCoreIn U,Protected S A →
      ∃(n:ℕ)(T:MultiCoreIn U),ActualMixedTrace A T n ∧ Retains A.carrier T.carrier ∧
        Protected S T ∧ InnerIncompressible T ∧
        ∃V:Set E,IsOpen V ∧ S⊆V ∧ T.carrier∩V=A.carrier∩V:=by
    intro A
    apply (MixedCoreSaturationCertified.actual_steps_wellFounded (U:=U) hdim).induction A
    intro B ih hB
    by_cases hI:InnerIncompressible B
    · exact ⟨0,B,ActualMixedTrace.refl B,retains_refl _,hB,hI,univ,isOpen_univ,subset_univ _,rfl⟩
    · obtain ⟨D,hDB,hret,hD,V,hV,hSV,hg⟩:=exists_step_retaining_fillings_and_surface hdim S B hB hI
      obtain ⟨n,T,ht,hretT,hST,hIT,W,hW,hSW,hw⟩:=ih D hDB hD
      refine ⟨n+1,T,ActualMixedTrace.cons hDB ht,retains_trans hret hretT,hST,hIT,
        V∩W,hV.inter hW,subset_inter hSV hSW,?_⟩
      ext x
      constructor
      · rintro ⟨hx,hv,hw'⟩
        exact ⟨(hg.subset ⟨(hw.subset ⟨hx,hw'⟩).1,hv⟩).1,hv,hw'⟩
      · rintro ⟨hx,hv,hw'⟩
        exact ⟨(hw.symm.subset ⟨(hg.symm.subset ⟨hx,hv⟩).1,hw'⟩).1,hv,hw'⟩
  exact hall C hS

theorem original_frozen_retention:FrozenRelativeRetainedInnerCore (E:=E):=by
  intro U hdim S C hS
  obtain ⟨n,T,ht,hr,hST,hIT,V,hV,hSV,hg⟩:=exists_retained_terminal hdim S C hS
  exact ⟨n,T,ht,hr,hST,hIT,MixedCoreSaturationCertified.actual_trace_length_add_final_le_initial hdim ht,
    V,hV,hSV,hg⟩

end RauzyN4.RetainedRelativeInnerTermination
