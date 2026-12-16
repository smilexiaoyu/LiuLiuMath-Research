import RauzyN4.RelativeInnerStep

/-! Finite relative production, not a supplied trace. A compact early
incompressible boundary is untouched on ONE open neighborhood throughout
the composed finite procedure. All components of each cut are retained. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeInnerTermination
open MixedCoreGoal RelativeInnerCoreGoal RelativeInnerStep
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U:Set E}

theorem exists_relative_terminal
    (hdim:Module.finrank ℝ E=3)(S:Set E)(C:MultiCoreIn U)(hS:Protected S C) :
    ∃(n:ℕ)(T:MultiCoreIn U),
      ActualMixedTrace C T n ∧ T.carrier⊆C.carrier ∧ Protected S T ∧
      InnerIncompressible T ∧
      ∃V:Set E,IsOpen V ∧ S⊆V ∧ T.carrier∩V=C.carrier∩V := by
  have all:∀A:MultiCoreIn U,Protected S A →
      ∃(n:ℕ)(T:MultiCoreIn U),ActualMixedTrace A T n ∧ T.carrier⊆A.carrier ∧
        Protected S T ∧ InnerIncompressible T ∧
        ∃V:Set E,IsOpen V ∧ S⊆V ∧ T.carrier∩V=A.carrier∩V:=by
    intro A
    apply (MixedCoreSaturationCertified.actual_steps_wellFounded (U:=U) hdim).induction A
    intro B ih hB
    by_cases hI:InnerIncompressible B
    · exact ⟨0,B,ActualMixedTrace.refl B,subset_rfl,hB,hI,univ,isOpen_univ,
        subset_univ _,rfl⟩
    · obtain ⟨D,hDB,hsub,hD,V,hV,hSV,hg⟩:=
        exists_step_preserving_protected_surface hdim S B hB hI
      obtain ⟨n,T,htr,hTD,hST,hTI,W,hW,hSW,hw⟩:=ih D hDB hD
      refine ⟨n+1,T,ActualMixedTrace.cons hDB htr,hTD.trans hsub,hST,hTI,
        V∩W,hV.inter hW,subset_inter hSV hSW,?_⟩
      ext x
      constructor
      · rintro ⟨hx,hv,hw'⟩
        have hd: x∈D.carrier:=(hw.subset ⟨hx,hw'⟩).1
        exact ⟨(hg.subset ⟨hd,hv⟩).1,hv,hw'⟩
      · rintro ⟨hx,hv,hw'⟩
        have hd:x∈D.carrier:=(hg.symm.subset ⟨hx,hv⟩).1
        exact ⟨(hw.symm.subset ⟨hd,hw'⟩).1,hv,hw'⟩
  exact all C hS

theorem original_frozen_goal : FrozenRelativeInnerCore (E:=E) := by
  intro U hU hdim S C hS
  obtain ⟨n,T,ht,hTC,hST,hI,V,hV,hSV,hg⟩:=exists_relative_terminal hdim S C hS
  exact ⟨n,T,ht,hTC,hST,hI,
    MixedCoreSaturationCertified.actual_trace_length_add_final_le_initial hdim ht,V,hV,hSV,hg⟩

end RauzyN4.RelativeInnerTermination
