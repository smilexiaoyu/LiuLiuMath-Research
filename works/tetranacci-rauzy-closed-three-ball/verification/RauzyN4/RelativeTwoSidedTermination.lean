import RauzyN4.RelativeOuterStep

/-! A genuine finite relative mixed procedure in the fixed CLOSED side.
One protected original surface and an open neighborhood are retained; all
terminal boundary maps into the carrier and the same-side exterior inject. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeTwoSidedTermination
open MixedCoreGoal RelativeInnerCoreGoal RelativeClosedSideGoal RelativeOuterStep
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V U S:Set E}

theorem exists_relative_terminal (h:ClosedSide V U S)(hdim:Module.finrank ℝ E=3)
    (C:MultiCoreIn U)(hP:Protected S C) :
    ∃(n:ℕ)(T:MultiCoreIn U),ActualMixedTrace C T n ∧ Protected S T ∧
      BiIncompressible hdim T ∧ ∃W:Set E,IsOpen W ∧ S⊆W ∧ T.carrier∩W=C.carrier∩W := by
  have hall:∀A:MultiCoreIn U,Protected S A →
      ∃(n:ℕ)(T:MultiCoreIn U),ActualMixedTrace A T n ∧ Protected S T ∧
        BiIncompressible hdim T ∧ ∃W:Set E,IsOpen W ∧ S⊆W ∧ T.carrier∩W=A.carrier∩W:=by
    intro A
    apply (MixedCoreSaturationCertified.actual_steps_wellFounded (U:=U) hdim).induction A
    intro B ih hB
    by_cases hbi:BiIncompressible hdim B
    · exact ⟨0,B,ActualMixedTrace.refl B,hB,hbi,univ,isOpen_univ,subset_univ _,rfl⟩
    · obtain ⟨D,hDB,hD,W,hW,hSW,hg⟩:=exists_relative_mixed_step h hdim B hB hbi
      obtain ⟨n,T,ht,hT,hbiT,Z,hZ,hSZ,hz⟩:=ih D hDB hD
      refine ⟨n+1,T,ActualMixedTrace.cons hDB ht,hT,hbiT,W∩Z,hW.inter hZ,
        subset_inter hSW hSZ,?_⟩
      ext x
      constructor
      · rintro ⟨hx,hw,hz'⟩
        exact ⟨(hg.subset ⟨(hz.subset ⟨hx,hz'⟩).1,hw⟩).1,hw,hz'⟩
      · rintro ⟨hx,hw,hz'⟩
        exact ⟨(hz.symm.subset ⟨(hg.symm.subset ⟨hx,hw⟩).1,hz'⟩).1,hw,hz'⟩
  exact hall C hP

theorem original_frozen_goal : FrozenRelativeTwoSidedGoal (E:=E) := by
  intro V U S h hdim C hP
  obtain ⟨n,T,ht,hT,hbi,W,hW,hSW,hg⟩:=exists_relative_terminal h hdim C hP
  exact ⟨n,T,ht,hT,hbi,
    MixedCoreSaturationCertified.actual_trace_length_add_final_le_initial hdim ht,W,hW,hSW,hg⟩

end RauzyN4.RelativeTwoSidedTermination
