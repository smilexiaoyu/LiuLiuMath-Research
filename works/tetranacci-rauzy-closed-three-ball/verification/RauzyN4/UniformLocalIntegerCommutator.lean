import RauzyN4.LocalIntegerHomologyControl

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.UniformLocalIntegerCommutator
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open ControlledGridGoal OriginalDiskReplacement CompactWholeMapHomotopy
open ComponentIntegerFillingGoal ComponentIntegerFillingCertified
open LocalIntegerKernelGoal LocalIntegerHomologyControl SameKernelIntegralBoundary
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- From literal local INTEGER H1 maps, internally produce the actual chain
in the actual target component and contract its ENTIRE inclusion in the SAME
N. The radius precedes every loop, center, original anchor and connector. -/
theorem uniform_small_loop_commutator (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (D : C(ParameterSquare, ↥(closedSide inside ∩ O)))
    (hlocal : ∀ z : ParameterSquare, LocalIntegerH1At (openSide inside ∩ O) (D z : Space3)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ParameterSquare,
      ∀ (b : ↥(openSide inside ∩ O)) (q : Path b b),
        (∀ t, dist (q t : Space3) (D z : Space3) < δ) →
        ∀ (a : ↥(openSide inside ∩ O)) (β : Path a b),
          fundamentalGroupChangeBasepoint β (Path.Homotopic.Quotient.mk q) ∈
            (commutator (localKernel inside O a)).map (localKernel inside O a).subtype := by
  let C : Set Space3 := range (fun z => (D z : Space3))
  have hC : IsCompact C := isCompact_range (continuous_subtype_val.comp D.continuous)
  have hCN : C ⊆ closedSide inside ∩ O := by
    rintro _ ⟨z,rfl⟩
    exact (D z).property
  obtain ⟨ρ,hρ,hclose⟩ := compact_whole_map_homotopy
    (closedSide inside) (closedSide_retraction inside) O hO C hC hCN
  have hClocal : ∀ p ∈ C, LocalIntegerH1At (openSide inside ∩ O) p := by
    rintro _ ⟨z,rfl⟩
    exact hlocal z
  obtain ⟨δ,hδ,hδρ,hzero⟩ := compact_uniform (openSide inside ∩ O) C hC hClocal ρ hρ
  refine ⟨δ,hδ,?_⟩
  intro z b q hq a β
  let A := openSide inside ∩ O
  let B := A ∩ Metric.ball (D z : Space3) δ
  let T := A ∩ Metric.ball (D z : Space3) ρ
  have hb : (b : Space3) ∈ B := by
    refine ⟨b.property,?_⟩
    exact Metric.mem_ball.mpr (by simpa only [q.source] using hq 0)
  let bB : B := ⟨b.val,hb⟩
  let qB : Path bB bB :=
    { toFun := fun t => ⟨q t,(q t).property,hq t⟩
      continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
      source' := by
        apply Subtype.ext
        change (q 0 : Space3) = (b : Space3)
        exact congrArg (fun y : ↥(openSide inside ∩ O) => (y : Space3)) q.source
      target' := by
        apply Subtype.ext
        change (q 1 : Space3) = (b : Space3)
        exact congrArg (fun y : ↥(openSide inside ∩ O) => (y : Space3)) q.target }
  let f : C(B,T) := ballInclusion A (D z : Space3) hδρ
  obtain ⟨d,hd,hcompact⟩ := original_mapped_goal B T f (hzero _ ⟨z,rfl⟩) bB qB
  let P : Set T := pathComponent (f bB)
  letI : PathConnectedSpace P :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponent)
  let xP : P := ⟨f bB,mem_pathComponent_self _⟩
  let qP : Path xP xP := componentLoop (qB.map f.continuous)
  let h : C(P, ↥A) :=
    ⟨fun x => ⟨x.val.val,x.val.property.1⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hdist (x : P) : dist ((localInclusion inside O) (h x) : Space3) (D z : Space3) < ρ :=
    x.val.property.2
  obtain ⟨J,_⟩ := hclose P (ContinuousMap.const P (D z))
    ((localInclusion inside O).comp h) (fun _ => ⟨z,rfl⟩) hdist
  have hnull : ((localInclusion inside O).comp h).Nullhomotopic := ⟨D z,⟨J.symm⟩⟩
  have hm : qP.map h.continuous = q := by ext t; rfl
  have hresult := integral_boundary_in_same_kernel_commutator h (localInclusion inside O)
    hnull xP qP d hd a β
  have he : FundamentalGroup.map h xP (Path.Homotopic.Quotient.mk qP) =
      (Path.Homotopic.Quotient.mk q : FundamentalGroup ↥A b) :=
    congrArg Path.Homotopic.Quotient.mk hm
  rw [he] at hresult
  exact hresult

end RauzyN4.UniformLocalIntegerCommutator
