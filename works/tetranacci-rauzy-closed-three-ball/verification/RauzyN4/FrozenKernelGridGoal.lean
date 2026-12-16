import RauzyN4.FrozenControlledGridGoal

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.KernelGridGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
open SameKernelCommutatorGoal ControlledGridGoal ControlledEdgeGoal
set_option autoImplicit false
set_option Elab.async false

/-- Horizontal parameter is the original loop, vertical parameter its actual
nullhomotopy in the SAME fixed closed-side local domain. -/
def kernelSquare {inside : Bool} {O : Set Space3}
    {a : ↥(openSide inside ∩ O)} {p : Path a a}
    (H : (p.map (localInclusion inside O).continuous).Homotopy
      (Path.refl (localInclusion inside O a))) :
    C(ParameterSquare, ↥(closedSide inside ∩ O)) :=
  ⟨fun z => H (z.2,z.1), H.continuous.comp continuous_swap⟩

def OriginalKernelGridGoal : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
    ∀ (a : ↥(openSide inside ∩ O))
      (g : FundamentalGroup ↥(openSide inside ∩ O) a),
      g ∈ localKernel inside O a →
      ∀ ε : ℝ, 0 < ε →
      ∃ p : Path a a, (Path.Homotopic.Quotient.mk p :
          FundamentalGroup ↥(openSide inside ∩ O) a) = g ∧
      ∃ H : (p.map (localInclusion inside O).continuous).Homotopy
          (Path.refl (localInclusion inside O a)),
      ∃ n : ℕ, 0 < n ∧
        (∀ (i j : Fin n) (z : ParameterSquare), z ∈ cell n i j →
          dist (kernelSquare H z : Space3)
            (kernelSquare H (position (i.castSucc,j.castSucc)) : Space3) < ε) ∧
        Nonempty (EdgeReplacement (openSide inside ∩ O)
          (fun v : Vertices n => (kernelSquare H (position v) : Space3))
          edgeSource edgeTarget
          (fun e => (parameterEdge e).map (ambientSquare inside O (kernelSquare H)).continuous)
          (boundaryVertices n) (boundaryEdges n) ε)

end RauzyN4.KernelGridGoal
