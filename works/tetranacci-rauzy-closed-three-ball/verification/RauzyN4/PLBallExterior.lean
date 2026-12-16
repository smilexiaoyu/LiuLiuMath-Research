import RauzyN4.WholeExteriorInjection

/-! Sphere boundary groups are trivial, so removing an actual finite PL
ball preserves injectivity of the full ORIGINAL exterior group into the
open ambient. No annulus/product or monotone-union theorem is invoked. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PLBallExterior
open MixedCoreGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {U:Set E}

theorem boundary_component_subsingleton (C:MultiCoreIn U)(hB:IsPLBall 3 C.carrier)
    (j:ConnectedComponents (boundaryComplex 3 C.complex).space)
    (x:(connectedComponentComplex (boundaryComplex 3 C.complex) j).space):
    Subsingleton (FundamentalGroup (connectedComponentComplex (boundaryComplex 3 C.complex) j).space x):=by
  let L:=boundaryComplex 3 C.complex
  letI:Finite L.faces:=(boundaryComplex_faces_finite 3 C.complex).to_subtype
  have hs:IsPLSphere 2 L.space:=isPLSphere_boundaryComplex_space_of_isPLBall C.complex hB
  letI:SimplyConnectedSpace L.space:=hs.twoSimplyConnectedSpace
  let hsub:=ActualCoreComponents.component_subset L j
  let f:C((connectedComponentComplex L j).space,L.space):=ContinuousMap.inclusion hsub
  obtain ⟨r,hr⟩:=InteriorHandlePi1.exists_retraction_of_clopen_subcarrier hsub
    (InteriorHandlePi1.isClopen_component_in_carrier L j) x
  have hf:=injective_fundamentalGroup_map_of_leftInverse f r hr x
  exact ⟨fun a b=>hf (Subsingleton.elim _ _)⟩

theorem ball_biincompressible (hdim:Module.finrank ℝ E=3)(C:MultiCoreIn U)
    (hB:IsPLBall 3 C.carrier):BiIncompressible hdim C:=by
  constructor <;> intro j x a b _
  all_goals
    letI:=boundary_component_subsingleton C hB j x
    exact Subsingleton.elim a b

theorem ball_exterior_injective (hdim:Module.finrank ℝ E=3)(hU:IsOpen U)
    (C:MultiCoreIn U)(hB:IsPLBall 3 C.carrier)(b:↥(U∩(interior C.carrier)ᶜ)):
    Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_left:U∩(interior C.carrier)ᶜ⊆U)) b):=
  WholeExteriorInjection.biIncompressible_exterior_injective hdim hU C
    (ball_biincompressible hdim C hB) b

theorem set_ball_exterior_injective (hdim:Module.finrank ℝ E=3)(hU:IsOpen U)
    (B:Set E)(hB:IsPLBall 3 B)(hBU:B⊆U)(b:↥(U∩(interior B)ᶜ)):
    Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_left:U∩(interior B)ᶜ⊆U)) b):=by
  obtain ⟨N,hNfin,hN⟩:=hB.isPolyhedron.exists_simplicialComplex
  subst B
  letI:Finite N.faces:=hNfin.to_subtype
  let C:MultiCoreIn U:=⟨N,hNfin,hB.isCombinatorialManifoldWithBoundary,hBU⟩
  exact ball_exterior_injective hdim hU C hB b

end RauzyN4.PLBallExterior
