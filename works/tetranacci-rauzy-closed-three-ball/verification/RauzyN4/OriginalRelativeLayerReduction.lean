import RauzyN4.OriginalRelativeLayerSource
import RauzyN4.RelativeInnerPresentation

/-! Exact relative reduction of an ORIGINAL compact interlayer. Surgery
records and reconstruction connectors remain in that closed layer. The
earlier original surface and a neighborhood of it are unchanged. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRelativeLayerReduction
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalLayerMaps OriginalIncompressibleEndSurfaces OriginalRelativeLayerSource
open MixedCoreGoal RelativeInnerCoreGoal RelativeInnerPresentation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

structure Reduction (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i) where
  source:MultiCoreIn (coordinateCarrier C D i)
  connected:IsConnected source.carrier
  source_eq:source.carrier=coordinateCarrier C D i
  source_image:coordinateChart p '' source.carrier=carrier C D i
  data:Result (rootCoordinates C i) source ⟨b.val,source_eq.symm.subset b.property⟩

theorem produce (C D:EndSurfaceCore O hO p)(hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O)(b:coordinateCarrier C D i) :
    Nonempty (Reduction C D i b) := by
  obtain ⟨N,hNc,hNs,hNi,hNp⟩:=exists_original_protected_source C D hp hCD i
  obtain ⟨d⟩:=RelativeInnerPresentation.produce (by simp [R3Coordinates])
    (rootCoordinates C i) N hNc hNs hNp ⟨b.val,hNs.symm.subset b.property⟩
  exact ⟨⟨N,hNc,hNs,hNi,d⟩⟩

def toOriginalBranch (C D:EndSurfaceCore O hO p)(i:Index O) :
    C(coordinateCarrier C D i,closedEndBranch C i) :=
  ⟨fun x=>⟨coordinateChart p x.val,carrier_in_earlier_branch C D i x.property⟩,
    ((coordinateChart_open p).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem toOriginalBranch_apply (C D:EndSurfaceCore O hO p)(i:Index O)(x:coordinateCarrier C D i) :
    (toOriginalBranch C D i x).val=coordinateChart p x.val:=rfl

theorem toOriginalBranch_pi1_surjective (C D:EndSurfaceCore O hO p)(hp:p∉O)(i:Index O)
    (hc:OriginalEndPi1Goal.LayerCapture C D i)(b:coordinateCarrier C D i) :
    Function.Surjective (FundamentalGroup.map (toOriginalBranch C D i) b) := by
  let e:coordinateCarrier C D i≃ₜcarrier C D i:=
    ((coordinateChart_open p).isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr (coordinate_image C D hp i))
  let f:C(coordinateCarrier C D i,carrier C D i):=⟨e,e.continuous⟩
  have hf:Function.Surjective (FundamentalGroup.map f b):=
    (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      e.symm.toHomotopyEquiv f (fun z=>e.symm_apply_apply z) b).2
  intro g
  obtain ⟨u,hu⟩:=hc (f b) g
  obtain ⟨v,hv⟩:=hf u
  refine ⟨v,?_⟩
  have ht:FundamentalGroup.map (toOriginalBranch C D i) b v=
      FundamentalGroup.map (layerToBranch C D i) (f b) (FundamentalGroup.map f b v):=by
    induction v using Path.Homotopic.Quotient.ind with
    | mk q=>rfl
  rw [ht,hv,hu]

theorem terminal_stays_in_original_layer (C D:EndSurfaceCore O hO p)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b) :
    coordinateChart p '' d.data.terminal.carrier⊆carrier C D i :=
  (image_mono d.data.subset_initial).trans d.source_image.subset

theorem original_early_surface_retained (C D:EndSurfaceCore O hO p)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b) :
    ∃j:ConnectedComponents (boundaryComplex 3 d.data.terminal.complex).space,
      coordinateChart p '' (connectedComponentComplex
        (boundaryComplex 3 d.data.terminal.complex) j).space=surface C i := by
  obtain ⟨j,hj,_⟩:=d.data.root_protected
  exact ⟨j,congrArg (fun S:Set R3Coordinates=>coordinateChart p '' S) hj⟩

theorem original_open_germ_unchanged (C D:EndSurfaceCore O hO p)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b) :
    ∃V:Set SphereThree,IsOpen V ∧ surface C i⊆V ∧
      (coordinateChart p '' d.data.terminal.carrier)∩V=carrier C D i∩V := by
  refine ⟨coordinateChart p '' d.data.neighborhood,
    (coordinateChart_open p).isOpenMap _ d.data.neighborhood_open,
    image_mono d.data.root_inside,?_⟩
  rw [←Set.image_inter (coordinateChart_open p).injective,d.data.same_germ,
    Set.image_inter (coordinateChart_open p).injective,d.source_image]

theorem original_end_ordinary_generation (C D:EndSurfaceCore O hO p)(hp:p∉O)(i:Index O)
    (hc:OriginalEndPi1Goal.LayerCapture C D i)(b:coordinateCarrier C D i)(d:Reduction C D i b) :
    Subgroup.closure ((FundamentalGroup.map (toOriginalBranch C D i) b) ''
      generators d.data.terminal b d.data.anchors d.data.connectors d.data.loops)=⊤ :=
  surjective_image_generates (FundamentalGroup.map (toOriginalBranch C D i) b)
    (toOriginalBranch_pi1_surjective C D hp i hc b) _ d.data.ordinary_generation

end RauzyN4.OriginalRelativeLayerReduction
