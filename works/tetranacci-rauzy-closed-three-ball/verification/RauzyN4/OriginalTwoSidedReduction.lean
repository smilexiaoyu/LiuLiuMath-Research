import RauzyN4.OriginalClosedSideGeometry
import RauzyN4.RelativeTwoSidedPresentation

/-! Relative two-sided surgery applied to ORIGINAL compact generator
layers. Its output stays in the same original closed END (not necessarily
the initial finite layer, since real outer handles may enlarge it). -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalTwoSidedReduction
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalLayerMaps OriginalIncompressibleEndSurfaces OriginalRelativeLayerSource
open OriginalClosedSideGeometry RelativeClosedSideGoal MixedCoreGoal RelativeInnerCoreGoal
open RelativeInnerPresentation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

def toOriginalEnd (C:EndSurfaceCore O hO p)(i:Index O) :
    C(endCoordinates C i,closedEndBranch C i):=
  ⟨fun x=>⟨coordinateChart p x.val,x.property⟩,
    ((coordinateChart_open p).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem toOriginalEnd_pi1_bijective (C:EndSurfaceCore O hO p)(hp:p∉O)(i:Index O)
    (b:endCoordinates C i) : Function.Bijective (FundamentalGroup.map (toOriginalEnd C i) b) := by
  let e:endCoordinates C i≃ₜclosedEndBranch C i:=
    ((coordinateChart_open p).isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr (end_image C hp i))
  exact bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
    e.symm.toHomotopyEquiv (toOriginalEnd C i) (fun x=>e.symm_apply_apply x) b

structure Reduction (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i) where
  source:MultiCoreIn (endCoordinates C i)
  connected:IsConnected source.carrier
  source_eq:source.carrier=coordinateCarrier C D i
  source_image:coordinateChart p '' source.carrier=carrier C D i
  source_protected:Protected (rootCoordinates C i) source
  data:RelativeTwoSidedPresentation.Result (by simp [R3Coordinates])
    (rootCoordinates C i) source ⟨b.val,source_eq.symm.subset b.property⟩

theorem produce (C D:EndSurfaceCore O hO p)(hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O)
    (hcap:OriginalEndPi1Goal.LayerCapture C D i)(b:coordinateCarrier C D i) :
    Nonempty (Reduction C D i b) := by
  obtain ⟨N,hNc,hNs,hNi,hNp⟩:=exists_original_protected_source C D hp hCD i
  have hWE:coordinateCarrier C D i⊆endCoordinates C i:=
    fun _ hx=>carrier_in_earlier_branch C D i hx
  let A:MultiCoreIn (endCoordinates C i):=
    ⟨N.complex,N.finite_faces,N.manifold,N.inside.trans hWE⟩
  have hAP:Protected (rootCoordinates C i) A:=hNp
  let a:A.carrier:=⟨b.val,hNs.symm.subset b.property⟩
  let e:A.carrier≃ₜcoordinateCarrier C D i:=Homeomorph.setCongr hNs
  let es:C(A.carrier,coordinateCarrier C D i):=⟨e,e.continuous⟩
  let j:C(A.carrier,endCoordinates C i):=ContinuousMap.inclusion A.inside
  have hs:Function.Surjective (FundamentalGroup.map j a):=by
    intro g
    have he:Function.Surjective (FundamentalGroup.map es a):=
      (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
        e.symm.toHomotopyEquiv es (fun z=>e.symm_apply_apply z) a).2
    obtain ⟨u,hu⟩:=OriginalRelativeLayerReduction.toOriginalBranch_pi1_surjective C D hp i hcap b
      (FundamentalGroup.map (toOriginalEnd C i) (j a) g)
    obtain ⟨v,hv⟩:=he u
    refine ⟨v,?_⟩
    apply (toOriginalEnd_pi1_bijective C hp i (j a)).1
    have ht:FundamentalGroup.map (toOriginalEnd C i) (j a) (FundamentalGroup.map j a v)=
        FundamentalGroup.map (OriginalRelativeLayerReduction.toOriginalBranch C D i) b
          (FundamentalGroup.map es a v):=by
      induction v using Path.Homotopic.Quotient.ind with
      | mk q=>rfl
    rw [ht,hv,hu]
  obtain ⟨d⟩:=RelativeTwoSidedPresentation.produce (original_closed_side C hp i)
    (by simp [R3Coordinates]) A hNc hAP a hs
  exact ⟨⟨A,hNc,hNs,hNi,hAP,d⟩⟩

def originalCarrier (C D:EndSurfaceCore O hO p)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b):Set SphereThree:=
  coordinateChart p '' d.data.terminal.carrier

theorem terminal_inside_original_end (C D:EndSurfaceCore O hO p)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b) :
    originalCarrier C D i b d⊆closedEndBranch C i := by
  rintro x ⟨y,hy,rfl⟩
  exact d.data.terminal.inside hy

theorem original_early_surface_retained (C D:EndSurfaceCore O hO p)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b) :
    ∃j:ConnectedComponents (boundaryComplex 3 d.data.terminal.complex).space,
      coordinateChart p '' (connectedComponentComplex
        (boundaryComplex 3 d.data.terminal.complex) j).space=surface C i := by
  obtain ⟨j,hj,_⟩:=d.data.root_protected
  exact ⟨j,congrArg (fun S:Set R3Coordinates=>coordinateChart p '' S) hj⟩

theorem original_open_germ_unchanged (C D:EndSurfaceCore O hO p)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b) :
    ∃W:Set SphereThree,IsOpen W ∧ surface C i⊆W ∧
      originalCarrier C D i b d∩W=carrier C D i∩W := by
  refine ⟨coordinateChart p '' d.data.neighborhood,
    (coordinateChart_open p).isOpenMap _ d.data.neighborhood_open,
    image_mono d.data.root_inside,?_⟩
  change (coordinateChart p '' d.data.terminal.carrier)∩_=_
  rw [←Set.image_inter (coordinateChart_open p).injective,d.data.same_germ,
    Set.image_inter (coordinateChart_open p).injective,d.source_image]

theorem original_end_generation (C D:EndSurfaceCore O hO p)(hp:p∉O)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b) :
    Subgroup.closure ((FundamentalGroup.map (toOriginalEnd C i)
      (Set.inclusion d.source.inside ⟨b.val,d.source_eq.symm.subset b.property⟩)) ''
      generators d.data.terminal _ d.data.anchors d.data.connectors d.data.loops)=⊤ :=
  surjective_image_generates _ (toOriginalEnd_pi1_bijective C hp i _).2 _ d.data.ordinary_generation

end RauzyN4.OriginalTwoSidedReduction
