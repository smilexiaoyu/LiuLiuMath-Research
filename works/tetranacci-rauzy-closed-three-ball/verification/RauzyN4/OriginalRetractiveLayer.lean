import RauzyN4.RetainedRetractiveTermination
import RauzyN4.OriginalRetainedDecompositionCertified

/-! The original relative cut family with actual retractions to EVERY
terminal component. Existing source, root, retained filling, reconstruction
loops and original end images are unchanged in the enriched record. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRetractiveLayer
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalRelativeLayerSource OriginalIncompressibleEndSurfaces MixedCoreGoal
open RelativeInnerCoreGoal RetractiveCompressionGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

structure Reduction (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    extends toRetained : OriginalRetainedLayerReduction.Reduction C D i b where
  retractions:ComponentRetractions source data.terminal

theorem produce (C D:EndSurfaceCore O hO p)(hp:p∉O)(hCD:C.carrier⊆interior D.carrier)
    (i:Index O)(b:coordinateCarrier C D i):Nonempty (Reduction C D i b):=by
  obtain ⟨N,hNc,hNs,hNi,hNp⟩:=exists_original_protected_source C D hp hCD i
  obtain ⟨d,hr⟩:=RetainedRetractiveTermination.produce_retained_record (by simp [R3Coordinates])
    (rootCoordinates C i) N hNc hNs hNp ⟨b.val,hNs.symm.subset b.property⟩
  exact ⟨⟨⟨⟨N,hNc,hNs,hNi,d.toResult⟩,d.retention,hNp⟩,hr⟩⟩

def piece (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b)(c:ConnectedComponents d.data.terminal.carrier):Set SphereThree:=
  coordinateChart p '' (connectedComponentComplex d.data.terminal.complex c).space

theorem piece_in_layer (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b)(c:ConnectedComponents d.data.terminal.carrier):
    piece C D i b d c⊆carrier C D i:=
  (image_mono ((ActualCoreComponents.component_subset d.data.terminal.complex c).trans
    d.retractions.subset)).trans d.source_image.subset

theorem original_layer_piece_retraction (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b)(c:ConnectedComponents d.data.terminal.carrier):
    ∃r:C(carrier C D i,piece C D i b d c),
      Function.LeftInverse r (Set.inclusion (piece_in_layer C D i b d c)):=by
  obtain ⟨ρ,hρ⟩:=d.retractions.retract c
  let L: Set R3Coordinates:=(connectedComponentComplex d.data.terminal.complex c).space
  let hL:L⊆d.source.carrier:=(ActualCoreComponents.component_subset d.data.terminal.complex c).trans d.retractions.subset
  let e:d.source.carrier≃ₜcarrier C D i:=
    ((coordinateChart_open p).isEmbedding.homeomorphImage d.source.carrier).trans (Homeomorph.setCongr d.source_image)
  let f:L≃ₜpiece C D i b d c:=(coordinateChart_open p).isEmbedding.homeomorphImage L
  let r:C(carrier C D i,piece C D i b d c):=
    (⟨f,f.continuous⟩:C(L,piece C D i b d c)).comp (ρ.comp ⟨e.symm,e.symm.continuous⟩)
  refine ⟨r,?_⟩
  intro y
  have he:e (Set.inclusion hL (f.symm y))=Set.inclusion (piece_in_layer C D i b d c) y:=by
    apply Subtype.ext
    change coordinateChart p (f.symm y).val=y.val
    exact congrArg (fun z:piece C D i b d c=>z.val) (f.apply_symm_apply y)
  have hp:e.symm (Set.inclusion (piece_in_layer C D i b d c) y)=Set.inclusion hL (f.symm y):=by
    rw [←he,e.symm_apply_apply]
  change f (ρ (e.symm _))=y
  rw [hp,hρ]
  exact f.apply_symm_apply y

theorem original_piece_map_injective (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b)(c:ConnectedComponents d.data.terminal.carrier)(x:piece C D i b d c):
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion (piece_in_layer C D i b d c)) x):=by
  obtain ⟨r,hr⟩:=original_layer_piece_retraction C D i b d c
  exact injective_fundamentalGroup_map_of_leftInverse _ r hr x

theorem original_piece_homotopies_reflected (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b)(c:ConnectedComponents d.data.terminal.carrier)(x:piece C D i b d c)(u v:Path x x):
    (u.map (continuous_inclusion (piece_in_layer C D i b d c))).Homotopic
      (v.map (continuous_inclusion (piece_in_layer C D i b d c))) ↔ u.Homotopic v:=by
  constructor
  · intro h
    apply Path.Homotopic.Quotient.eq.mp
    apply original_piece_map_injective C D i b d c x
    exact Path.Homotopic.Quotient.eq.mpr h
  · intro h
    exact h.map (ContinuousMap.inclusion (piece_in_layer C D i b d c))

end RauzyN4.OriginalRetractiveLayer
