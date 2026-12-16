import RauzyN4.FinitePathCarrierGroups
import RauzyN4.RetainedRetractiveTermination

/-! The connected carrier is DEFINED as the union of all old terminal
pieces, all old connecting paths and representatives of the SAME finite
supplementary loop list. It is not replaced by the original whole layer.
This produces a compact generating carrier, not yet a faithful 3-manifold. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RetainedConnectedCarrier
open MixedCoreGoal RelativeInnerCoreGoal RelativeInnerPresentation
open MixedTraceCarriedLoops MixedTraceComponentSources RetractiveCompressionGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {U S:Set E}{C:MultiCoreIn U}{x:C.carrier}(d:Result S C x)

def pieceSet (c:ConnectedComponents d.terminal.carrier):Set E:=
  (connectedComponentComplex d.terminal.complex c).space

def pieceInside (c:ConnectedComponents d.terminal.carrier):pieceSet d c⊆U:=
  (ActualCoreComponents.component_subset d.terminal.complex c).trans d.terminal.inside

def loopPath (j:Fin d.loops.length):Path (Set.inclusion C.inside x) (Set.inclusion C.inside x):=
  Classical.choose (Path.Homotopic.Quotient.mk_surjective (d.loops.get j))

theorem loopPath_class (j:Fin d.loops.length):Path.Homotopic.Quotient.mk (loopPath d j)=d.loops.get j:=
  Classical.choose_spec (Path.Homotopic.Quotient.mk_surjective (d.loops.get j))

def carrier:Set E:=FinitePathCarrier.carrier (pieceSet d) (pieceInside d)
  (Set.inclusion C.inside x) d.anchors d.connectors (loopPath d)

theorem inside:carrier d⊆U:=FinitePathCarrier.inside _ _ _ _ _ _

theorem terminal_subset:d.terminal.carrier⊆carrier d:=by
  intro y hy
  obtain ⟨c,hc⟩:=mem_iUnion.mp ((iUnion_connectedComponentComplex_space d.terminal.complex).symm.subset hy)
  exact FinitePathCarrier.piece_subset (pieceSet d) (pieceInside d) _ _ _ _ c hc

theorem compact:IsCompact (carrier d):=by
  letI:Finite (ConnectedComponents d.terminal.carrier):=finite_connectedComponents_space d.terminal.complex
  apply FinitePathCarrier.compact
  intro c
  letI:Finite (connectedComponentComplex d.terminal.complex c).faces:=
    (connectedComponentComplex_faces_finite d.terminal.complex c).to_subtype
  exact (isPolyhedron_space _).isCompact

theorem pathConnected:IsPathConnected (carrier d):=by
  apply FinitePathCarrier.pathConnected
  intro c
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (InteriorHandlePi1.pathConnectedSpace_component d.terminal.complex c)

theorem same_original_generators:
    FinitePathCarrierGroups.generators (pieceSet d) (pieceInside d) (Set.inclusion C.inside x)
      d.anchors d.connectors (loopPath d)=
    generators d.terminal (Set.inclusion C.inside x) d.anchors d.connectors d.loops:=by
  ext g
  constructor
  · rintro (⟨c,v,hv⟩|⟨j,hj⟩)
    · exact Or.inl ⟨c,v,hv⟩
    · right
      have he:d.loops.get j=g:=(loopPath_class d j).symm.trans hj
      exact he ▸ List.get_mem d.loops j
  · rintro (⟨c,v,hv⟩|hg)
    · exact Or.inl ⟨c,v,hv⟩
    · obtain ⟨j,hj⟩:=List.mem_iff_get.mp hg
      exact Or.inr ⟨j,(loopPath_class d j).trans hj⟩

theorem all_original_basepoints_generate (y:carrier d):
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion (inside d)) y):=by
  have hg:Subgroup.closure (FinitePathCarrierGroups.generators (pieceSet d) (pieceInside d)
      (Set.inclusion C.inside x) d.anchors d.connectors (loopPath d))=⊤:=by
    rw [same_original_generators]
    exact d.ordinary_generation
  exact FinitePathCarrierGroups.all_basepoints_surjective _ _ _ _ _ _
    (fun c=>isPathConnected_iff_pathConnectedSpace.mpr
      (InteriorHandlePi1.pathConnectedSpace_component d.terminal.complex c)) hg y

theorem original_root_germ (he:C.carrier=U):
    carrier d∩d.neighborhood=C.carrier∩d.neighborhood:=by
  apply Subset.antisymm
  · exact inter_subset_inter_left _ ((inside d).trans he.symm.subset)
  · intro y hy
    have ht:=d.same_germ.symm.subset hy
    exact ⟨terminal_subset d ht.1,ht.2⟩

theorem piece_retracts_from_original (he:C.carrier=U)(h:ComponentRetractions C d.terminal)
    (c:ConnectedComponents d.terminal.carrier):
    ∃r:C(U,pieceSet d c),Function.LeftInverse r (Set.inclusion (pieceInside d c)):=by
  obtain ⟨r,hr⟩:=h.retract c
  let e:U≃ₜC.carrier:=Homeomorph.setCongr he.symm
  refine ⟨r.comp ⟨e,e.continuous⟩,?_⟩
  intro y
  exact hr y

theorem piece_retracts_from_connected (he:C.carrier=U)(h:ComponentRetractions C d.terminal)
    (c:ConnectedComponents d.terminal.carrier):
    ∃r:C(carrier d,pieceSet d c),Function.LeftInverse r
      (Set.inclusion ((ActualCoreComponents.component_subset d.terminal.complex c).trans (terminal_subset d))):=by
  obtain ⟨r,hr⟩:=piece_retracts_from_original d he h c
  refine ⟨r.comp (ContinuousMap.inclusion (inside d)),?_⟩
  intro y
  exact hr y

end RauzyN4.RetainedConnectedCarrier
