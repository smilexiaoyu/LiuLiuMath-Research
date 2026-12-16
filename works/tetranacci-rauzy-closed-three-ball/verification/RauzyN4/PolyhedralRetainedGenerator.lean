import RauzyN4.FrozenPolyhedralGeneratorGoal
import RauzyN4.RetainedPLPaths

/-! Finite PL approximation in the SAME original source yields a compact
finite polyhedron, preserving all based factor maps and all listed restored-
handle elements. Existing component retractions restrict to this carrier. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PolyhedralRetainedGenerator
open MixedCoreGoal RelativeInnerCoreGoal RelativeInnerPresentation RetainedConnectedCarrier
open PolyhedralGeneratorGoal RetractiveCompressionGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {U S:Set E}{C:MultiCoreIn U}{x:C.carrier}(d:Result S C x)

theorem exists_realization (he:C.carrier=U):Nonempty (Realization d):=by
  have hp:∀c:ConnectedComponents d.terminal.carrier,∃p:Path (Set.inclusion C.inside x)
      (Set.inclusion (pieceInside d c) (d.anchors c)),IsPLPath p ∧ (d.connectors c).Homotopic p:=by
    intro c
    exact RetainedPLPaths.pl_approximation_in_same_carrier C he (d.connectors c)
  choose ps hps hs using hp
  have hq:∀j:Fin d.loops.length,∃q:Path (Set.inclusion C.inside x) (Set.inclusion C.inside x),
      IsPLPath q ∧ Path.Homotopic.Quotient.mk q=d.loops.get j:=by
    intro j
    obtain ⟨q,hPL,hq⟩:=RetainedPLPaths.pl_approximation_in_same_carrier C he (loopPath d j)
    exact ⟨q,hPL,(Path.Homotopic.Quotient.eq.mpr hq).symm.trans (loopPath_class d j)⟩
  choose qs hqs hqsame using hq
  exact ⟨⟨ps,hps,hs,qs,hqs,hqsame⟩⟩

theorem finite_polyhedron (R:Realization d):IsPolyhedron R.carrier:=by
  letI:Finite (ConnectedComponents d.terminal.carrier):=finite_connectedComponents_space d.terminal.complex
  apply RetainedPLPaths.finite_polyhedral_path_carrier _ _ _ _ _ _ _ R.connectors_PL R.loops_PL
  intro c
  letI:Finite (connectedComponentComplex d.terminal.complex c).faces:=
    (connectedComponentComplex_faces_finite d.terminal.complex c).to_subtype
  exact isPolyhedron_space _

theorem pathConnected (R:Realization d):IsPathConnected R.carrier:=by
  apply FinitePathCarrier.pathConnected
  intro c
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (InteriorHandlePi1.pathConnectedSpace_component d.terminal.complex c)

theorem terminal_subset (R:Realization d):d.terminal.carrier⊆R.carrier:=by
  intro y hy
  obtain ⟨c,hc⟩:=mem_iUnion.mp ((iUnion_connectedComponentComplex_space d.terminal.complex).symm.subset hy)
  exact FinitePathCarrier.piece_subset _ _ _ _ R.connectors R.loops c hc

theorem same_generator_set (R:Realization d):
    FinitePathCarrierGroups.generators (pieceSet d) (pieceInside d) (Set.inclusion C.inside x)
      d.anchors R.connectors R.loops=generators d.terminal (Set.inclusion C.inside x) d.anchors d.connectors d.loops:=by
  ext g
  constructor
  · rintro (⟨c,v,hv⟩|⟨j,hj⟩)
    · exact Or.inl ⟨c,v,(RetainedPLPaths.transport_unchanged (ContinuousMap.inclusion (pieceInside d c))
        (d.anchors c) (R.connectors_same c) v).trans hv⟩
    · right
      have he:d.loops.get j=g:=(R.loops_same j).symm.trans hj
      exact he ▸ List.get_mem d.loops j
  · rintro (⟨c,v,hv⟩|hg)
    · exact Or.inl ⟨c,v,(RetainedPLPaths.transport_unchanged (ContinuousMap.inclusion (pieceInside d c))
        (d.anchors c) (R.connectors_same c) v).symm.trans hv⟩
    · obtain ⟨j,hj⟩:=List.mem_iff_get.mp hg
      exact Or.inr ⟨j,(R.loops_same j).trans hj⟩

theorem all_basepoints_generate (R:Realization d)(y:R.carrier):
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion R.inside) y):=by
  apply FinitePathCarrierGroups.all_basepoints_surjective
  · intro c
    exact isPathConnected_iff_pathConnectedSpace.mpr
      (InteriorHandlePi1.pathConnectedSpace_component d.terminal.complex c)
  · rw [same_generator_set]
    exact d.ordinary_generation

theorem same_root_germ (he:C.carrier=U)(R:Realization d):
    R.carrier∩d.neighborhood=C.carrier∩d.neighborhood:=by
  apply Subset.antisymm
  · exact inter_subset_inter_left _ (R.inside.trans he.symm.subset)
  · intro y hy
    have ht:=d.same_germ.symm.subset hy
    exact ⟨terminal_subset d R ht.1,ht.2⟩

theorem piece_retraction (he:C.carrier=U)(h:ComponentRetractions C d.terminal)
    (R:Realization d)(c:ConnectedComponents d.terminal.carrier):
    ∃r:C(R.carrier,pieceSet d c),Function.LeftInverse r (Set.inclusion
      ((ActualCoreComponents.component_subset d.terminal.complex c).trans (terminal_subset d R))):=by
  obtain ⟨r,hr⟩:=RetainedConnectedCarrier.piece_retracts_from_original d he h c
  refine ⟨r.comp (ContinuousMap.inclusion R.inside),?_⟩
  intro y
  exact hr y

theorem exact_finite_triangulation (R:Realization d):
    ∃K:Geometry.SimplicialComplex ℝ E,K.faces.Finite ∧ K.space=R.carrier:=
  (finite_polyhedron d R).exists_simplicialComplex

theorem original_frozen_polyhedral:FrozenPolyhedralGenerator (E:=E):=by
  intro U S C he x d
  obtain ⟨R⟩:=exists_realization d he
  exact ⟨R,finite_polyhedron d R,pathConnected d R,all_basepoints_generate d R,terminal_subset d R,same_root_germ d he R⟩

end RauzyN4.PolyhedralRetainedGenerator
