import RauzyN4.OriginalClosedEndCarrier
import RauzyN4.OriginalLayerRootGerm
import RauzyN4.RelativePLPathCapture

/-! A finite PL generating network built from the OLD actual two-sided
terminal pieces. Its connectors and finite loop representatives are first
captured in a later ORIGINAL compact layer and then PL-approximated there.
All vertex pieces retain their paid injection into the same original end.
No faithfulness of retained inner-only pieces is assumed. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalBiPLGenerator
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalIncompressibleEndSurfaces OriginalRelativeLayerSource OriginalClosedSideGeometry
open OriginalTwoSidedReduction MixedCoreGoal RelativeInnerCoreGoal
open MixedTraceCarriedLoops MixedTraceComponentSources RelativeInnerPresentation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance : DecidableEq R3Coordinates := Classical.decEq _

section Data
variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
variable {C D : EndSurfaceCore O hO p} {i : Index O} {b : coordinateCarrier C D i}
variable (d : Reduction C D i b)

def base : endCoordinates C i :=
  Set.inclusion d.source.inside ⟨b.val, d.source_eq.symm.subset b.property⟩

def pieceSet (c : ConnectedComponents d.data.terminal.carrier) : Set R3Coordinates :=
  (connectedComponentComplex d.data.terminal.complex c).space

def pieceInside (c : ConnectedComponents d.data.terminal.carrier) :
    pieceSet d c ⊆ endCoordinates C i :=
  (ActualCoreComponents.component_subset d.data.terminal.complex c).trans d.data.terminal.inside

def loopPath (j : Fin d.data.loops.length) : Path (base d) (base d) :=
  Classical.choose (Path.Homotopic.Quotient.mk_surjective (d.data.loops.get j))

theorem loopPath_class (j : Fin d.data.loops.length) :
    Path.Homotopic.Quotient.mk (loopPath d j) = d.data.loops.get j :=
  Classical.choose_spec (Path.Homotopic.Quotient.mk_surjective (d.data.loops.get j))

def rawCarrier : Set R3Coordinates :=
  FinitePathCarrier.carrier (pieceSet d) (pieceInside d) (base d)
    d.data.anchors d.data.connectors (loopPath d)

theorem raw_inside : rawCarrier d ⊆ endCoordinates C i :=
  FinitePathCarrier.inside _ _ _ _ _ _

theorem piece_polyhedron (c : ConnectedComponents d.data.terminal.carrier) :
    IsPolyhedron (pieceSet d c) := by
  letI : Finite (connectedComponentComplex d.data.terminal.complex c).faces :=
    (connectedComponentComplex_faces_finite d.data.terminal.complex c).to_subtype
  exact isPolyhedron_space _

theorem piece_pathConnected (c : ConnectedComponents d.data.terminal.carrier) :
    IsPathConnected (pieceSet d c) :=
  isPathConnected_iff_pathConnectedSpace.mpr
    (InteriorHandlePi1.pathConnectedSpace_component d.data.terminal.complex c)

theorem pieces_disjoint : Pairwise fun c e => Disjoint (pieceSet d c) (pieceSet d e) :=
  pairwise_disjoint_connectedComponentComplex_space d.data.terminal.complex

theorem piece_injective (hp : p ∉ O) (c : ConnectedComponents d.data.terminal.carrier)
    (x : pieceSet d c) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion (pieceInside d c)) x) :=
  OriginalClosedEndCarrier.original_coordinate_component_injective C D i b d hp c x

theorem raw_compact : IsCompact (rawCarrier d) := by
  letI : Finite (ConnectedComponents d.data.terminal.carrier) :=
    finite_connectedComponents_space d.data.terminal.complex
  exact FinitePathCarrier.compact _ _ _ _ _ _ (fun c => (piece_polyhedron d c).isCompact)

structure Realization where
  connectors : ∀ c : ConnectedComponents d.data.terminal.carrier,
    Path (base d) (Set.inclusion (pieceInside d c) (d.data.anchors c))
  connectors_PL : ∀ c, IsPLPath (connectors c)
  connectors_same : ∀ c, (d.data.connectors c).Homotopic (connectors c)
  loops : Fin d.data.loops.length → Path (base d) (base d)
  loops_PL : ∀ j, IsPLPath (loops j)
  loops_same : ∀ j, Path.Homotopic.Quotient.mk (loops j) = d.data.loops.get j

def Realization.carrier (R : Realization d) : Set R3Coordinates :=
  FinitePathCarrier.carrier (pieceSet d) (pieceInside d) (base d)
    d.data.anchors R.connectors R.loops

theorem Realization.inside (R : Realization d) : R.carrier ⊆ endCoordinates C i :=
  FinitePathCarrier.inside _ _ _ _ _ _

theorem finite_polyhedron (R : Realization d) : IsPolyhedron R.carrier := by
  letI : Finite (ConnectedComponents d.data.terminal.carrier) :=
    finite_connectedComponents_space d.data.terminal.complex
  exact RetainedPLPaths.finite_polyhedral_path_carrier _ _ _ _ _ _
    (piece_polyhedron d) R.connectors_PL R.loops_PL

theorem pathConnected (R : Realization d) : IsPathConnected R.carrier :=
  FinitePathCarrier.pathConnected _ _ _ _ _ _ (piece_pathConnected d)

theorem terminal_subset (R : Realization d) : d.data.terminal.carrier ⊆ R.carrier := by
  intro y hy
  obtain ⟨c, hc⟩ := mem_iUnion.mp
    ((iUnion_connectedComponentComplex_space d.data.terminal.complex).symm.subset hy)
  exact FinitePathCarrier.piece_subset _ _ _ _ R.connectors R.loops c hc

theorem same_generator_set (R : Realization d) :
    FinitePathCarrierGroups.generators (pieceSet d) (pieceInside d) (base d)
      d.data.anchors R.connectors R.loops =
      generators d.data.terminal (base d) d.data.anchors d.data.connectors d.data.loops := by
  ext g
  constructor
  · rintro (⟨c, v, hv⟩ | ⟨j, hj⟩)
    · exact Or.inl ⟨c, v, (RetainedPLPaths.transport_unchanged
        (ContinuousMap.inclusion (pieceInside d c)) (d.data.anchors c)
        (R.connectors_same c) v).trans hv⟩
    · right
      have he : d.data.loops.get j = g := (R.loops_same j).symm.trans hj
      exact he ▸ List.get_mem d.data.loops j
  · rintro (⟨c, v, hv⟩ | hg)
    · exact Or.inl ⟨c, v, (RetainedPLPaths.transport_unchanged
        (ContinuousMap.inclusion (pieceInside d c)) (d.data.anchors c)
        (R.connectors_same c) v).symm.trans hv⟩
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hg
      exact Or.inr ⟨j, (R.loops_same j).trans hj⟩

theorem all_basepoints_generate (R : Realization d) (y : R.carrier) :
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion R.inside) y) := by
  apply FinitePathCarrierGroups.all_basepoints_surjective
  · exact piece_pathConnected d
  · rw [same_generator_set]
    exact d.data.ordinary_generation

end Data

theorem exists_realization_in_later_layer
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m n : ℕ) (i : Index O)
    (b : coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp n) i)
    (d : Reduction (sequence O hO p hp m) (sequence O hO p hp n) i b) :
    ∃ k : ℕ, n ≤ k ∧ m < k ∧ ∃ R : Realization d,
      R.carrier ⊆ coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp k) i := by
  let C := sequence O hO p hp m
  have himage : coordinateChart p '' rawCarrier d ⊆ closedEndBranch C i := by
    rintro y ⟨x, hx, rfl⟩
    exact raw_inside d hx
  obtain ⟨k, hnk, hmk, hKW⟩ := OriginalLayerRootGerm.coordinate_compact_capture_after
    O hO p hp m n i (rawCarrier d) (raw_compact d) himage
  let W := coordinateCarrier C (sequence O hO p hp k) i
  have hWU : W ⊆ endCoordinates C i :=
    fun x hx => carrier_in_earlier_branch C (sequence O hO p hp k) i hx
  obtain ⟨A, _, hA, _, _⟩ := exists_original_protected_source C (sequence O hO p hp k) hp
    (OriginalLayerExhaustion.strict_nested O hO p hp hmk) i
  have hps : ∀ c : ConnectedComponents d.data.terminal.carrier,
      ∃ q : Path (base d) (Set.inclusion (pieceInside d c) (d.data.anchors c)),
        IsPLPath q ∧ (d.data.connectors c).Homotopic q ∧ FinitePathCarrier.trace q ⊆ W := by
    intro c
    exact RelativePLPathCapture.approximate A hA hWU (d.data.connectors c)
      ((FinitePathCarrier.connector_trace_subset (pieceSet d) (pieceInside d) (base d)
        d.data.anchors d.data.connectors (loopPath d) c).trans hKW)
  choose ps hps hs hpW using hps
  have hqs : ∀ j : Fin d.data.loops.length, ∃ q : Path (base d) (base d),
      IsPLPath q ∧ Path.Homotopic.Quotient.mk q = d.data.loops.get j ∧
        FinitePathCarrier.trace q ⊆ W := by
    intro j
    obtain ⟨q, hq, hh, hqW⟩ := RelativePLPathCapture.approximate A hA hWU (loopPath d j)
      ((FinitePathCarrier.loop_trace_subset (pieceSet d) (pieceInside d) (base d)
        d.data.anchors d.data.connectors (loopPath d) j).trans hKW)
    exact ⟨q, hq, (Path.Homotopic.Quotient.eq.mpr hh).symm.trans (loopPath_class d j), hqW⟩
  choose qs hqs hsame hqW using hqs
  let R : Realization d := ⟨ps, hps, hs, qs, hqs, hsame⟩
  refine ⟨k, hnk, hmk, R, ?_⟩
  rintro x (hx | hx)
  · exact hKW (Or.inl hx)
  · obtain ⟨z, hz⟩ := mem_iUnion.mp hx
    rcases z with c | j
    · rcases hz with hx | hx
      · exact hKW (FinitePathCarrier.piece_subset _ _ _ _ _ _ c hx)
      · exact hpW c hx
    · exact hqW j hz

theorem same_root_germ
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m n : ℕ) (hmn : m < n) (i : Index O)
    (b : coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp n) i)
    (d : Reduction (sequence O hO p hp m) (sequence O hO p hp n) i b)
    (k : ℕ) (hnk : n ≤ k) (R : Realization d)
    (hRW : R.carrier ⊆ coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp k) i) :
    ∃ V : Set R3Coordinates, IsOpen V ∧
      rootCoordinates (sequence O hO p hp m) i ⊆ V ∧
      R.carrier ∩ V = coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp n) i ∩ V := by
  obtain ⟨Z, hZ, hSZ, hWg⟩ := OriginalLayerRootGerm.coordinate_germ
    (sequence O hO p hp m) (sequence O hO p hp n) (sequence O hO p hp k)
    (OriginalLayerExhaustion.strict_nested O hO p hp hmn) (sequence_mono O hO p hp hnk) i
  refine ⟨d.data.neighborhood ∩ Z, d.data.neighborhood_open.inter hZ,
    subset_inter d.data.root_inside hSZ, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hn, hz⟩
    exact ⟨(hWg.symm.subset ⟨hRW hx, hz⟩).1, hn, hz⟩
  · rintro ⟨hx, hn, hz⟩
    have ht : x ∈ d.data.terminal.carrier :=
      (d.data.same_germ.symm.subset ⟨d.source_eq.symm.subset hx, hn⟩).1
    exact ⟨terminal_subset d R ht, hn, hz⟩

end RauzyN4.OriginalBiPLGenerator
