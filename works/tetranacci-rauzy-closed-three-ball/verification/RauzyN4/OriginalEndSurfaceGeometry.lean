import RauzyN4.ActualPLExteriorFrontier
import RauzyN4.OriginalFiniteEndsCertified
import RauzyN4.ConnectedGeneratorShell
import RauzyN4.EmbeddedInclusionFaithful

section EndBoundaryPart0

/-! Original persistent ends now select REAL finite PL boundary components.
The surface is the frontier RELATIVE TO O (the inner rim of the tail), not
the entire ambient frontier of a tail approaching a wild original complement. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalEndSurfaceSelection
open OriginalComplementComponents OriginalFiniteTails
open ActualPLExteriorFrontier
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]

def boundaryCarrier (N:Geometry.SimplicialComplex ℝ E) (f:E → X)
    (j:ConnectedComponents (boundaryComplex 3 N).space) : Set X :=
  f '' (connectedComponentComplex (boundaryComplex 3 N) j).space

theorem boundaryCarrier_subset_core (N:Geometry.SimplicialComplex ℝ E) (f:E → X)
    (j:ConnectedComponents (boundaryComplex 3 N).space) : boundaryCarrier N f j⊆f '' N.space := by
  apply image_mono
  exact ((subset_iUnion (fun c => (connectedComponentComplex (boundaryComplex 3 N) c).space) j).trans
    (iUnion_connectedComponentComplex_space _).subset).trans (boundaryComplex_space_subset 3 N)

/-- One exact original boundary component is produced for EACH original
complement label, for ANY original connected finite core inside O. -/
theorem end_frontier_unique_surface
    (O:Set X) [Finite (Index O)]
    (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (hc:IsConnected N.space) (f:E → X) (hf:IsOpenEmbedding f) (hNO:f '' N.space⊆O) (i:Index O) :
    ∃!j:ConnectedComponents (boundaryComplex 3 N).space,
      frontier (OriginalFiniteTails.region O (f '' N.space) i)=boundaryCarrier N f j :=
  actual_frontier_unique_component N hN hdim hc f hf
    (representative_outside_core O (f '' N.space) hNO i)

def selectBoundary
    (O:Set X) [Finite (Index O)]
    (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (hc:IsConnected N.space) (f:E → X) (hf:IsOpenEmbedding f) (hNO:f '' N.space⊆O)
    (i:Index O) : ConnectedComponents (boundaryComplex 3 N).space :=
  Classical.choose (end_frontier_unique_surface O N hN hdim hc f hf hNO i)

theorem selectBoundary_frontier
    (O:Set X) [Finite (Index O)]
    (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (hc:IsConnected N.space) (f:E → X) (hf:IsOpenEmbedding f) (hNO:f '' N.space⊆O) (i:Index O) :
    frontier (OriginalFiniteTails.region O (f '' N.space) i)=
      boundaryCarrier N f (selectBoundary O N hN hdim hc f hf hNO i) :=
  (Classical.choose_spec (end_frontier_unique_surface O N hN hdim hc f hf hNO i)).1

/-- Beyond the original fixed separator, DIFFERENT ends have DIFFERENT
actual boundary surfaces. This is an injection, not an assumed bijection:
other boundary components may still bound compact interior cavities. -/
theorem selectBoundary_injective
    (O:Set X) (hO:IsOpen O) [Finite (Index O)]
    (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (hc:IsConnected N.space) (f:E → X) (hf:IsOpenEmbedding f) (hNO:f '' N.space⊆O)
    (b:O) (hsep:separator O hO b⊆f '' N.space) :
    Function.Injective (selectBoundary O N hN hdim hc f hf hNO) := by
  intro i j hij
  have he : frontier (OriginalFiniteTails.region O (f '' N.space) i)=
      frontier (OriginalFiniteTails.region O (f '' N.space) j) := by
    rw [selectBoundary_frontier O N hN hdim hc f hf hNO i,
      selectBoundary_frontier O N hN hdim hc f hf hNO j,hij]
  have heq := actual_component_eq_of_frontier_eq N hN hdim hc f hf
    (representative_outside_core O (f '' N.space) hNO i)
    (representative_outside_core O (f '' N.space) hNO j) he
  by_contra hn
  obtain ⟨x,hx⟩ := (region_connected O (f '' N.space) hNO i).nonempty
  exact disjoint_left.mp (regions_disjoint O hO (f '' N.space) hNO b hsep hn) hx (heq.subset hx)

theorem relative_tail_frontier
    (O:Set X) (hO:IsOpen O) (K:Set X) (hKO:K⊆O) (a:X) (S:Set X)
    (hfront:frontier (connectedComponentIn Kᶜ a)=S) (hSK:S⊆K) :
    Subtype.val '' frontier ((Subtype.val:O → X) ⁻¹' (connectedComponentIn Kᶜ a∩O))=S := by
  have hpre : (Subtype.val:O → X) ⁻¹' (connectedComponentIn Kᶜ a∩O)=
      (Subtype.val:O → X) ⁻¹' connectedComponentIn Kᶜ a := by
    ext x;simp only [mem_preimage,mem_inter_iff,and_iff_left_iff_imp];exact fun _=>x.property
  rw [hpre,←hO.isOpenEmbedding_subtypeVal.isOpenMap.preimage_frontier_eq_frontier_preimage continuous_subtype_val,
    hfront,Subtype.image_preimage_coe,inter_eq_right.mpr (hSK.trans hKO)]

/-- Inner tail frontier in the ORIGINAL O is the selected actual PL surface.
No conclusion is claimed about the wild part of its ambient frontier. -/
theorem selected_surface_is_original_inner_frontier
    (O:Set X) (hO:IsOpen O) [Finite (Index O)]
    (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (hc:IsConnected N.space) (f:E → X) (hf:IsOpenEmbedding f) (hNO:f '' N.space⊆O) (i:Index O) :
    Subtype.val '' frontier ((Subtype.val:O → X) ⁻¹' tail O (f '' N.space) i)=
      boundaryCarrier N f (selectBoundary O N hN hdim hc f hf hNO i) :=
  relative_tail_frontier O hO (f '' N.space) hNO (OriginalComplementComponents.representative O i) _
    (selectBoundary_frontier O N hN hdim hc f hf hNO i) (boundaryCarrier_subset_core N f _)

theorem selectBoundary_eq_of_frontier
    (O:Set X) [Finite (Index O)]
    (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (hc:IsConnected N.space) (f:E → X) (hf:IsOpenEmbedding f) (hNO:f '' N.space⊆O)
    (i:Index O) (j:ConnectedComponents (boundaryComplex 3 N).space)
    (hj:frontier (OriginalFiniteTails.region O (f '' N.space) i)=boundaryCarrier N f j) :
    j=selectBoundary O N hN hdim hc f hf hNO i :=
  (Classical.choose_spec (end_frontier_unique_surface O N hN hdim hc f hf hNO i)).2 j hj

end RauzyN4.OriginalEndSurfaceSelection
end -- close exact source noncomputable section
end EndBoundaryPart0

section EndBoundaryPart1

/-! Actual connected finite PL cores are produced around ANY prescribed
compact subset of the original spherical domain, in one fixed original chart.
The separator and the prescribed compactum are both retained in the interior. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalPLSurfaceCore
open OrdinaryPLCore SphericalCoreDomains R148ActualSphereCompactification
open OriginalFiniteEnds OriginalFiniteTails OriginalComplementComponents
open OriginalEndSurfaceSelection
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

def coordinateChart (p:SphereThree) : R3Coordinates → SphereThree :=
  chartMap p ∘ stableChart.symm
theorem coordinateChart_open (p:SphereThree) : IsOpenEmbedding (coordinateChart p) :=
  (chartMap_openEmbedding p).comp stableChart.symm.isOpenEmbedding

theorem coordinateChart_image (p:SphereThree) (N:Geometry.SimplicialComplex ℝ R3Coordinates) :
    coordinateChart p '' N.space=chartMap p '' plCarrier N := by
  rw [plCarrier,Set.image_image]
  rfl

theorem connected_coordinate_carrier (N:Geometry.SimplicialComplex ℝ R3Coordinates)
    (hc:IsConnected (plCarrier N)) : IsConnected N.space := by
  have h:=hc.image stableChart stableChart.continuous.continuousOn
  rwa [GeneratorCoreAmbientBridge.stableChart_image_plCarrier N] at h

/-- Existing connected PL enlargement is reused; no new compactification
or manifold-core hypothesis is requested from the caller. -/
theorem exists_original_connected_PL_core
    (O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) (hp:p∉O)
    (Q:Set SphereThree) (hQ:IsCompact Q) (hQO:Q⊆O) :
    ∃N:Geometry.SimplicialComplex ℝ R3Coordinates,N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 N ∧ IsConnected N.space ∧
      Q⊆interior (coordinateChart p '' N.space) ∧ coordinateChart p '' N.space⊆O := by
  let V:=chartDomain O p
  have hV:IsOpen V:=hO.open_domain.preimage (chartMap p).continuous
  have hcV:IsPathConnected V:=chartDomain_pathConnected O p hp hO.path_connected
  let H:Set stablePlane:=(chartMap p) ⁻¹' Q
  have hH:IsCompact H:=(chartMap_openEmbedding p).isEmbedding.isInducing.isCompact_preimage' hQ
    (hQO.trans (domain_subset_range O p hp))
  have hHV:H⊆V:=fun _ hx=>hQO hx
  obtain ⟨K,hKf,hK,hKc,hHK,hKV⟩:=actual_compact_PL_neighborhood H V hH hV hHV
  letI : Finite K.faces:=hKf.to_subtype
  let b:V:=⟨Classical.choose hcV.nonempty,Classical.choose_spec hcV.nonempty⟩
  obtain ⟨N,hNf,hN,hNc,hNconn,hKN,_,hNV⟩:=
    ConnectedGeneratorShell.connected_enlargement V hV hcV b K hKV
  refine ⟨N,hNf,hN,connected_coordinate_carrier N hNconn,?_,?_⟩
  · rw [coordinateChart_image]
    intro x hx
    obtain ⟨y,hyx⟩:=domain_subset_range O p hp (hQO hx)
    have hyH:y∈H:=by
      change chartMap p y∈Q
      rw [hyx]
      exact hx
    exact (chartMap_openEmbedding p).isOpenMap.image_interior_subset _
      ⟨y,hKN (interior_subset (hHK hyH)),hyx⟩
  · rw [coordinateChart_image]
    rintro x ⟨y,hy,rfl⟩
    exact hNV hy

def coordinateCoreOf (O:Set SphereThree) (p:SphereThree)
    (N:Geometry.SimplicialComplex ℝ R3Coordinates) (hfin:N.faces.Finite)
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hc:IsConnected N.space)
    (hi:coordinateChart p '' N.space⊆O) : ExteriorSaturationGoal.CoreIn ((coordinateChart p) ⁻¹' O) where
  complex:=N
  finite_faces:=hfin
  manifold:=hN
  connected:=hc
  inside:=fun z hz=>hi ⟨z,hz,rfl⟩

structure EndSurfaceCore (O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) where
  complex:Geometry.SimplicialComplex ℝ R3Coordinates
  finite_faces:complex.faces.Finite
  manifold:IsCombinatorialManifoldWithBoundary 3 complex
  connected:IsConnected complex.space
  inside:coordinateChart p '' complex.space⊆O
  contains_separator:letI := actualComplementFinite O hO; separator O hO.open_domain (originalBase O hO)⊆coordinateChart p '' complex.space
  saturated:ExteriorSaturationGoal.ExteriorSaturated
    (coordinateCoreOf O p complex finite_faces manifold connected inside)

instance coreFacesFinite {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}
    (C:EndSurfaceCore O hO p) : Finite C.complex.faces:=C.finite_faces.to_subtype
abbrev EndSurfaceCore.carrier {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}
    (C:EndSurfaceCore O hO p) : Set SphereThree:=coordinateChart p '' C.complex.space

theorem exists_cofinal_end_surface_core
    (O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) (hp:p∉O)
    (Q:Set SphereThree) (hQ:IsCompact Q) (hQO:Q⊆O) :
    ∃C:EndSurfaceCore O hO p,Q⊆interior C.carrier := by
  letI := actualComplementFinite O hO
  let S:=separator O hO.open_domain (originalBase O hO)
  have hS:IsCompact S:=separator_compact O hO.open_domain (originalBase O hO)
  have hSO:S⊆O:=separator_inside O hO.open_domain (originalBase O hO)
  obtain ⟨N,hNf,hN,hNc,hQN,hNO⟩:=exists_original_connected_PL_core O hO p hp (S∪Q)
    (hS.union hQ) (union_subset hSO hQO)
  let A:=coordinateCoreOf O p N hNf hN hNc hNO
  obtain ⟨n,R,htrace,hsat⟩:=ExteriorSaturationCertified.exists_terminal
    (hO.open_domain.preimage (coordinateChart_open p).continuous) (by simp [R3Coordinates]) A
  have hNR:N.space⊆R.carrier:=ExteriorSaturationCertified.actual_trace_mono htrace
  have hRO:coordinateChart p '' R.complex.space⊆O:=by
    rintro x ⟨y,hy,rfl⟩
    exact R.inside hy
  have hQR:S∪Q⊆interior (coordinateChart p '' R.complex.space):=
    hQN.trans (interior_mono (image_mono hNR))
  refine ⟨⟨R.complex,R.finite_faces,R.manifold,R.connected,hRO,
    (subset_union_left.trans hQR).trans interior_subset,?_⟩,subset_union_right.trans hQR⟩
  exact hsat

end RauzyN4.OriginalPLSurfaceCore
end -- close exact source noncomputable section
end EndBoundaryPart1

section EndBoundaryPart2

/-! Nested ACTUAL connected finite PL 3-cores, not the merely compact filled
sets from the earlier pi0 resolution. Every stage has the same original labels
and an actual finite closed boundary surface for each persistent branch. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalSurfaceCoreExhaustion
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFiniteTails OriginalEndSurfaceSelection
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

theorem core_compact (C:EndSurfaceCore O hO p) : IsCompact C.carrier :=
  (isPolyhedron_space C.complex).isCompact.image (coordinateChart_open p).continuous

def surfaceIndex (C:EndSurfaceCore O hO p) (i:Index O) :
    ConnectedComponents (boundaryComplex 3 C.complex).space := by
  letI:=actualComplementFinite O hO
  exact selectBoundary O C.complex C.manifold (by simp [R3Coordinates]) C.connected
    (coordinateChart p) (coordinateChart_open p) C.inside i

def surface (C:EndSurfaceCore O hO p) (i:Index O) : Set SphereThree :=
  boundaryCarrier C.complex (coordinateChart p) (surfaceIndex C i)

theorem surfaceIndex_injective (C:EndSurfaceCore O hO p) : Function.Injective (surfaceIndex C) := by
  letI:=actualComplementFinite O hO
  exact selectBoundary_injective O hO.open_domain C.complex C.manifold (by simp [R3Coordinates]) C.connected
    (coordinateChart p) (coordinateChart_open p) C.inside (originalBase O hO) C.contains_separator

theorem surface_inner_frontier (C:EndSurfaceCore O hO p) (i:Index O) :
    Subtype.val '' frontier ((Subtype.val:O → SphereThree) ⁻¹' tail O C.carrier i)=surface C i := by
  letI:=actualComplementFinite O hO
  exact selected_surface_is_original_inner_frontier O hO.open_domain C.complex C.manifold
    (by simp [R3Coordinates]) C.connected (coordinateChart p) (coordinateChart_open p) C.inside i

theorem surface_ambient_region_frontier (C:EndSurfaceCore O hO p) (i:Index O) :
    frontier (OriginalFiniteTails.region O C.carrier i)=surface C i := by
  letI:=actualComplementFinite O hO
  exact selectBoundary_frontier O C.complex C.manifold (by simp [R3Coordinates]) C.connected
    (coordinateChart p) (coordinateChart_open p) C.inside i

theorem surface_subset_core (C:EndSurfaceCore O hO p) (i:Index O) : surface C i⊆C.carrier :=
  boundaryCarrier_subset_core C.complex (coordinateChart p) _

theorem surface_subset_frontier (C:EndSurfaceCore O hO p) (i:Index O) :
    surface C i⊆frontier C.carrier := by
  rw [←surface_ambient_region_frontier]
  exact (frontier_connectedComponentIn_subset C.carrierᶜ _).trans (frontier_compl _).subset

theorem surface_finite_closed_PL_model (C:EndSurfaceCore O hO p) (i:Index O) :
    ∃L:Geometry.SimplicialComplex ℝ R3Coordinates,L.faces.Finite ∧
      IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧ surface C i=coordinateChart p '' L.space := by
  let B:=boundaryComplex 3 C.complex
  letI:Finite B.faces:=(boundaryComplex_faces_finite 3 C.complex).to_subtype
  exact ⟨connectedComponentComplex B (surfaceIndex C i),connectedComponentComplex_faces_finite B _,
    (isCombinatorialManifold_boundaryComplex C.complex C.manifold).connectedComponentComplex _,
    isConnected_connectedComponentComplex_space B _,rfl⟩

theorem surface_nonempty (C:EndSurfaceCore O hO p) (i:Index O) : (surface C i).Nonempty := by
  obtain ⟨L,_,_,hc,he⟩:=surface_finite_closed_PL_model C i
  rw [he]
  exact hc.nonempty.image _

theorem surfaces_disjoint (C:EndSurfaceCore O hO p) : Pairwise fun i j=>Disjoint (surface C i) (surface C j) := by
  intro i j hij
  exact (Set.disjoint_image_iff (coordinateChart_open p).injective).mpr
    (pairwise_disjoint_connectedComponentComplex_space (boundaryComplex 3 C.complex)
      ((surfaceIndex_injective C).ne hij))

variable (O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) (hp:p∉O)

def chooseCore (Q:Set SphereThree) (hQ:IsCompact Q) (hQO:Q⊆O) : EndSurfaceCore O hO p :=
  Classical.choose (exists_cofinal_end_surface_core O hO p hp Q hQ hQO)
theorem chooseCore_contains (Q:Set SphereThree) (hQ:IsCompact Q) (hQO:Q⊆O) :
    Q⊆interior (chooseCore O hO p hp Q hQ hQO).carrier :=
  Classical.choose_spec (exists_cofinal_end_surface_core O hO p hp Q hQ hQO)

def nextCore (n:ℕ) (C:EndSurfaceCore O hO p) : EndSurfaceCore O hO p :=
  chooseCore O hO p hp (C.carrier∪OriginalEndThreads.compactSequence O hO.open_domain n)
    ((core_compact C).union (OriginalEndThreads.compactSequence_compact O hO.open_domain n))
    (union_subset C.inside (OriginalEndThreads.compactSequence_inside O hO.open_domain n))

def sequence : ℕ → EndSurfaceCore O hO p :=
  Nat.rec (chooseCore O hO p hp ∅ isCompact_empty (empty_subset O))
    (fun n C=>nextCore O hO p hp n C)

theorem sequence_nested (n:ℕ) :
    (sequence O hO p hp n).carrier⊆interior (sequence O hO p hp (n+1)).carrier :=
  subset_union_left.trans (chooseCore_contains O hO p hp
    ((sequence O hO p hp n).carrier∪OriginalEndThreads.compactSequence O hO.open_domain n)
    ((core_compact (sequence O hO p hp n)).union
      (OriginalEndThreads.compactSequence_compact O hO.open_domain n))
    (union_subset (sequence O hO p hp n).inside
      (OriginalEndThreads.compactSequence_inside O hO.open_domain n)))

theorem sequence_mono : Monotone (fun n=>(sequence O hO p hp n).carrier) :=
  monotone_nat_of_le_succ (fun n=>(sequence_nested O hO p hp n).trans interior_subset)

theorem sequence_compact_cofinal (K:Set SphereThree) (hK:IsCompact K) (hKO:K⊆O) :
    ∃n,K⊆interior (sequence O hO p hp n).carrier := by
  obtain ⟨n,hn⟩:=OriginalEndThreads.compactSequence_cofinal O hO.open_domain K hK hKO
  exact ⟨n+1,hn.trans (subset_union_right.trans (chooseCore_contains O hO p hp
    ((sequence O hO p hp n).carrier∪OriginalEndThreads.compactSequence O hO.open_domain n)
    ((core_compact (sequence O hO p hp n)).union
      (OriginalEndThreads.compactSequence_compact O hO.open_domain n))
    (union_subset (sequence O hO p hp n).inside
      (OriginalEndThreads.compactSequence_inside O hO.open_domain n))))⟩

theorem sequence_covers : ⋃n,(sequence O hO p hp n).carrier=O := by
  apply Subset.antisymm (iUnion_subset (fun n=>(sequence O hO p hp n).inside))
  intro x hx
  obtain ⟨n,hn⟩:=sequence_compact_cofinal O hO p hp {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  exact mem_iUnion.mpr ⟨n,interior_subset (hn (mem_singleton x))⟩

theorem same_label_regions_nested {m n:ℕ} (hmn:m≤n) (i:Index O) :
    OriginalFiniteTails.region O (sequence O hO p hp n).carrier i⊆
      OriginalFiniteTails.region O (sequence O hO p hp m).carrier i :=
  OriginalEndResolution.region_antitone O (sequence_mono O hO p hp hmn) i

theorem different_stages_surfaces_disjoint {m n:ℕ} (hmn:m<n) (i j:Index O) :
    Disjoint (surface (sequence O hO p hp m) i) (surface (sequence O hO p hp n) j) := by
  have hmn' : (sequence O hO p hp m).carrier⊆interior (sequence O hO p hp n).carrier :=
    (sequence_nested O hO p hp m).trans (interior_mono (sequence_mono O hO p hp (Nat.succ_le_of_lt hmn)))
  apply disjoint_left.mpr
  intro x hx hy
  exact (surface_subset_frontier (sequence O hO p hp n) j hy).2
    (hmn' (surface_subset_core (sequence O hO p hp m) i hx))

end RauzyN4.OriginalSurfaceCoreExhaustion
end -- close exact source noncomputable section
end EndBoundaryPart2

section EndBoundaryPart3

/-! Exact division of actual finite-core boundary components: persistent
original end surfaces versus compact cavities wholly inside the original O. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalBoundaryCavityClassification
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFiniteTails OriginalEndSurfaceSelection
open OriginalSurfaceCoreExhaustion ActualPLExteriorFrontier
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

theorem exterior_meeting_original_complement_is_labelled (C:EndSurfaceCore O hO p)
    {x:SphereThree} (hx:x∉C.carrier)
    (he:(closure (connectedComponentIn C.carrierᶜ x)∩Oᶜ).Nonempty) :
    ∃i:Index O,connectedComponentIn C.carrierᶜ x=OriginalFiniteTails.region O C.carrier i := by
  letI:=actualComplementFinite O hO
  obtain ⟨a,hacl,haO⟩:=he
  have haK:a∈C.carrierᶜ:=fun hk=>haO (C.inside hk)
  have haW:=OriginalUnfilledTails.component_closed_inside_domain C.carrierᶜ hx haK hacl
  let aa:↥Oᶜ:=⟨a,haO⟩
  let i:Index O:=ConnectedComponents.mk aa
  have hai:a∈OriginalComplementComponents.piece O i:=(piece_class O i aa).mpr rfl
  have haR:=piece_in_region O C.carrier C.inside i hai
  exact ⟨i,(connectedComponentIn_eq haW).trans (connectedComponentIn_eq haR).symm⟩

theorem boundary_selected_iff_exterior_escapes (C:EndSurfaceCore O hO p)
    (j:ConnectedComponents (boundaryComplex 3 C.complex).space)
    {x:SphereThree} (hx:x∉C.carrier)
    (hfront:frontier (connectedComponentIn C.carrierᶜ x)=boundaryCarrier C.complex (coordinateChart p) j) :
    j∈range (surfaceIndex C) ↔ ¬ closure (connectedComponentIn C.carrierᶜ x)⊆O := by
  letI:=actualComplementFinite O hO
  constructor
  · rintro ⟨i,rfl⟩ hsub
    have he:frontier (connectedComponentIn C.carrierᶜ x)=
        frontier (OriginalFiniteTails.region O C.carrier i):=
      hfront.trans (surface_ambient_region_frontier C i).symm
    have heq:=actual_component_eq_of_frontier_eq C.complex C.manifold (by simp [R3Coordinates])
      C.connected (coordinateChart p) (coordinateChart_open p) hx
      (representative_outside_core O C.carrier C.inside i) he
    have ha:(OriginalComplementComponents.representative O i).val∈OriginalFiniteTails.region O C.carrier i:=
      mem_connectedComponentIn (representative_outside_core O C.carrier C.inside i)
    exact (OriginalComplementComponents.representative O i).property
      (hsub (subset_closure (heq.symm.subset ha)))
  · intro hn
    have he:(closure (connectedComponentIn C.carrierᶜ x)∩Oᶜ).Nonempty:=by
      by_contra hne
      apply hn
      intro a ha
      by_contra hao
      exact hne ⟨a,ha,hao⟩
    obtain ⟨i,hi⟩:=exterior_meeting_original_complement_is_labelled C hx he
    have hj: j=surfaceIndex C i:=selectBoundary_eq_of_frontier O C.complex C.manifold
      (by simp [R3Coordinates]) C.connected (coordinateChart p) (coordinateChart_open p) C.inside i j
      ((congrArg frontier hi).symm.trans hfront)
    exact ⟨i,hj.symm⟩

/-- A real exterior point is supplied, and the SAME region's closure is a
compact subset of O exactly when its boundary is not selected by any end. -/
theorem every_boundary_selected_or_compact_cavity (C:EndSurfaceCore O hO p)
    (j:ConnectedComponents (boundaryComplex 3 C.complex).space) :
    ∃x:SphereThree,x∉C.carrier ∧
      frontier (connectedComponentIn C.carrierᶜ x)=boundaryCarrier C.complex (coordinateChart p) j ∧
      (j∈range (surfaceIndex C) ↔ ¬ closure (connectedComponentIn C.carrierᶜ x)⊆O) ∧
      (j∉range (surfaceIndex C)  →  IsCompact (closure (connectedComponentIn C.carrierᶜ x)) ∧
        closure (connectedComponentIn C.carrierᶜ x)⊆O) := by
  obtain ⟨x,hx,hf⟩:=every_boundary_has_exterior_component C.complex C.manifold
    (by simp [R3Coordinates]) C.connected (coordinateChart p) (coordinateChart_open p) j
  have he:=boundary_selected_iff_exterior_escapes C j hx hf
  refine ⟨x,hx,hf,he,?_⟩
  intro hn
  exact ⟨isClosed_closure.isCompact,by
    by_contra hnot
    exact hn (he.mpr hnot)⟩

end RauzyN4.OriginalBoundaryCavityClassification
end -- close exact source noncomputable section
end EndBoundaryPart3

section EndBoundaryPart4

/-! Actual persistent end surfaces inherit the already paid EXTERIOR
incompressibility. Their maps are the original inclusions into the original
closed exterior, at every surface basepoint, not arbitrary group embeddings. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalIncompressibleEndSurfaces
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFiniteTails OriginalEndSurfaceSelection
open OriginalSurfaceCoreExhaustion
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

def originalSurfaceSubset (C:EndSurfaceCore O hO p) (i:Index O) :
    surface C i⊆O \ interior C.carrier :=
  fun _ hx=>⟨C.inside (surface_subset_core C i hx),(surface_subset_frontier C i hx).2⟩

def originalSurfaceInclusion (C:EndSurfaceCore O hO p) (i:Index O) :
    C(surface C i,↥(O \ interior C.carrier)):=ContinuousMap.inclusion (originalSurfaceSubset C i)

theorem coordinate_domain_image (hp:p∉O) :
    coordinateChart p '' ((coordinateChart p) ⁻¹' O)=O := by
  apply Set.image_preimage_eq_of_subset
  intro x hx
  obtain ⟨y,hy⟩:=domain_subset_range O p hp hx
  refine ⟨stableChart y,?_⟩
  simpa only [coordinateChart,Function.comp_apply,stableChart.symm_apply_apply] using hy

theorem image_closed_exterior (C:EndSurfaceCore O hO p) (hp:p∉O) :
    coordinateChart p '' (((coordinateChart p) ⁻¹' O) \ interior C.complex.space)=
      O \ interior C.carrier := by
  rw [Set.image_sdiff (coordinateChart_open p).injective,coordinate_domain_image hp,
    EmbeddedPLCoreCollar.image_interior (coordinateChart p) (coordinateChart_open p)]

theorem selected_original_surface_pi1_injective (C:EndSurfaceCore O hO p) (hp:p∉O)
    (i:Index O) (x:surface C i) :
    Function.Injective (FundamentalGroup.map (originalSurfaceInclusion C i) x) := by
  let V:Set R3Coordinates:=(coordinateChart p) ⁻¹' O
  let A:=coordinateCoreOf O p C.complex C.finite_faces C.manifold C.connected C.inside
  let j:=surfaceIndex C i
  let S:Set R3Coordinates:=(connectedComponentComplex (boundaryComplex 3 C.complex) j).space
  let W:Set R3Coordinates:=V \ interior C.complex.space
  have hSW:S⊆W:=ExteriorBoundaryInjectivity.boundaryComponent_subset_exterior C.complex C.manifold
    (by simp [R3Coordinates]) V A.inside j
  have hinj:∀y:S,Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSW) y):=by
    intro y
    exact ExteriorBoundaryInjectivity.exterior_saturated_boundary_injective V
      (hO.open_domain.preimage (coordinateChart_open p).continuous) (by simp [R3Coordinates])
      A C.saturated j y
  have himage:=EmbeddedInclusionFaithful.image_inclusion_injective (coordinateChart p)
    (coordinateChart_open p).isEmbedding hSW hinj
  have htarget:coordinateChart p '' W=O \ interior C.carrier:=image_closed_exterior C hp
  have transport (T:Set SphereThree) (hST:surface C i⊆T) (he:T=O \ interior C.carrier)
      (h:∀z:surface C i,Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hST) z)) :
      Function.Injective (FundamentalGroup.map (originalSurfaceInclusion C i) x) := by
    subst T
    exact h x
  exact transport _ (Set.image_mono hSW) htarget himage

def closedEndBranch (C:EndSurfaceCore O hO p) (i:Index O) : Set SphereThree :=
  surface C i∪tail O C.carrier i

def branchSubsetExterior (C:EndSurfaceCore O hO p) (i:Index O) :
    closedEndBranch C i⊆O \ interior C.carrier := by
  rintro x (hx|hx)
  · exact originalSurfaceSubset C i hx
  · exact ⟨hx.2,fun hi=>(connectedComponentIn_subset _ _ hx.1) (interior_subset hi)⟩

def surfaceToBranch (C:EndSurfaceCore O hO p) (i:Index O) :
    C(surface C i,closedEndBranch C i):=ContinuousMap.inclusion subset_union_left

/-- Incompressibility in the SAME selected closed end branch, not just in
the disjoint union of all exterior branches. Both arrows are literal inclusions. -/
theorem selected_original_branch_pi1_injective (C:EndSurfaceCore O hO p) (hp:p∉O)
    (i:Index O) (x:surface C i) :
    Function.Injective (FundamentalGroup.map (surfaceToBranch C i) x) := by
  let j:=surfaceToBranch C i
  let k:C(closedEndBranch C i,↥(O \ interior C.carrier)):=ContinuousMap.inclusion (branchSubsetExterior C i)
  have hn:(FundamentalGroup.map k (j x)).comp (FundamentalGroup.map j x)=
      FundamentalGroup.map (originalSurfaceInclusion C i) x:=by
    ext g
    induction g using Path.Homotopic.Quotient.ind with
    | mk q=>rfl
  intro g h he
  apply selected_original_surface_pi1_injective C hp i x
  rw [←hn]
  exact congrArg (FundamentalGroup.map k (j x)) he

theorem closedEndBranch_eq_original_relative_closure (C:EndSurfaceCore O hO p) (i:Index O) :
    closedEndBranch C i=closure (OriginalFiniteTails.region O C.carrier i)∩O := by
  ext x
  constructor
  · rintro (hs|ht)
    · exact ⟨frontier_subset_closure ((surface_ambient_region_frontier C i).symm.subset hs),
        C.inside (surface_subset_core C i hs)⟩
    · exact ⟨subset_closure ht.1,ht.2⟩
  · rintro ⟨hc,ho⟩
    by_cases ht:x∈OriginalFiniteTails.region O C.carrier i
    · exact Or.inr ⟨ht,ho⟩
    · exact Or.inl ((surface_ambient_region_frontier C i).subset
        ⟨hc,fun hi=>ht (interior_subset hi)⟩)

theorem closedEndBranch_isClosed_in_original_domain (C:EndSurfaceCore O hO p) (i:Index O) :
    IsClosed ((Subtype.val:O → SphereThree) ⁻¹' closedEndBranch C i) := by
  rw [closedEndBranch_eq_original_relative_closure]
  have he:(Subtype.val:O → SphereThree) ⁻¹' (closure (OriginalFiniteTails.region O C.carrier i)∩O)=
      (Subtype.val:O → SphereThree) ⁻¹' closure (OriginalFiniteTails.region O C.carrier i):=by
    ext x
    exact and_iff_left x.property
  rw [he]
  exact isClosed_closure.preimage continuous_subtype_val

end RauzyN4.OriginalIncompressibleEndSurfaces
end -- close exact source noncomputable section
end EndBoundaryPart4