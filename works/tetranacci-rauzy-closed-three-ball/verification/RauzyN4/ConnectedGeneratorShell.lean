import RauzyN4.OriginalExteriorCoreCertified

/-! Connected ordinary generator shells in the same original domain.

The ordinary shell may have several components.  We join all its actual
components to the fixed original anchor by finitely many paths in U, and
take an already certified connected PL neighbourhood of that compact hull.
Thus connectedness and retention of the whole prescribed compact set are
outputs.  The literal original generator map and tail capture are retained.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ConnectedGeneratorShell

open OrdinaryPLCore RelativeSurfaceGeometry TerminalGeneratorShell
open ActualPLCoreTransfer TuckerCompactSurgery
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Enlarge the whole finite PL carrier to a connected finite PL core in U.
The chosen anchor is also in its interior.  No connectedness of K is assumed. -/
theorem connected_enlargement
    (U : Set stablePlane) (hU : IsOpen U) (hconn : IsPathConnected U)
    (b : U) (K : Geometry.SimplicialComplex ℝ R3Coordinates) [Finite K.faces]
    (hKU : plCarrier K ⊆ U) :
    ∃ N : Geometry.SimplicialComplex ℝ R3Coordinates,
      N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
      IsCompact (plCarrier N) ∧ IsConnected (plCarrier N) ∧
      plCarrier K ⊆ interior (plCarrier N) ∧
      b.val ∈ interior (plCarrier N) ∧ plCarrier N ⊆ U := by
  letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  let component (c : ConnectedComponents K.space) : Set stablePlane :=
    plCarrier (connectedComponentComplex K c)
  have hcomponent_compact (c : ConnectedComponents K.space) :
      IsCompact (component c) := by
    letI : Finite (connectedComponentComplex K c).faces :=
      (connectedComponentComplex_faces_finite K c).to_subtype
    exact (isPolyhedron_space (connectedComponentComplex K c)).isCompact.image
      stableChart.symm.continuous
  have hcomponent_connected (c : ConnectedComponents K.space) :
      IsConnected (component c) :=
    (isConnected_connectedComponentComplex_space K c).image
      stableChart.symm stableChart.symm.continuous.continuousOn
  have hcomponent_inside (c : ConnectedComponents K.space) : component c ⊆ U :=
    (Set.image_mono (ActualCoreComponents.component_subset K c)).trans hKU
  choose z hz using fun c => (hcomponent_connected c).nonempty
  let point (c : ConnectedComponents K.space) : U :=
    ⟨z c, hcomponent_inside c (hz c)⟩
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hconn
  let path (c : ConnectedComponents K.space) : Path b (point c) :=
    PathConnectedSpace.somePath b (point c)
  let originalPath (c : ConnectedComponents K.space) : Path b.val (z c) :=
    (path c).map continuous_subtype_val
  let part : Option (ConnectedComponents K.space) → Set stablePlane :=
    fun i => i.elim {b.val} (fun c => component c ∪ Set.range (originalPath c))
  have hpart_compact (i : Option (ConnectedComponents K.space)) : IsCompact (part i) := by
    cases i with
    | none => exact isCompact_singleton
    | some c =>
      exact (hcomponent_compact c).union (isCompact_range (originalPath c).continuous)
  have hpart_connected (i : Option (ConnectedComponents K.space)) :
      IsConnected (part i) := by
    cases i with
    | none => exact isConnected_singleton
    | some c =>
      exact IsConnected.union ⟨z c, hz c, ⟨1, (originalPath c).target⟩⟩
        (hcomponent_connected c) (isConnected_range (originalPath c).continuous)
  have hbpart (i : Option (ConnectedComponents K.space)) : b.val ∈ part i := by
    cases i with
    | none => exact Set.mem_singleton b.val
    | some c => exact Or.inr ⟨0, (originalPath c).source⟩
  let H : Set stablePlane := ⋃ i, part i
  have hHcompact : IsCompact H := isCompact_iUnion hpart_compact
  have hbH : b.val ∈ H := Set.mem_iUnion.mpr ⟨none, hbpart none⟩
  have hHconnected : IsConnected H := by
    refine ⟨⟨b.val, hbH⟩, ?_⟩
    exact isPreconnected_iUnion ⟨b.val, Set.mem_iInter.mpr hbpart⟩
      (fun i => (hpart_connected i).isPreconnected)
  have hKH : plCarrier K ⊆ H := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨c, hyc⟩ := Set.mem_iUnion.mp
      ((iUnion_connectedComponentComplex_space K).symm.subset hy)
    exact Set.mem_iUnion.mpr ⟨some c, Or.inl ⟨y, hyc, rfl⟩⟩
  have hHU : H ⊆ U := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    cases i with
    | none =>
      change x = b.val at hi
      exact hi.symm ▸ b.property
    | some c =>
      change x ∈ component c ∪ Set.range (originalPath c) at hi
      rcases hi with hi | hi
      · exact hcomponent_inside c hi
      · obtain ⟨t, rfl⟩ := hi
        exact (path c t).property
  obtain ⟨N, hNfin, hN, hNc, hNconn, hHN, hNU⟩ :=
    original_connected_PL_neighborhood H U hHcompact hHconnected hU hHU
  exact ⟨N, hNfin, hN, hNc, hNconn, hKH.trans hHN, hHN hbH, hNU⟩

/-- A connected shell retains the entire prescribed compact set and the
entire previous generator, while carrying every original tail component.
Generation is inherited by the actual inclusion at the unchanged anchor. -/
theorem exists_connected_generator_shell
    {U : Set stablePlane} {b : U} (C : GeneratorCore U b)
    (hU : IsOpen U) (hconn : IsPathConnected U) (hT : PolyhedralTucker U)
    (D : Set stablePlane) (hD : IsCompact D) (hDU : D ⊆ U) :
    ∃ N : GeneratorCore U b,
      plCarrier C.complex ∪ D ⊆ interior (plCarrier N.complex) ∧
      Captures U (plCarrier C.complex) (plCarrier N.complex) := by
  letI : Finite C.complex.faces := C.finite_faces.to_subtype
  obtain ⟨K, hKfin, hK, hKc, hlarge, hKU, hcap⟩ :=
    exists_ordinary_generator_shell U (plCarrier C.complex) D
      hU hconn hT (plCarrier_polyhedral C.complex) C.inside hD hDU
  letI : Finite K.faces := hKfin.to_subtype
  obtain ⟨N, hNfin, hN, hNc, hNconn, hKN, hbN, hNU⟩ :=
    connected_enlargement U hU hconn b K hKU
  have hlargeN : plCarrier C.complex ∪ D ⊆ interior (plCarrier N) :=
    (hlarge.trans interior_subset).trans hKN
  have hCN : plCarrier C.complex ⊆ plCarrier N :=
    (Set.subset_union_left.trans hlargeN).trans interior_subset
  let G : GeneratorCore U b := {
    complex := N
    finite_faces := hNfin
    manifold := hN
    compact := hNc
    connected := hNconn
    inside := hNU
    base_mem := interior_subset hbN
    generates := Pi1InclusionHomeomorph.inclusion_pi1_surjective_of_smaller
      hCN hNU (⟨b.val, C.base_mem⟩ : plCarrier C.complex) C.generates }
  exact ⟨G, hlargeN, captures_mono U (plCarrier C.complex) (plCarrier K)
    (plCarrier N) (hKN.trans interior_subset) hcap⟩

end RauzyN4.ConnectedGeneratorShell
