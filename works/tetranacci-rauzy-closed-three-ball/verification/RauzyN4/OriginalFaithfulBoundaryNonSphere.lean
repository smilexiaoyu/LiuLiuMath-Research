import RauzyN4.OriginalFaithfulSlabFilling
import RauzyN4.EndCollarInterior
import RauzyN4.OriginalSurfaceEssentiality

/-!
The SAME sufficiently late new boundary is not a PL sphere.  If it were,
the original earlier-tail filling would give a compact ball.  The protected
old root lies in the relative interior of the actual core and outside that
ball.  The actual collar makes this relative interior path connected, so the
ball must be on the actual tail side.  The resulting compact containment of
the whole closed tail contradicts the already produced cofinal end system.
No product recognition or additional essential-surface hypothesis is used.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

namespace RauzyN4.OriginalFaithfulBoundaryNonSphere

open EssentialAnchorSeparation

/-- A ball with the relative dividing frontier must be on the exterior
side when the connected relative interior contains a point outside it. -/
theorem exterior_subset_of_relative_frontier
    {X : Type*} [TopologicalSpace X] {U Q B : Set X} {P : Set U}
    (hPc : IsClosed P)
    (hPi : IsPreconnected (interior P))
    (hPo : IsPreconnected Pᶜ)
    (hPf : frontier P = (Subtype.val : U → X) ⁻¹' B)
    (hQc : IsClosed Q) (hQU : Q ⊆ U) (hQf : frontier Q = B)
    (hQne : (interior Q).Nonempty)
    (hroot : ∃ x : U, x ∈ interior P ∧ x.val ∉ Q) :
    (Subtype.val : U → X) '' Pᶜ ⊆ Q := by
  have hdI : Disjoint ((Subtype.val : U → X) '' interior P) (frontier Q) := by
    apply disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ hx
    have hyf : y ∈ frontier P := hPf.symm.subset (hQf.subset hx)
    exact hyf.2 hy
  have hIout : (Subtype.val : U → X) '' interior P ⊆ Qᶜ := by
    rcases connected_avoiding_frontier
      (hPi.image _ continuous_subtype_val.continuousOn) hQc hdI with hin | hout
    · obtain ⟨x, hx, hxo⟩ := hroot
      exact (hxo (interior_subset (hin ⟨x, hx, rfl⟩))).elim
    · exact hout
  have hQout : interior Q ⊆ (Subtype.val : U → X) '' Pᶜ := by
    intro x hx
    let y : U := ⟨x, hQU (interior_subset hx)⟩
    refine ⟨y, ?_, rfl⟩
    intro hy
    have hyi : y ∈ interior P := by
      by_contra hni
      have hyf : y ∈ frontier P := ⟨subset_closure hy, hni⟩
      have hxf : x ∈ frontier Q := hQf.symm.subset (hPf.subset hyf)
      exact hxf.2 hx
    exact hIout ⟨y, hyi, rfl⟩ (interior_subset hx)
  have hdO : Disjoint ((Subtype.val : U → X) '' Pᶜ) (frontier Q) := by
    apply disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ hx
    exact hy (hPc.frontier_subset (hPf.symm.subset (hQf.subset hx)))
  rcases connected_avoiding_frontier
    (hPo.image _ continuous_subtype_val.continuousOn) hQc hdO with hin | hout
  · exact hin.trans interior_subset
  · obtain ⟨x, hx⟩ := hQne
    exact (hout (hQout hx) (interior_subset hx)).elim

end RauzyN4.OriginalFaithfulBoundaryNonSphere

namespace RauzyN4.OriginalFaithfulTailCollar

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalLayerPolyhedron OriginalRelativeLayerSource OriginalClosedSideGeometry
open OriginalRootNormalMinimalCore TerminalCollarPrimitives

local instance nonsphereCoreCoordinateDecidableEq : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {n : ℕ} {i : Index O}
  {b : surface (sequence O hO p hp n) i}

/-- This is the relative interior in the fixed closed end; it contains
the protected old root.  The same actual collar pays its connectivity. -/
theorem left_interior_pathConnected (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hfront : frontier d.state.core.carrier =
      rootCoordinates (sequence O hO p hp n) i ∪ boundary d t)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    IsPathConnected (interior (leftSide d)) := by
  letI : Finite (boundaryComplex 3 d.state.core.complex).faces :=
    (boundaryComplex_faces_finite 3 d.state.core.complex).to_subtype
  let L := connectedComponentComplex (boundaryComplex 3 d.state.core.complex) t
  letI : Finite L.faces :=
    (connectedComponentComplex_faces_finite (boundaryComplex 3 d.state.core.complex) t).to_subtype
  letI : CompactSpace (boundary d t) :=
    isCompact_iff_compactSpace.mp (SimplicialComplex.isCompact_geometricSpace L)
  letI : PathConnectedSpace (boundary d t) :=
    isPathConnected_iff_pathConnectedSpace.mp (boundary_pathConnected d t)
  letI : PathConnectedSpace (leftSide d) :=
    isPathConnected_iff_pathConnectedSpace.mp (left_pathConnected d)
  obtain ⟨c⟩ := exists_boundary_collar d t hdis
  obtain ⟨hc, hm, hl, hr⟩ := actual_closed_cover d t hfront hdis
  obtain ⟨c', _, hside, _, _, _⟩ :=
    TerminalCollaredCover.exists_open_cover_of_closed_cover c hc hm hl hr
  let e := EndCollarInterior.intermediateDomainHomotopyEquiv c'
    (left_frontier d t hfront hdis).subset hside (Subset.refl _) interior_subset
  letI : PathConnectedSpace (interior (leftSide d)) :=
    DifferentialGeometry.Topology.pathConnectedSpace_of_homotopyEquiv e.symm
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

end RauzyN4.OriginalFaithfulTailCollar

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains R148ActualSphereCompactification FiniteCapDecomposition
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalFaithfulTailCollar
open OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalSphereConfinementGoal OriginalTerminalTailFilling GeometricEngulfingGoal
open OriginalClosedSideGeometry OriginalFaithfulBoundaryNonSphere

local instance nonsphereSystemCoordinateDecidableEq : DecidableEq R3Coordinates := Classical.decEq _
variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

theorem System.new_surface_subset_original_open_end (d : System O hO p hp)
    (j : ℕ) (i : Index O) :
    d.newSurface j i ⊆
      OriginalFiniteTails.tail O (sequence O hO p hp (d.stage j)).carrier i := by
  rintro x ⟨y, hy, rfl⟩
  rcases boundaryInside (d.core j i) (d.newIndex j i) hy with hs | ht
  · obtain ⟨z, hz, he⟩ := hs
    have hzy : z = y := (coordinateChart_open p).injective he
    exact (disjoint_left.mp (d.new_disjoint_root j i) hy (hzy ▸ hz)).elim
  · exact ht

private theorem coordinate_sphere_to_plane {S : Set R3Coordinates}
    (hS : IsPLSphere 2 S) :
    IsPLSphere 2 (planeEuclideanHomeomorph '' (stableChart.symm '' S)) := by
  let e : R3Coordinates ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hpw := isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ
  have hpwS := hpw.mono_of_isPolyhedron hS.isPolyhedron (subset_univ S)
  have he : IsPLHomeomorphOn e S (e '' S) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hS.isPolyhedron
      hpwS e.injective.injOn.bijOn_image
  have him : planeEuclideanHomeomorph '' (stableChart.symm '' S) = e '' S := by
    rw [image_image]
    apply congrArg (fun f : R3Coordinates → EuclideanSpace ℝ (Fin 3) => f '' S)
    funext x
    ext a
    fin_cases a <;> rfl
  rw [him]
  exact hS.of_isPLHomeomorphOn he

/-- No late spherical new boundary can bound its required ball without
trapping this same noncompact, cofinal closed tail in that compact ball. -/
theorem System.new_boundary_not_sphere_of_filling (d : System O hO p hp)
    (j : ℕ) (i : Index O)
    (hfill : TailSphereFilling O hO p (sequence O hO p hp (d.stage j))) :
    ¬ IsPLSphere 2 (boundary (d.core j i) (d.newIndex j i)) := by
  intro hsphere
  let C := sequence O hO p hp (d.stage j)
  let a := d.core j i
  let S := boundary a (d.newIndex j i)
  let PS : Set stablePlane := stableChart.symm '' S
  have hPS : IsPLSphere 2 (planeEuclideanHomeomorph '' PS) :=
    coordinate_sphere_to_plane hsphere
  have hSim : chartMap p '' PS = d.newSurface j i := by
    dsimp only [PS]
    rw [image_image]
    rfl
  have hSin : chartMap p '' PS ⊆ OriginalFiniteTails.tail O C.carrier i := by
    rw [hSim]
    exact d.new_surface_subset_original_open_end j i
  obtain ⟨B, hBc, hBS, hB, hBi⟩ := hfill i PS hPS hSin
  let Q : Set R3Coordinates := stableChart '' B
  have hQc : IsCompact Q := hBc.image stableChart.continuous
  have hQfr : frontier Q = S := by
    change frontier (stableChart '' B) = S
    rw [← stableChart.image_frontier, hBS]
    change stableChart '' (stableChart.symm '' S) = S
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [stableChart.apply_symm_apply] using hz
    · intro hx
      exact ⟨stableChart.symm x, ⟨x, hx, rfl⟩, stableChart.apply_symm_apply x⟩
  have hQim : coordinateChart p '' Q = chartMap p '' B := by
    dsimp only [Q]
    rw [image_image]
    apply congrArg (fun f : stablePlane → SphereThree => f '' B)
    funext x
    change chartMap p (stableChart.symm (stableChart x)) = chartMap p x
    rw [stableChart.symm_apply_apply]
  have hQU : Q ⊆ endCoordinates C i := by
    intro x hx
    exact Or.inr (hBi (hQim.subset ⟨x, hx, rfl⟩))
  have hQne : (interior Q).Nonempty := by
    obtain ⟨z, hz⟩ := (hB.isConnected_interior_of_finrank (by simp)).nonempty
    rw [← planeEuclideanHomeomorph.image_interior] at hz
    obtain ⟨y, hy, _⟩ := hz
    exact ⟨stableChart y, (stableChart.image_interior B).subset ⟨y, hy, rfl⟩⟩
  have hPf : frontier (leftSide a) =
      (Subtype.val : endCoordinates C i → R3Coordinates) ⁻¹' S :=
    (left_frontier a (d.newIndex j i) (d.frontier_eq_root_union_new j i)
      (d.new_disjoint_root j i)).trans
      (RelativeRegularClosedCover.range_subtype_inclusion (boundaryInside a (d.newIndex j i)))
  let r : endCoordinates C i :=
    ⟨a.coordinateBase.val, a.state.core.inside (a.state.root_inside a.coordinateBase.property)⟩
  have hr : r ∈ interior (leftSide a) :=
    root_preimage_interior a a.coordinateBase.property
  have hrout : r.val ∉ Q := by
    intro hrQ
    have hrt := hBi (hQim.subset ⟨r.val, hrQ, rfl⟩)
    exact connectedComponentIn_subset _ _ hrt.1
      (surface_subset_core C i ⟨a.coordinateBase.val, a.coordinateBase.property, rfl⟩)
  have hcap : (Subtype.val : endCoordinates C i → R3Coordinates) '' (leftSide a)ᶜ ⊆ Q :=
    exterior_subset_of_relative_frontier
      ((isPolyhedron_space a.state.core.complex).isClosed.preimage continuous_subtype_val)
      (left_interior_pathConnected a (d.newIndex j i)
        (d.frontier_eq_root_union_new j i) (d.new_disjoint_root j i)).isConnected.isPreconnected
      (outside_pathConnected a).isConnected.isPreconnected hPf hQc.isClosed hQU hQfr hQne
      ⟨r, hr, hrout⟩
  let Qs : Set SphereThree := chartMap p '' B
  have hQsc : IsCompact Qs := hBc.image (chartMap p).continuous
  have hQsO : Qs ⊆ O := fun _ hx => (hBi hx).2
  have htailQ : d.tail j i ⊆ Qs := by
    intro x hx
    have hxO : x ∈ O := (d.tail_subset_original_open_end j i hx).2
    obtain ⟨z, hz⟩ := domain_subset_range O p hp hxO
    let y := stableChart z
    have hyx : coordinateChart p y = x := by
      simpa only [y, coordinateChart, Function.comp_apply,
        stableChart.symm_apply_apply] using hz
    let u : endCoordinates C i := ⟨y, by
      change coordinateChart p y ∈ closedEndBranch C i
      rw [hyx]
      exact hx.1⟩
    have hu : u ∈ (leftSide a)ᶜ := by
      intro huA
      exact hx.2 ⟨y, huA, hyx⟩
    exact hQim.subset ⟨y, hcap ⟨u, hu, rfl⟩, hyx⟩
  have hclosedQ : d.closedTail j i ⊆ Qs := by
    rintro x ⟨y, hy, rfl⟩
    exact closure_minimal (preimage_mono htailQ)
      (hQsc.isClosed.preimage continuous_subtype_val) hy
  exact d.closedTail_not_subset_compact j i Qs hQsc hQsO hclosedQ

/-- A single original geometric threshold pays nonsphericity for every
new surface in every end of the same compatible family. -/
theorem System.eventually_new_boundary_nonspherical (d : System O hO p hp)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ i : Index O,
      ¬ IsPLSphere 2 (boundary (d.core j i) (d.newIndex j i)) := by
  obtain ⟨J, _, hconf⟩ :=
    OriginalGeometricConfinement.eventual_geometric_anchor O hO p hp hno
  refine ⟨J, ?_⟩
  intro j hj i
  have hn : J ≤ d.stage j := hj.trans (d.index_le_stage j)
  exact d.new_boundary_not_sphere_of_filling j i
    (tail_filling_of_confined O hO p hp hSF
      (sequence O hO p hp (d.stage j)) (hconf (d.stage j) hn))

end RauzyN4.OriginalFaithfulEndSystem
