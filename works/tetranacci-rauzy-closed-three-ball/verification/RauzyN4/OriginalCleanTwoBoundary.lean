import RauzyN4.RelativeCavityCleanComplement
import RauzyN4.OriginalClosedSideGeometry
import RauzyN4.OriginalRegionOppositeSide
import RauzyN4.ActualPLExteriorFrontier

/-! A connected actual finite PL core in a fixed original closed end,
containing the whole fixed root and leaving a connected original tail,
has exactly two literal boundary components: that root and one new end
surface. No product recognition or whole-core faithfulness is assumed. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCleanTwoBoundary
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalRelativeLayerSource OriginalIncompressibleEndSurfaces
open OriginalRegionLayerGeometry OriginalClosedSideGeometry OriginalRegionOppositeSide
open RelativeCavityCleanComplement MixedCoreGoal ActualPLExteriorFrontier
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

section Generic
variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

theorem opposite_component_eq (R A : Set X) (hR : IsOpen R)
    (hroot : frontier R ⊆ A) (hAR : A ⊆ closure R)
    (hop : IsConnected (closure R)ᶜ) {z : X} (hz : z ∈ (closure R)ᶜ) :
    connectedComponentIn Aᶜ z = (closure R)ᶜ := by
  have hzA : z ∉ A := fun ha => hz (hAR ha)
  apply Subset.antisymm
  · have hcover : connectedComponentIn Aᶜ z ⊆ R ∪ (closure R)ᶜ := by
      intro x hx
      by_cases hr : x ∈ R
      · exact Or.inl hr
      · refine Or.inr ?_
        intro hc
        exact connectedComponentIn_subset _ _ hx
          (hroot ⟨hc, fun hi => hr (interior_subset hi)⟩)
    exact isPreconnected_connectedComponentIn.subset_right_of_subset_union hR
      isClosed_closure.isOpen_compl
      (disjoint_left.mpr (fun x hx hn => hn (subset_closure hx))) hcover
      ⟨z, mem_connectedComponentIn hzA, hz⟩
  · exact hop.isPreconnected.subset_connectedComponentIn hz
      (fun x hx ha => hx (hAR ha))

end Generic

local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

/-- Two specific actual boundary indices are produced, and every boundary
component is proved to be one of them. The last equality is the true inner
frontier in the original domain, rather than the wild ambient frontier. -/
theorem exactly_two_actual_boundary_components
    (C : EndSurfaceCore O hO p) (i : Index O)
    (A : MultiCoreIn (endCoordinates C i))
    (hconn : IsConnected A.carrier)
    (hroot : rootCoordinates C i ⊆ A.carrier)
    (hclean : IsPathConnected
      (closedEndBranch C i \ (coordinateChart p '' A.carrier))) :
    ∃ r t : ConnectedComponents (boundaryComplex 3 A.complex).space,
      r ≠ t ∧
      (connectedComponentComplex (boundaryComplex 3 A.complex) r).space =
        rootCoordinates C i ∧
      (∀ j, j = r ∨ j = t) ∧
      frontier A.carrier = rootCoordinates C i ∪
        (connectedComponentComplex (boundaryComplex 3 A.complex) t).space ∧
      (Subtype.val : O → SphereThree) ''
        frontier ((Subtype.val : O → SphereThree) ⁻¹'
          (closedEndBranch C i \ (coordinateChart p '' A.carrier))) =
        coordinateChart p ''
          (connectedComponentComplex (boundaryComplex 3 A.complex) t).space := by
  let f := coordinateChart p
  let K : Set SphereThree := f '' A.carrier
  let R := regionOf C i
  let B := boundaryComplex 3 A.complex
  have hf := coordinateChart_open p
  have hdim : Module.finrank ℝ R3Coordinates = 3 := by simp [R3Coordinates]
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 A.complex).to_subtype
  have hK : IsClosed K := ((isPolyhedron_space A.complex).isCompact.image hf.continuous).isClosed
  have hKO : K ⊆ O := by
    rintro x ⟨y, hy, rfl⟩
    exact (branchSubsetExterior C i (A.inside hy)).1
  have hKR : K ⊆ closure R := by
    rintro x ⟨y, hy, rfl⟩
    have he := A.inside hy
    change f y ∈ closedEndBranch C i at he
    rw [closedEndBranch_eq_original_relative_closure] at he
    exact he.1
  have hrootOriginal : surface C i ⊆ K := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hroot hy, rfl⟩
  have hrootFrontier : frontier R ⊆ K := by
    change frontier (regionOf C i) ⊆ K
    rw [surface_ambient_region_frontier]
    exact hrootOriginal
  have hR : IsOpen R := regionOf_open C i
  have hop : IsConnected (closure R)ᶜ :=
    (original_opposite_side_pathConnected C i).isConnected
  have hfrOpp : frontier (closure R)ᶜ = surface C i := by
    calc
      frontier (closure R)ᶜ = frontier (closure R) := frontier_compl _
      _ = frontier R := by
        change frontier (closure (regionOf C i)) = frontier (regionOf C i)
        simp only [frontier, isClosed_closure.closure_eq, region_regular,
          (regionOf_open C i).interior_eq]
      _ = surface C i := surface_ambient_region_frontier C i
  have hKne : K.Nonempty := hconn.nonempty.image f
  let b : K := ⟨hKne.choose, hKne.choose_spec⟩
  obtain ⟨u, hu⟩ := hclean.nonempty
  have huRcl : u ∈ closure R := by
    have he := hu.1
    rw [closedEndBranch_eq_original_relative_closure] at he
    exact he.1
  have huR : u ∈ R := by
    by_contra hn
    exact hu.2 (hrootFrontier ⟨huRcl, fun hi => hn (interior_subset hi)⟩)
  have htailR : connectedComponentIn Kᶜ u ⊆ R :=
    component_stays_on_root_side R K hR hrootFrontier ⟨huR, hu.2⟩
  have hcleanSub : closedEndBranch C i \ K ⊆ connectedComponentIn Kᶜ u :=
    hclean.isConnected.isPreconnected.subset_connectedComponentIn hu
      (fun x hx => hx.2)
  have hinsame : ∀ x, x ∈ R → x ∉ K → x ∈ connectedComponentIn Kᶜ u := by
    intro x hxR hxK
    by_cases hxO : x ∈ O
    · apply hcleanSub
      exact ⟨(closedEndBranch_eq_original_relative_closure C i).symm.subset
        ⟨subset_closure hxR, hxO⟩, hxK⟩
    · obtain ⟨v, hvx, hvO⟩ := OriginalTailNoSplit.component_meets_original_domain
        O K hO.open_domain hK hKO b ⟨x, hxO⟩
      have hvR := component_stays_on_root_side R K hR hrootFrontier ⟨hxR, hxK⟩ hvx
      have hvu : v ∈ connectedComponentIn Kᶜ u := hcleanSub
        ⟨(closedEndBranch_eq_original_relative_closure C i).symm.subset
          ⟨subset_closure hvR, hvO⟩, connectedComponentIn_subset _ _ hvx⟩
      have he : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ u :=
        (connectedComponentIn_eq hvx).trans (connectedComponentIn_eq hvu).symm
      exact he.subset (mem_connectedComponentIn hxK)
  have hTailEq : connectedComponentIn Kᶜ u ∩ O = closedEndBranch C i \ K := by
    ext x
    constructor
    · rintro ⟨hx, hxO⟩
      exact ⟨(closedEndBranch_eq_original_relative_closure C i).symm.subset
        ⟨subset_closure (htailR hx), hxO⟩, connectedComponentIn_subset _ _ hx⟩
    · intro hx
      exact ⟨hcleanSub hx, (branchSubsetExterior C i hx.1).1⟩
  obtain ⟨z, hz⟩ := hop.nonempty
  have hzK : z ∉ K := fun hk => hz (hKR hk)
  have hout : connectedComponentIn Kᶜ z = (closure R)ᶜ :=
    opposite_component_eq R K hR hrootFrontier hKR hop hz
  obtain ⟨r, hr, hrUnique⟩ := actual_frontier_unique_component
    A.complex A.manifold hdim hconn f hf hzK
  obtain ⟨t, ht, htUnique⟩ := actual_frontier_unique_component
    A.complex A.manifold hdim hconn f hf hu.2
  have hrOriginal : f '' (connectedComponentComplex B r).space = surface C i := by
    change f '' (connectedComponentComplex (boundaryComplex 3 A.complex) r).space = _
    rw [← hr]
    change frontier (connectedComponentIn Kᶜ z) = _
    rw [hout, hfrOpp]
  have hrRoot : (connectedComponentComplex B r).space = rootCoordinates C i := by
    apply Set.image_injective.mpr hf.injective
    exact hrOriginal
  have hrt : r ≠ t := by
    intro he
    rw [he] at hr
    have heComp := actual_component_eq_of_frontier_eq A.complex A.manifold
      hdim hconn f hf hzK hu.2 (hr.trans ht.symm)
    have hzTail : z ∈ connectedComponentIn Kᶜ u :=
      heComp.subset (mem_connectedComponentIn hzK)
    exact hz (subset_closure (htailR hzTail))
  have hclasses : ∀ j : ConnectedComponents B.space, j = r ∨ j = t := by
    intro j
    obtain ⟨x, hxK, hxFront⟩ := every_boundary_has_exterior_component
      A.complex A.manifold hdim hconn f hf j
    by_cases hxcl : x ∈ closure R
    · have hxR : x ∈ R := by
        by_contra hn
        exact hxK (hrootFrontier ⟨hxcl, fun hi => hn (interior_subset hi)⟩)
      have hxu := hinsame x hxR hxK
      right
      apply htUnique j
      exact (congrArg frontier (connectedComponentIn_eq hxu)).trans hxFront
    · left
      apply hrUnique j
      have hxout := opposite_component_eq R K hR hrootFrontier hKR hop hxcl
      exact (congrArg frontier (hout.trans hxout.symm)).trans hxFront
  have hfront : frontier A.carrier = rootCoordinates C i ∪
      (connectedComponentComplex B t).space := by
    rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim A.complex A.manifold,
      ← iUnion_connectedComponentComplex_space B]
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      rcases hclasses j with rfl | rfl
      · exact Or.inl (hrRoot ▸ hj)
      · exact Or.inr hj
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨r, hrRoot.symm ▸ hx⟩
      · exact mem_iUnion.mpr ⟨t, hx⟩
  have hrelative : (Subtype.val : O → SphereThree) ''
      frontier ((Subtype.val : O → SphereThree) ⁻¹' (closedEndBranch C i \ K)) =
      f '' (connectedComponentComplex B t).space := by
    have hsub : f '' (connectedComponentComplex B t).space ⊆ K :=
      OriginalEndSurfaceSelection.boundaryCarrier_subset_core A.complex f t
    have h := OriginalEndSurfaceSelection.relative_tail_frontier O hO.open_domain
      K hKO u (f '' (connectedComponentComplex B t).space) ht hsub
    rwa [hTailEq] at h
  exact ⟨r, t, hrt, hrRoot, hclasses, hfront, hrelative⟩

end RauzyN4.OriginalCleanTwoBoundary
