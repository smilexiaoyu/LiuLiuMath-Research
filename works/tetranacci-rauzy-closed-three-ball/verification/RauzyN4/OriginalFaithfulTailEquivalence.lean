import RauzyN4.OriginalFaithfulTailGroups

/-! Return the same boundary-to-tail isomorphism to the ORIGINAL sphere.
The target is proved equal to the closure of the same actual open tail
relative to the original domain, not a replacement coordinate carrier. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulTailCollar

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalRelativeLayerSource OriginalClosedSideGeometry OriginalRootNormalMinimalCore

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {n : ℕ} {i : Index O}
  {b : surface (sequence O hO p hp n) i}

def originalOpenTail (d : Result O hO p hp n i b) : Set SphereThree :=
  closedEndBranch (sequence O hO p hp n) i \ d.originalCarrier

def originalTailClosure (d : Result O hO p hp n i b) : Set SphereThree :=
  (Subtype.val : O → SphereThree) ''
    closure ((Subtype.val : O → SphereThree) ⁻¹' originalOpenTail d)

theorem original_tail_frontier (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    (Subtype.val : O → SphereThree) ''
      frontier ((Subtype.val : O → SphereThree) ⁻¹' originalOpenTail d) =
        coordinateChart p '' boundary d t := by
  obtain ⟨r, t₀, _hrt, hr, hall, _hf, htail⟩ := d.two_actual_boundary_components
  have hne : t ≠ r := by
    intro he
    subst t
    obtain ⟨x, hx⟩ :=
      (isConnected_connectedComponentComplex_space (boundaryComplex 3 d.state.core.complex) r).nonempty
    exact disjoint_left.mp hdis hx (hr.subset hx)
  rcases hall t with h | h
  · exact (hne h).elim
  · subst t
    exact htail

theorem original_tailClosure_eq (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    originalTailClosure d = originalOpenTail d ∪ coordinateChart p '' boundary d t := by
  have hTO : originalOpenTail d ⊆ O :=
    fun x hx => (branchSubsetExterior (sequence O hO p hp n) i hx.1).1
  unfold originalTailClosure
  rw [closure_eq_self_union_frontier, Set.image_union, Subtype.image_preimage_coe,
    inter_eq_right.mpr hTO, original_tail_frontier d t hdis]

theorem original_right_image (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hfront : frontier d.state.core.carrier =
      rootCoordinates (sequence O hO p hp n) i ∪ boundary d t)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    (coordinateChart p ∘
      (Subtype.val : endCoordinates (sequence O hO p hp n) i → R3Coordinates)) '' rightSide d =
        originalTailClosure d := by
  let f := coordinateChart p ∘
    (Subtype.val : endCoordinates (sequence O hO p hp n) i → R3Coordinates)
  have hpre : (Subtype.val : endCoordinates (sequence O hO p hp n) i → R3Coordinates) ''
      (leftSide d)ᶜ = endCoordinates (sequence O hO p hp n) i \ d.state.core.carrier := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · rintro ⟨hyU, hyA⟩
      exact ⟨⟨y, hyU⟩, hyA, rfl⟩
  have hOutside : f '' (leftSide d)ᶜ = originalOpenTail d := by
    calc
      f '' (leftSide d)ᶜ = coordinateChart p ''
          ((Subtype.val : endCoordinates (sequence O hO p hp n) i → R3Coordinates) ''
            (leftSide d)ᶜ) := by
        rw [Set.image_image]
        rfl
      _ = coordinateChart p ''
          (endCoordinates (sequence O hO p hp n) i \ d.state.core.carrier) :=
        congrArg (Set.image (coordinateChart p)) hpre
      _ = originalOpenTail d := by
        change coordinateChart p ''
            (endCoordinates (sequence O hO p hp n) i \ d.state.core.carrier) =
          closedEndBranch (sequence O hO p hp n) i \
            (coordinateChart p '' d.state.core.carrier)
        rw [Set.image_sdiff (coordinateChart_open p).injective,
          end_image (sequence O hO p hp n) hp i]
  have hBoundary : f '' Set.range (ContinuousMap.inclusion (boundaryInside d t)) =
      coordinateChart p '' boundary d t := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(ContinuousMap.inclusion (boundaryInside d t)) ⟨z, hz⟩,
        ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  change f '' closure ((leftSide d)ᶜ) = _
  rw [closure_eq_self_union_frontier, frontier_compl, Set.image_union,
    left_frontier d t hfront hdis, hOutside, hBoundary,
    original_tailClosure_eq d t hdis]

def originalBoundaryInside (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    coordinateChart p '' boundary d t ⊆ originalTailClosure d :=
  subset_union_right.trans (original_tailClosure_eq d t hdis).symm.subset

def originalBoundaryInclusion (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    C(coordinateChart p '' boundary d t, originalTailClosure d) :=
  ContinuousMap.inclusion (originalBoundaryInside d t hdis)

/-- The literal original new surface includes isomorphically into the
literal original-domain closure of its same tail, at every original point. -/
theorem original_boundary_bijective (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hfront : frontier d.state.core.carrier =
      rootCoordinates (sequence O hO p hp n) i ∪ boundary d t)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i))
    (x : coordinateChart p '' boundary d t) :
    Function.Bijective (FundamentalGroup.map (originalBoundaryInclusion d t hdis) x) := by
  obtain ⟨hBQ, hbij⟩ := new_boundary_bijective d t hfront hdis
  let eS : boundary d t ≃ₜ coordinateChart p '' boundary d t :=
    (coordinateChart_open p).isEmbedding.homeomorphImage (boundary d t)
  obtain ⟨y, rfl⟩ := eS.surjective x
  let f₀ := coordinateChart p ∘
    (Subtype.val : endCoordinates (sequence O hO p hp n) i → R3Coordinates)
  have hf₀ : Topology.IsEmbedding f₀ :=
    (coordinateChart_open p).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  let eT : rightSide d ≃ₜ originalTailClosure d :=
    (hf₀.homeomorphImage (rightSide d)).trans
      (Homeomorph.setCongr (original_right_image d t hfront hdis))
  let s : C(boundary d t, coordinateChart p '' boundary d t) := ⟨eS, eS.continuous⟩
  let r : C(rightSide d, originalTailClosure d) := ⟨eT, eT.continuous⟩
  let c := rightBoundary d t hBQ
  let a := FundamentalGroup.map s y
  let g := FundamentalGroup.map c y
  let q := FundamentalGroup.map r (c y)
  let f := FundamentalGroup.map (originalBoundaryInclusion d t hdis) (s y)
  have ha : Function.Bijective a :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eS.symm.toHomotopyEquiv s (fun z => eS.symm_apply_apply z) y
  have hg : Function.Bijective g := hbij y
  have hq : Function.Bijective q :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eT.symm.toHomotopyEquiv r (fun z => eT.symm_apply_apply z) (c y)
  have triangle : f.comp a = q.comp g := by
    apply MonoidHom.ext
    intro u
    induction u using Path.Homotopic.Quotient.ind with
    | mk z => rfl
  constructor
  · intro u v huv
    obtain ⟨u', rfl⟩ := ha.2 u
    obtain ⟨v', rfl⟩ := ha.2 v
    apply congrArg a
    apply hg.1
    apply hq.1
    exact (DFunLike.congr_fun triangle u').symm.trans
      (huv.trans (DFunLike.congr_fun triangle v'))
  · intro z
    obtain ⟨v, hv⟩ := hq.2 z
    obtain ⟨u, hu⟩ := hg.2 v
    refine ⟨a u, ?_⟩
    exact (DFunLike.congr_fun triangle u).trans ((congrArg q hu).trans hv)

/-- All surface selection and all actual cover hypotheses are paid
inside this producer on the supplied faithful core. -/
theorem exists_original_tail_equivalence (d : Result O hO p hp n i b) :
    ∃ t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space,
      ∃ hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i),
        frontier d.state.core.carrier =
          rootCoordinates (sequence O hO p hp n) i ∪ boundary d t ∧
        ∀ x : coordinateChart p '' boundary d t,
          Function.Bijective (FundamentalGroup.map (originalBoundaryInclusion d t hdis) x) := by
  obtain ⟨t, hfront, hdis, _⟩ := exists_new_boundary_collar d
  exact ⟨t, hdis, hfront, original_boundary_bijective d t hfront hdis⟩

end RauzyN4.OriginalFaithfulTailCollar
