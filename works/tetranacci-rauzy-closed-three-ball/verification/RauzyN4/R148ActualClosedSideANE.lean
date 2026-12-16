import RauzyN4.R148ActualEuclideanBoundarySphere
import RauzyN4.OriginalBoundaryANR
import RauzyN4.FiniteClosedPasting
import RauzyN4.MetricANRCriterion
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic

/-! Open-neighborhood retractions of BOTH entire actual closed Euclidean sides.

The compact side is the literal CB euclideanTile.  The other side is the
literal closure of CB euclideanOutside, which is noncompact.  A boundary ANR
retraction is glued to the identity on the full closed side.  This produces
metric ANE/ANR for arbitrary metric source/ambient spaces in any fixed universe.

The construction uses no collar or ambient straightening.  It makes no
assertion that an open complementary side is locally simply connected at the
frontier, or that either closed side is contractible or a three-ball. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualClosedSideANE

open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification

universe u v

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-- Literal inclusion of the ENTIRE subspace, with its original topology. -/
def subspaceInclusion {X : Type v} [TopologicalSpace X] (A : Set X) : C(A, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- General closed-side pasting lemma.  The actual applications below derive
the frontier retraction from the already proved original boundary ANR.

If V retracts to the whole frontier, N = interior C ∪ V contains ALL of C.
On N, the two closed relative pieces are C and closure(Cᶜ).  Their overlap is
exactly the frontier.  The second piece lies in V and uses its retraction;
the first uses identity.  Their agreement is the boundary fixed-point law. -/
theorem closedSide_neighborhoodRetraction_of_frontier
    {X : Type v} [TopologicalSpace X] (C : Set X) (hC : IsClosed C)
    (hfront : ANR.NeighborhoodRetraction (subspaceInclusion (frontier C))) :
    ANR.NeighborhoodRetraction (subspaceInclusion C) := by
  obtain ⟨V, hV, hSV, r, hr⟩ := hfront
  let N : Set X := interior C ∪ V
  have hCN : C ⊆ N := by
    intro x hx
    by_cases hi : x ∈ interior C
    · exact Or.inl hi
    · have hs : x ∈ frontier C := by
        rw [hC.frontier_eq]
        exact ⟨hx, hi⟩
      exact Or.inr (hSV ⟨x, hs⟩)
  let A : Set N := (Subtype.val : N → X) ⁻¹' C
  let B : Set N := (Subtype.val : N → X) ⁻¹' closure (Cᶜ)
  have hA : IsClosed A := hC.preimage continuous_subtype_val
  have hB : IsClosed B := isClosed_closure.preimage continuous_subtype_val
  have hBV (x : B) : ((x : N) : X) ∈ V := by
    have hnot : ((x : N) : X) ∉ interior C := by
      have hx : ((x : N) : X) ∈ closure (Cᶜ) := x.property
      rw [closure_compl] at hx
      exact hx
    rcases (show ((x : N) : X) ∈ interior C ∪ V from x.val.property) with hi | hv
    · exact (hnot hi).elim
    · exact hv
  let left : C(A, C) :=
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let toV : C(B, V) :=
    ⟨fun x => ⟨x.val.val, hBV x⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let frontierToC : C(frontier C, C) :=
    ⟨fun x => ⟨x.val, hC.frontier_subset x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let right : C(B, C) := frontierToC.comp (r.comp toV)
  have overlap (x : N) (hxA : x ∈ A) (hxB : x ∈ B) :
      left ⟨x, hxA⟩ = right ⟨x, hxB⟩ := by
    have hs : (x : X) ∈ frontier C := by
      rw [frontier_eq_closure_inter_closure, hC.closure_eq]
      exact ⟨hxA, hxB⟩
    have he : (r (toV ⟨x, hxB⟩) : X) = (x : X) :=
      congrArg (fun s : frontier C => (s : X)) (hr ⟨x.val, hs⟩)
    apply Subtype.ext
    exact he.symm
  let D : Bool → Set N
    | false => A
    | true => B
  have hD : ∀ b, IsClosed (D b) := by
    intro b
    cases b
    · exact hA
    · exact hB
  have hcover : (⋃ b, D b) = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : (x : X) ∈ C
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
    · exact Set.mem_iUnion.mpr ⟨true, subset_closure hx⟩
  let maps : ∀ b, C(D b, C)
    | false => left
    | true => right
  have agree : ∀ b c x (hb : x ∈ D b) (hc : x ∈ D c),
      maps b ⟨x, hb⟩ = maps c ⟨x, hc⟩ := by
    intro b c x hb hc
    cases b <;> cases c
    · rfl
    · exact overlap x hb hc
    · exact (overlap x hc hb).symm
    · rfl
  let R : C(N, C) := ClosedPasting.paste D hD hcover maps agree
  refine ⟨N, isOpen_interior.union hV, (fun x => hCN x.property), R, ?_⟩
  intro x
  have hR := ClosedPasting.paste_on D hD hcover maps agree false
    (⟨⟨x.val, hCN x.property⟩, x.property⟩ : D false)
  exact hR

/-- Full original boundary coordinates, with no sphere-chart assumption. -/
def boundaryCoordinates : C(BoundarySpace, Space3) where
  toFun x := planeEuclideanHomeomorph x.val
  continuous_toFun := planeEuclideanHomeomorph.continuous.comp continuous_subtype_val

theorem boundaryCoordinates_isClosedEmbedding : IsClosedEmbedding boundaryCoordinates := by
  have hsub : IsClosedEmbedding (fun x : BoundarySpace => (x : stablePlane)) :=
    isClosed_frontier.isClosedEmbedding_subtypeVal
  exact planeEuclideanHomeomorph.isClosedEmbedding.comp hsub

theorem boundaryCoordinates_range : range boundaryCoordinates = euclideanBoundary := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- This identifies the whole actual boundary in its literal CB coordinates. -/
def boundaryCoordinatesHomeomorph : BoundarySpace ≃ₜ euclideanBoundary :=
  boundaryCoordinates_isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr boundaryCoordinates_range)

@[simp] theorem boundaryCoordinatesHomeomorph_val (x : BoundarySpace) :
    (boundaryCoordinatesHomeomorph x : Space3) = boundaryCoordinates x := rfl

theorem euclideanBoundary_metricANR : ANR.MetricANR.{0,u} euclideanBoundary :=
  ANR.metricANR_of_homeomorph boundaryCoordinatesHomeomorph.symm
    BoundaryANR.original_boundary_ANR

/-- The identity of the entire Euclidean frontier extends to an actual open
neighborhood and is fixed pointwise on the entire frontier. -/
theorem euclideanBoundary_neighborhoodRetraction :
    ANR.NeighborhoodRetraction (subspaceInclusion euclideanBoundary) :=
  euclideanBoundary_metricANR Space3 inferInstance (subspaceInclusion euclideanBoundary)
    (IsClosedEmbedding.subtypeVal euclideanBoundary_isClosed)

/-- An open neighborhood retracts to the entire compact original tile,
fixing every interior and boundary point of the tile. -/
theorem euclideanTile_neighborhoodRetraction :
    ANR.NeighborhoodRetraction (subspaceInclusion euclideanTile) := by
  apply closedSide_neighborhoodRetraction_of_frontier euclideanTile euclideanTile_isClosed
  rw [← euclideanBoundary_eq_frontier]
  exact euclideanBoundary_neighborhoodRetraction

/-- The other entire closed side has the same whole frontier. -/
theorem closureOutside_frontier : frontier (closure euclideanOutside) = euclideanBoundary := by
  rw [closureOutside, frontier_compl, euclideanInside_isOpen.frontier_eq, closureInside]
  rw [euclideanBoundary_eq_frontier, euclideanTile_isClosed.frontier_eq,
    ← euclideanInside_eq_interior]

/-- Its literal interior is the original open exterior; this uses CB's
regular-closed tile identity, with no closed-side chart. -/
theorem closureOutside_interior : interior (closure euclideanOutside) = euclideanOutside := by
  rw [closureOutside, interior_compl, closureInside, euclideanOutside_eq_compl]

/-- No compactness is needed for the pasting construction on the exterior
closed side.  The target is literally closure euclideanOutside. -/
theorem closureOutside_neighborhoodRetraction :
    ANR.NeighborhoodRetraction (subspaceInclusion (closure euclideanOutside)) := by
  apply closedSide_neighborhoodRetraction_of_frontier (closure euclideanOutside) isClosed_closure
  rw [closureOutside_frontier]
  exact euclideanBoundary_neighborhoodRetraction

/-- Real-coordinate Tietze extension transferred to the actual Euclidean
topology.  The source universe u is arbitrary, not restricted to dimension 3. -/
theorem space3_tietze : TietzeExtension.{u,0} Space3 :=
  TietzeExtension.of_homeo
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph

/-- Any map from a closed subset of ANY metric source extends over an open
source neighborhood with every original prescribed value unchanged. -/
theorem euclideanTile_metricANE : ANR.MetricANE.{0,u} euclideanTile := by
  letI : TietzeExtension.{u,0} Space3 := space3_tietze
  exact ANR.neighborhoodRetraction_implies_metricANE
    (subspaceInclusion euclideanTile) euclideanTile_neighborhoodRetraction

theorem euclideanTile_metricANR : ANR.MetricANR.{0,u} euclideanTile :=
  ANR.metricANE_implies_ANR euclideanTile_metricANE

theorem closureOutside_metricANE : ANR.MetricANE.{0,u} (closure euclideanOutside) := by
  letI : TietzeExtension.{u,0} Space3 := space3_tietze
  exact ANR.neighborhoodRetraction_implies_metricANE
    (subspaceInclusion (closure euclideanOutside)) closureOutside_neighborhoodRetraction

theorem closureOutside_metricANR : ANR.MetricANR.{0,u} (closure euclideanOutside) :=
  ANR.metricANE_implies_ANR closureOutside_metricANE

/-- Explicit entire-tile extension interface, including the whole trace. -/
theorem euclideanTile_neighborhoodExtension {Y : Type u} [MetricSpace Y]
    (A : Set Y) (hA : IsClosed A) (f : C(A, euclideanTile)) :
    ∃ U : Set Y, IsOpen U ∧ ∃ (hAU : A ⊆ U) (F : C(U, euclideanTile)),
      ∀ a : A, F ⟨a.val, hAU a.property⟩ = f a :=
  euclideanTile_metricANE Y inferInstance A hA f

/-- The same unrestricted metric-source interface for the entire closed
exterior side.  It asserts neighborhood extension, not global extension. -/
theorem closureOutside_neighborhoodExtension {Y : Type u} [MetricSpace Y]
    (A : Set Y) (hA : IsClosed A) (f : C(A, closure euclideanOutside)) :
    ∃ U : Set Y, IsOpen U ∧ ∃ (hAU : A ⊆ U) (F : C(U, closure euclideanOutside)),
      ∀ a : A, F ⟨a.val, hAU a.property⟩ = f a :=
  closureOutside_metricANE Y inferInstance A hA f

end RauzyN4.R148ActualClosedSideANE
