import RauzyN4.R148ReferenceFacets
import RauzyN4.R148ReferenceFaceLabels
import RauzyN4.MaximumNerveClosedCovers

/-! The true closed face cover on the chosen reference frontier, and its
entire finite intersections. A compatible family is realized by one explicit
source-cube point. Incompatible families are excluded by actual coordinate
inequalities, not by a comparison of cardinalities.

For every nonempty family, the full intersection in the reference surface is
homeomorphic to the full compact convex intersection in Euclidean space.
The root-label comparison imports the exact membership theorem for all
finite label families. No identification of reference and actual boundary
points is asserted in this file. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.R148Reference
set_option autoImplicit false
set_option maxHeartbeats 6000000

def ambientFace (r : Fin 12) : Set E :=
  facet (facetPair r).1 (facetPair r).2

def referenceFace (r : Fin 12) : Set ReferenceSurface :=
  (Subtype.val : ReferenceSurface → E) ⁻¹' ambientFace r

def ambientJoint (U : Finset (Fin 12)) : Set E :=
  ClosedCarrier.joint ambientFace U

abbrev referenceJoint (U : Finset (Fin 12)) : Set ReferenceSurface :=
  ClosedCarrier.joint referenceFace U

theorem mem_ambientJoint (U : Finset (Fin 12)) (x : E) :
    x ∈ ambientJoint U ↔ ∀ r ∈ U, x ∈ ambientFace r := Iff.rfl

theorem mem_referenceJoint (U : Finset (Fin 12)) (x : ReferenceSurface) :
    x ∈ referenceJoint U ↔ ∀ r ∈ U, x ∈ referenceFace r := Iff.rfl

theorem referenceJoint_eq_preimage (U : Finset (Fin 12)) :
    referenceJoint U = (Subtype.val : ReferenceSurface → E) ⁻¹' ambientJoint U := rfl

theorem ambientFace_compact (r : Fin 12) : IsCompact (ambientFace r) :=
  facet_compact (facetPair r).1 (facetPair r).2

theorem ambientFace_closed (r : Fin 12) : IsClosed (ambientFace r) :=
  (ambientFace_compact r).isClosed

theorem ambientFace_convex (r : Fin 12) : Convex ℝ (ambientFace r) :=
  facet_convex (facetPair r).1 (facetPair r).2

theorem ambientFace_nonempty (r : Fin 12) : (ambientFace r).Nonempty :=
  facet_nonempty (facetPair r).1 (facetPair r).2 (facetPair_ne r)

theorem ambientFace_subset_frontier (r : Fin 12) : ambientFace r ⊆ frontier Z :=
  facet_subset_frontier (facetPair r).1 (facetPair r).2 (facetPair_ne r)

theorem referenceFace_closed (r : Fin 12) : IsClosed (referenceFace r) :=
  (ambientFace_closed r).preimage continuous_subtype_val

theorem referenceFace_cover (x : ReferenceSurface) : ∃ r, x ∈ referenceFace r := by
  obtain ⟨hZ, i, j, hij, he⟩ := (mem_frontier_Z_iff_saturated x.val).mp x.property
  obtain ⟨r, hr⟩ := distinctFacetPair_surjective ⟨(i, j), hij⟩
  have hp : facetPair r = (i, j) := congrArg Subtype.val hr
  refine ⟨r, ?_⟩
  change x.val ∈ facet (facetPair r).1 (facetPair r).2
  rw [hp]
  exact (mem_facet_iff x.val i j).mpr ⟨hZ, he⟩

theorem referenceFace_covers : (⋃ r : Fin 12, referenceFace r) = univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  obtain ⟨r, hr⟩ := referenceFace_cover x
  exact mem_iUnion.mpr ⟨r, hr⟩

theorem referenceFace_nonempty (r : Fin 12) : (referenceFace r).Nonempty := by
  obtain ⟨x, hx⟩ := ambientFace_nonempty r
  exact ⟨⟨x, ambientFace_subset_frontier r hx⟩, hx⟩

/-- The whole relative face maps onto the whole Euclidean face. -/
theorem referenceVal_face_image (r : Fin 12) :
    (Subtype.val : ReferenceSurface → E) '' referenceFace r = ambientFace r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, ambientFace_subset_frontier r hx⟩, hx, rfl⟩

def referenceFaceHomeomorph (r : Fin 12) : referenceFace r ≃ₜ ambientFace r :=
  ((Topology.IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : ReferenceSurface → E)).homeomorphImage
      (referenceFace r)).trans (Homeomorph.setCongr (referenceVal_face_image r))

theorem referenceFace_compact (r : Fin 12) : IsCompact (referenceFace r) := by
  apply (Topology.IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : ReferenceSurface → E)).isCompact_iff.mpr
  rw [referenceVal_face_image r]
  exact ambientFace_compact r

theorem ambientJoint_closed (U : Finset (Fin 12)) : IsClosed (ambientJoint U) :=
  ClosedCarrier.joint_closed ambientFace ambientFace_closed U

theorem ambientJoint_convex (U : Finset (Fin 12)) : Convex ℝ (ambientJoint U) := by
  have he : ambientJoint U = ⋂ r ∈ U, ambientFace r := by
    ext x
    simp [ambientJoint, ClosedCarrier.joint]
  rw [he]
  exact convex_iInter (fun r => convex_iInter (fun _ => ambientFace_convex r))

theorem ambientJoint_subset_frontier (U : Finset (Fin 12)) (hU : U.Nonempty) :
    ambientJoint U ⊆ frontier Z := by
  obtain ⟨r, hr⟩ := hU
  intro x hx
  exact ambientFace_subset_frontier r (hx r hr)

theorem ambientJoint_compact (U : Finset (Fin 12)) (hU : U.Nonempty) :
    IsCompact (ambientJoint U) := by
  obtain ⟨r, hr⟩ := hU
  exact (ambientFace_compact r).of_isClosed_subset (ambientJoint_closed U)
    (fun _ hx => hx r hr)

theorem referenceJoint_closed (U : Finset (Fin 12)) : IsClosed (referenceJoint U) :=
  ClosedCarrier.joint_closed referenceFace referenceFace_closed U

/-- Nonempty label families place their entire Euclidean intersection on
the frontier. This yields an equality of full image sets. -/
theorem referenceVal_joint_image (U : Finset (Fin 12)) (hU : U.Nonempty) :
    (Subtype.val : ReferenceSurface → E) '' referenceJoint U = ambientJoint U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, ambientJoint_subset_frontier U hU hx⟩, hx, rfl⟩

def referenceJointHomeomorph (U : Finset (Fin 12)) (hU : U.Nonempty) :
    referenceJoint U ≃ₜ ambientJoint U :=
  ((Topology.IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : ReferenceSurface → E)).homeomorphImage
      (referenceJoint U)).trans (Homeomorph.setCongr (referenceVal_joint_image U hU))

theorem referenceJoint_compact (U : Finset (Fin 12)) (hU : U.Nonempty) :
    IsCompact (referenceJoint U) := by
  apply (Topology.IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : ReferenceSurface → E)).isCompact_iff.mpr
  rw [referenceVal_joint_image U hU]
  exact ambientJoint_compact U hU

theorem referenceJoint_nonempty_iff_ambient (U : Finset (Fin 12)) (hU : U.Nonempty) :
    (referenceJoint U).Nonempty ↔ (ambientJoint U).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.val, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, ambientJoint_subset_frontier U hU hx⟩, hx⟩

/-- One explicit common source-cube point for each compatible family. -/
def compatibleCoefficients (U : Finset (Fin 12)) : Coefficients :=
  fun k => if ∃ r ∈ U, (facetPair r).1 = k then 1 else 0

theorem compatibleCoefficients_mem_cube (U : Finset (Fin 12)) :
    compatibleCoefficients U ∈ cube := by
  constructor
  · intro k
    dsimp [compatibleCoefficients]
    split_ifs <;> norm_num
  · intro k
    dsimp [compatibleCoefficients]
    split_ifs <;> norm_num

theorem compatibleCoefficients_first (U : Finset (Fin 12)) (r : Fin 12) (hr : r ∈ U) :
    compatibleCoefficients U (facetPair r).1 = 1 := by
  have he : ∃ s ∈ U, (facetPair s).1 = (facetPair r).1 := ⟨r, hr, rfl⟩
  simp [compatibleCoefficients, he]

theorem compatibleCoefficients_second (U : Finset (Fin 12)) (hU : facetCompatible U)
    (r : Fin 12) (hr : r ∈ U) :
    compatibleCoefficients U (facetPair r).2 = 0 := by
  have hn : ¬ ∃ s ∈ U, (facetPair s).1 = (facetPair r).2 := by
    rintro ⟨s, hs, he⟩
    exact hU s hs r hr he
  simp [compatibleCoefficients, hn]

theorem compatibleCoefficients_mem_ambientJoint (U : Finset (Fin 12))
    (hU : facetCompatible U) : L (compatibleCoefficients U) ∈ ambientJoint U := by
  intro r hr
  exact ⟨compatibleCoefficients U,
    ⟨compatibleCoefficients_mem_cube U, compatibleCoefficients_first U r hr,
      compatibleCoefficients_second U hU r hr⟩, rfl⟩

/-- If a coordinate were prescribed as both 1 and 0, the two saturated
differences would force another difference to be 2, contradicting Z's
actual defining inequalities. The reverse implication gives a cube point. -/
theorem ambientJoint_nonempty_iff_compatible (U : Finset (Fin 12)) :
    (ambientJoint U).Nonempty ↔ facetCompatible U := by
  constructor
  · rintro ⟨x, hx⟩ r hr s hs he
    obtain ⟨hZ, hfirst⟩ :=
      (mem_facet_iff x (facetPair r).1 (facetPair r).2).mp (hx r hr)
    have hsecond :=
      ((mem_facet_iff x (facetPair s).1 (facetPair s).2).mp (hx s hs)).2
    have hbound := (mem_Z_iff_differences x).mp hZ (facetPair s).1 (facetPair r).2
    rw [he] at hfirst
    linarith
  · intro hU
    exact ⟨L (compatibleCoefficients U), compatibleCoefficients_mem_ambientJoint U hU⟩

/-- An actual point in the relative joint, not just a positive table entry. -/
def referenceJointWitness (U : Finset (Fin 12)) (hU : U.Nonempty)
    (hC : facetCompatible U) : referenceJoint U :=
  ⟨⟨L (compatibleCoefficients U), ambientJoint_subset_frontier U hU
      (compatibleCoefficients_mem_ambientJoint U hC)⟩,
    compatibleCoefficients_mem_ambientJoint U hC⟩

theorem referenceJoint_nonempty_iff_compatible (U : Finset (Fin 12))
    (hU : U.Nonempty) : (referenceJoint U).Nonempty ↔ facetCompatible U :=
  (referenceJoint_nonempty_iff_ambient U hU).trans (ambientJoint_nonempty_iff_compatible U)

/-- Exact root-family membership is equivalent to nonempty actual reference
intersections, with the empty label family separated explicitly. -/
theorem referenceRootFaces_exact (U : Finset (Fin 12)) :
    U ∈ allowedRootFamilies ↔ U.Nonempty ∧ (referenceJoint U).Nonempty := by
  constructor
  · intro hA
    obtain ⟨hU, hC⟩ := (allowedRootFamilies_iff U).mp hA
    exact ⟨hU, (referenceJoint_nonempty_iff_compatible U hU).mpr hC⟩
  · rintro ⟨hU, hJ⟩
    exact (allowedRootFamilies_iff U).mpr
      ⟨hU, (referenceJoint_nonempty_iff_compatible U hU).mp hJ⟩

theorem referenceJoint_nonempty_iff_allowed (U : Finset (Fin 12)) (hU : U.Nonempty) :
    (referenceJoint U).Nonempty ↔ U ∈ allowedRootFamilies := by
  constructor
  · intro hJ
    exact (referenceRootFaces_exact U).mpr ⟨hU, hJ⟩
  · intro hA
    exact ((referenceRootFaces_exact U).mp hA).2

end RauzyN4.R148Reference
