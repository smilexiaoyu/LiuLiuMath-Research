import RauzyN4.IntrinsicRootFaces
import RauzyN4.OriginalRootANRFinal
import RauzyN4.OriginalRootLocalHomology
import RauzyN4.RootArcs
import RauzyN4.MaximumNerveClosedCovers
import Mathlib.Topology.TietzeExtension
import RauzyN4.OriginalBoundaryClosedCarrierExtension

/-! Concrete bridge for the finite intersections of the twelve actual boundary
faces.  The bridge is deliberately formulated through `boundaryVal`: every
nonempty boundary joint is identified with the corresponding original root
joint, and the latter is then classified by the already proved finite root
atlas.  No nerve realization or path-counting statement is used here. -/
noncomputable section
open Set Topology
namespace RauzyN4.BoundaryRootIntersections
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

abbrev boundaryJoint (U : Finset (Fin 12)) : Set BoundarySpace :=
  ClosedCarrier.joint boundaryFace U

theorem boundaryJoint_mem_iff (U : Finset (Fin 12)) (x : BoundarySpace) :
    x ∈ boundaryJoint U ↔ ∀ r ∈ U, x ∈ boundaryFace r := Iff.rfl

/- The key geometric fact: a point of the actual boundary belongs to a
   selected finite family of faces exactly when its R4 value belongs to the
   corresponding complete root intersection.  The reverse inclusion uses an
   actual `liftRootPoint`, so this is an equality of the full sets, not just a
   map on selected vertices. -/
theorem boundaryVal_boundaryJoint_image {U : Finset (Fin 12)} (hU : U.Nonempty) :
    boundaryVal '' boundaryJoint U = rootJointSet U := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ∀ q ∈ rootFamily U, boundaryVal x ∈ translatedTile q
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simpa only [translatedTile_zero] using boundaryPoint_in_tile x
    · obtain ⟨r, hr, hqr⟩ := Finset.mem_image.mp hq
      subst q
      have hxr : boundaryVal x ∈ rootContact r := by
        exact hx r hr
      exact hxr.2
  · intro hy
    change ∀ q ∈ rootFamily U, y ∈ translatedTile q at hy
    obtain ⟨r, hr⟩ := hU
    have hroot : ∀ s ∈ U, y ∈ rootContact s := by
      intro s hs
      change y ∈ originalTile ∩ translatedTile (rootAt s)
      refine ⟨?_, ?_⟩
      · simpa only [translatedTile_zero] using hy 0 (rootFamily_zero U)
      · exact hy (rootAt s)
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
    have hyr : y ∈ rootContact r := hroot r hr
    refine ⟨liftRootPoint r y hyr, ?_, boundaryVal_liftRootPoint r y hyr⟩
    exact hroot

/- A homeomorphism of subtypes, obtained from the actual embedding of the
   boundary in R4 and the image equality above. -/
def boundaryJointHomeomorph (U : Finset (Fin 12)) (hU : U.Nonempty) :
    boundaryJoint U ≃ₜ rootJointSet U :=
  (boundaryVal_embedding.homeomorphImage (boundaryJoint U)).trans
    (Homeomorph.setCongr (boundaryVal_boundaryJoint_image hU))

theorem boundaryJoint_nonempty_iff {U : Finset (Fin 12)} (hU : U.Nonempty) :
    (boundaryJoint U).Nonempty ↔ U ∈ allowedRootFamilies := by
  constructor
  · rintro ⟨x, hx⟩
    apply (root_joint_nonempty_iff hU).mp
    rw [← boundaryVal_boundaryJoint_image hU]
    exact ⟨boundaryVal x, x, hx, rfl⟩
  · intro hA
    obtain ⟨y, hy⟩ := (root_joint_nonempty_iff hU).mpr hA
    rw [← boundaryVal_boundaryJoint_image hU] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, hx⟩

/- The exact finite boundary face table is the already verified 86-element
   root-family table, now with the actual relative boundary intersections. -/
def boundaryRootFaces : Finset (Finset (Fin 12)) := allowedRootFamilies

theorem boundaryRootFaces_card : boundaryRootFaces.card = 86 := by
  exact allowedRootFamilies_card

theorem boundaryRootFaces_exact (U : Finset (Fin 12)) :
    U ∈ boundaryRootFaces ↔ U.Nonempty ∧ (boundaryJoint U).Nonempty := by
  constructor
  · intro hA
    have hU : U.Nonempty := allowedRootFamilies_nonempty U hA
    exact ⟨hU, (boundaryJoint_nonempty_iff hU).mpr hA⟩
  · rintro ⟨hU, hJ⟩
    exact (boundaryJoint_nonempty_iff hU).mp hJ

/- Transfer of the one-point extensor certificate.  This helper is kept
   separate so that the pair and higher-cardinality branches below visibly
   use a real singleton subtype, rather than a rank or Euler-characteristic
   surrogate. -/
theorem rootJoint_tietze_of_singleton {U : Finset (Fin 12)} {x : R4}
    (hEq : rootJointSet U = {x}) : TietzeExtension.{u, 0} (rootJointSet U) := by
  have hx : x ∈ rootJointSet U := by
    rw [hEq]
    exact mem_singleton x
  letI : Nonempty (rootJointSet U) := ⟨⟨x, hx⟩⟩
  have hsub : (rootJointSet U).Subsingleton := by
    intro y hy z hz
    have hy' : y = x := by
      have : y ∈ ({x} : Set R4) := hEq ▸ hy
      exact mem_singleton_iff.mp this
    have hz' : z = x := by
      have : z ∈ ({x} : Set R4) := hEq ▸ hz
      exact mem_singleton_iff.mp this
    exact hy'.trans hz'.symm
  letI : Subsingleton (rootJointSet U) :=
    ⟨fun y z => Subtype.ext (hsub y.property z.property)⟩
  exact ExtensorModels.singleton_tietze

/- Every allowed original root joint has a genuine Tietze extension.  For one
   root this is the existing absolute extension of the complete root.  For a
   pair we use the complete point/arc classification.  For three or more
   selected roots the verified RootPointAtlas certificate makes the joint a
   singleton. -/
theorem rootJoint_tietze {U : Finset (Fin 12)} (hA : U ∈ allowedRootFamilies) :
    TietzeExtension.{u, 0} (rootJointSet U) := by
  by_cases h1 : U.card = 1
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
    subst U
    rw [OriginalIntegralHomology.root_singleton_family r]
    exact OriginalExtensor.original_roots_tietze r
  · by_cases h2 : U.card = 2
    · have hUn : U.Nonempty := allowedRootFamilies_nonempty U hA
      have hN : (rootJointSet U).Nonempty := (root_joint_nonempty_iff hUn).mpr hA
      rcases rootPair_complete_classification h2 with hEmpty | hPoint | hArc
      · exfalso
        rw [hEmpty] at hN
        simpa using hN
      · obtain ⟨x, hx⟩ := hPoint
        exact rootJoint_tietze_of_singleton hx
      · obtain ⟨e⟩ := hArc
        letI : TietzeExtension.{u, 0} ReversingZipper.Interval :=
          ExtensorModels.interval_tietze
        exact ExtensorModels.homeomorph_transfer e.symm
    · have hpos : 0 < U.card := Finset.card_pos.mpr (allowedRootFamilies_nonempty U hA)
      have hc : 3 ≤ U.card := by omega
      have hPoint : U ∈ pointRootFamilies :=
        Finset.mem_filter.mpr ⟨hA, Or.inl hc⟩
      obtain ⟨x,hx⟩ := point_root_joint_singleton hPoint
      exact rootJoint_tietze_of_singleton hx

/- The requested extensor on the actual boundary joint, obtained only after
   the preceding set-level homeomorphism has been established. -/
theorem boundaryJoint_tietze {U : Finset (Fin 12)} (hU : U.Nonempty)
    (hJ : (boundaryJoint U).Nonempty) :
    TietzeExtension.{u, 0} (boundaryJoint U) := by
  have hA : U ∈ allowedRootFamilies := (boundaryJoint_nonempty_iff hU).mp hJ
  letI : TietzeExtension.{u, 0} (rootJointSet U) := rootJoint_tietze hA
  exact ExtensorModels.homeomorph_transfer (boundaryJointHomeomorph U hU)

end RauzyN4.BoundaryRootIntersections
