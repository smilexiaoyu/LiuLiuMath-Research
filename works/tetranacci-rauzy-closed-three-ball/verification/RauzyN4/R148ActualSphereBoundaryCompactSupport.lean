import RauzyN4.R148SphereNeighborhoodColimitNaturality
import RauzyN4.R148BoundaryNeighborhoodComparison
import RauzyN4.R148NeighborhoodAmbientTransport
import RauzyN4.R148QZSphereCapNaturality
import RauzyN4.R148ActualSphereSides

/-! The actual complement of the entire original boundary has vanishing
compact-support H². This closes its cohomological input independently of
Poincare duality. The final H₁ statement explicitly retains cap surjectivity. -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
open scoped ContinuousMap
namespace RauzyN4.R148ActualSphereBoundaryCompactSupport
open R148InjectiveHomologyDual R148QZHomotopy R148QZRelativeCohomology
open R148PunctureNeighborhoodCohomology R148NeighborhoodAmbientTransport
open R148BoundaryNeighborhoodComparison R148ActualSphereCompactification R148ActualSphereSides
open R148SphereNeighborhoodCompactCohomology R148QZCompactSupport R148QZCompactSupportCap
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

section Parametrization
variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

/-- Surjective parametrization retains exactly the same ambient neighborhoods. -/
theorem neighborhoodPullback_injective_of_surjective
    (eX : C(X, E)) (eY : C(Y, E)) (g : C(X, Y))
    (hg : eY.comp g = eX) (hs : Function.Surjective g) (degree : ℕ) :
    Function.Injective (neighborhoodPullback eX eY g hg degree) := by
  have hzero (z : NeighborhoodCohomology eY degree)
      (hz : neighborhoodPullback eX eY g hg degree z = 0) : z = 0 := by
    obtain ⟨U, x, rfl⟩ := exists_representative eY degree z
    rw [neighborhoodPullback_ofNeighborhood] at hz
    obtain ⟨V, hUV, hxV⟩ := (ofNeighborhood_eq_zero_iff _ _ _ _).mp hz
    let W : AmbientNeighborhood eY := {
      carrier := V.carrier
      isOpen := V.isOpen
      contains := by
        rintro a ⟨y, rfl⟩
        obtain ⟨b, rfl⟩ := hs y
        have hb : eY (g b) = eX b := congrArg (fun k : C(X, E) => k b) hg
        rw [hb]
        exact V.contains ⟨b, rfl⟩ }
    have hUW : U ≤ W := hUV
    exact (ofNeighborhood_eq_zero_iff eY degree U x).mpr ⟨W, hUW, hxV⟩
  intro a b hab
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hab, sub_self]

end Parametrization

def boundarySphereParam : C(BoundarySpace, actualSphereBoundary) where
  toFun x := ⟨boundaryToSphere x, ⟨x, rfl⟩⟩
  continuous_toFun := boundaryToSphere.continuous.subtype_mk _

theorem boundarySphereParam_surjective : Function.Surjective boundarySphereParam := by
  intro y
  obtain ⟨x, hx⟩ := y.property
  exact ⟨x, Subtype.ext hx⟩

theorem boundarySphereParam_comp :
    (subsetEmbedding actualSphereBoundary).comp boundarySphereParam = boundaryToSphere := by
  ext x
  rfl

def sphereBoundaryToPlane :
    NeighborhoodCohomology (subsetEmbedding actualSphereBoundary) 1 →ₗ[R148QZRelativeCohomology.Scalars]
      BoundaryNeighborhoodCohomology 1 :=
  (ambientPullback planeToSphere boundaryAmbientInclusion 1).comp
    (neighborhoodPullback boundaryToSphere (subsetEmbedding actualSphereBoundary)
      boundarySphereParam boundarySphereParam_comp 1)

theorem sphereBoundaryToPlane_injective : Function.Injective sphereBoundaryToPlane :=
  (ambientPullback_injective planeToSphere planeToSphere_isOpenEmbedding boundaryAmbientInclusion 1).comp
    (neighborhoodPullback_injective_of_surjective boundaryToSphere
      (subsetEmbedding actualSphereBoundary) boundarySphereParam boundarySphereParam_comp
      boundarySphereParam_surjective 1)

theorem actualSphereBoundaryNeighborhoodH1IsZero :
    IsZero (ModuleCat.of R148QZRelativeCohomology.Scalars
      (NeighborhoodCohomology (subsetEmbedding actualSphereBoundary) 1)) := by
  letI := ModuleCat.subsingleton_of_isZero boundaryNeighborhoodH1IsZero
  letI : Subsingleton (NeighborhoodCohomology (subsetEmbedding actualSphereBoundary) 1) :=
    ⟨fun a b => sphereBoundaryToPlane_injective (Subsingleton.elim _ _)⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- Unconditional vanishing of the actual complement's compact-support cohomology. -/
theorem omegaCompactH2IsZero :
    IsZero (ModuleCat.of R148QZRelativeCohomology.Scalars
      (CompactCohomology (TopCat.of (omega : Set SphereThree)) 2)) := by
  letI := ModuleCat.subsingleton_of_isZero actualSphereBoundaryNeighborhoodH1IsZero
  let e := neighborhoodCompactEquiv actualSphereBoundary actualSphereBoundary_isClosed
  letI : Subsingleton (CompactCohomology (TopCat.of (omega : Set SphereThree)) 2) :=
    ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- The remaining input is precisely surjectivity of the genuine cap map. -/
theorem omegaH1IsZero_of_cap_surjective
    (hcap : Function.Surjective (sphereOpenCap omega omega_isOpen)) :
    IsZero (R148QZReducedH0.homology (TopCat.of (omega : Set SphereThree)) 1) := by
  letI := ModuleCat.subsingleton_of_isZero omegaCompactH2IsZero
  letI : Subsingleton (R148QZReducedH0.homology (TopCat.of (omega : Set SphereThree)) 1) :=
    ⟨fun a b => by
      obtain ⟨x, rfl⟩ := hcap a
      obtain ⟨y, rfl⟩ := hcap b
      exact congrArg (sphereOpenCap omega omega_isOpen) (Subsingleton.elim x y)⟩
  exact ModuleCat.isZero_of_subsingleton _

end RauzyN4.R148ActualSphereBoundaryCompactSupport
