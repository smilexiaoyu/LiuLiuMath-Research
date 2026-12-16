import RauzyN4.R148IntegerNeighborhoodCohomology
import RauzyN4.R148ActualSphereBoundaryCompactSupport

/-! Actual integral neighborhood H² of the original boundary in the ambient S³.

The transport uses the existing open chart, the literal inverse-image and
open-image neighborhoods, and the original boundary parametrization. Both
maps are proved bijective directly on colimit representatives. All topology
of the chart and boundary is imported unchanged; no ANR condition is imposed
on compact truncations, and no homeomorphism of the boundary with S² is used.
-/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.R148IntegerSphereBoundaryNeighborhood
open R148IntegerNeighborhoodCohomology
open R148PunctureNeighborhoodCohomology (AmbientNeighborhood reindexNeighborhood
  reindexNeighborhood_mono)
open R148NeighborhoodAmbientTransport (preimageNeighborhood preimageMap imageNeighborhood)
open R148ActualSphereCompactification
open R148BoundaryNeighborhoodComparison (boundaryAmbientInclusion)
open R148ActualSphereBoundaryCompactSupport (boundarySphereParam
  boundarySphereParam_comp boundarySphereParam_surjective)
open R148SphereNeighborhoodCompactCohomology (subsetEmbedding)
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section AmbientTransport
variable {X E F : Type}
variable [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]

/-- Open neighborhoods lying inside the actual chart image are cofinal. -/
theorem imageNeighborhood_cofinal (f : C(E, F)) (hf : Topology.IsOpenEmbedding f)
    (e : C(X, E)) (U : AmbientNeighborhood (f.comp e)) :
    ∃ V : AmbientNeighborhood e, U ≤ imageNeighborhood f hf e V := by
  refine ⟨preimageNeighborhood f e U, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact ha

theorem preimagePullback_square (f : C(E, F)) (e : C(X, E)) (degree : ℕ)
    (U V : AmbientNeighborhood (f.comp e)) (hUV : U ≤ V)
    (x : neighborhoodFamily (f.comp e) degree U) :
    integerCohomologyMap degree (TopCat.ofHom (preimageMap f V.carrier))
        (restriction (f.comp e) degree U V hUV x) =
      restriction e degree (preimageNeighborhood f e U) (preimageNeighborhood f e V)
        (show preimageNeighborhood f e U ≤ preimageNeighborhood f e V from
          fun _ hx => hUV hx)
        (integerCohomologyMap degree (TopCat.ofHom (preimageMap f U.carrier)) x) := by
  have hs : TopCat.ofHom (preimageMap f V.carrier) ≫ IntegerHomology.setInclusion hUV =
      IntegerHomology.setInclusion (show f ⁻¹' V.carrier ⊆ f ⁻¹' U.carrier from
        fun _ hx => hUV hx) ≫ TopCat.ofHom (preimageMap f U.carrier) := by
    ext a
    rfl
  change (integerCohomologyMap degree (IntegerHomology.setInclusion hUV) ≫
    integerCohomologyMap degree (TopCat.ofHom (preimageMap f V.carrier))) x =
      (integerCohomologyMap degree (TopCat.ofHom (preimageMap f U.carrier)) ≫
        integerCohomologyMap degree (IntegerHomology.setInclusion
          (show f ⁻¹' V.carrier ⊆ f ⁻¹' U.carrier from fun _ hx => hUV hx))) x
  rw [← integerCohomologyMap_comp, ← integerCohomologyMap_comp, hs]

def ambientStagePullback (f : C(E, F)) (e : C(X, E)) (degree : ℕ)
    (U : AmbientNeighborhood (f.comp e)) :
    neighborhoodFamily (f.comp e) degree U →ₗ[ℤ] NeighborhoodCohomology e degree :=
  (ofNeighborhood e degree (preimageNeighborhood f e U)).comp
    (integerCohomologyMap degree (TopCat.ofHom (preimageMap f U.carrier))).hom

theorem ambientStagePullback_compatible (f : C(E, F)) (e : C(X, E)) (degree : ℕ)
    (U V : AmbientNeighborhood (f.comp e)) (hUV : U ≤ V)
    (x : neighborhoodFamily (f.comp e) degree U) :
    ambientStagePullback f e degree V (restriction (f.comp e) degree U V hUV x) =
      ambientStagePullback f e degree U x := by
  change ofNeighborhood e degree (preimageNeighborhood f e V)
    (integerCohomologyMap degree (TopCat.ofHom (preimageMap f V.carrier))
      (restriction (f.comp e) degree U V hUV x)) = _
  rw [preimagePullback_square, ofNeighborhood_restriction]
  rfl

/-- The canonical ambient map is defined on representatives using the
inverse image of the ambient open set and pullback along the actual f. -/
def ambientPullback (f : C(E, F)) (e : C(X, E)) (degree : ℕ) :
    NeighborhoodCohomology (f.comp e) degree →ₗ[ℤ] NeighborhoodCohomology e degree :=
  Module.DirectLimit.lift ℤ (AmbientNeighborhood (f.comp e))
    (neighborhoodFamily (f.comp e) degree) (restriction (f.comp e) degree)
    (ambientStagePullback f e degree) (ambientStagePullback_compatible f e degree)

@[simp] theorem ambientPullback_ofNeighborhood (f : C(E, F)) (e : C(X, E)) (degree : ℕ)
    (U : AmbientNeighborhood (f.comp e)) (x : neighborhoodFamily (f.comp e) degree U) :
    ambientPullback f e degree (ofNeighborhood (f.comp e) degree U x) =
      ofNeighborhood e degree (preimageNeighborhood f e U)
        (integerCohomologyMap degree (TopCat.ofHom (preimageMap f U.carrier)) x) :=
  Module.DirectLimit.lift_of _ _ _

/-- An open-image representative is an explicit preimage of the original
class under the canonical ambient pullback. -/
theorem ambientPullback_imageRepresentative (f : C(E, F))
    (hf : Topology.IsOpenEmbedding f) (e : C(X, E)) (degree : ℕ)
    (V : AmbientNeighborhood e) (x : neighborhoodFamily e degree V) :
    ambientPullback f e degree
      (ofNeighborhood (f.comp e) degree (imageNeighborhood f hf e V)
        (integerCohomologyMap degree
          (TopCat.ofHom ⟨(hf.isEmbedding.homeomorphImage V.carrier).symm,
            (hf.isEmbedding.homeomorphImage V.carrier).symm.continuous⟩) x)) =
      ofNeighborhood e degree V x := by
  let W := imageNeighborhood f hf e V
  let H := hf.isEmbedding.homeomorphImage V.carrier
  have hPV : preimageNeighborhood f e W ≤ V := by
    intro y hy
    exact ⟨y, hy, rfl⟩
  have hcomp : IntegerHomology.setInclusion hPV ≫
      TopCat.ofHom (preimageMap f W.carrier) ≫ TopCat.ofHom ⟨H.symm, H.symm.continuous⟩ =
      𝟙 (TopCat.of V.carrier) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro a
    change H.symm (H a) = a
    exact H.symm_apply_apply a
  have hx : restriction e degree (preimageNeighborhood f e W) V hPV
      (integerCohomologyMap degree (TopCat.ofHom (preimageMap f W.carrier))
        (integerCohomologyMap degree (TopCat.ofHom ⟨H.symm, H.symm.continuous⟩) x)) = x := by
    have hq := congrArg
      (fun k : integerCohomology (TopCat.of V.carrier) degree ⟶
        integerCohomology (TopCat.of V.carrier) degree => k x)
      (congrArg (integerCohomologyMap degree) hcomp)
    rw [integerCohomologyMap_comp, integerCohomologyMap_comp,
      integerCohomologyMap_id] at hq
    exact hq
  rw [ambientPullback_ofNeighborhood]
  change ofNeighborhood e degree (preimageNeighborhood f e W) _ = _
  rw [← ofNeighborhood_restriction e degree (preimageNeighborhood f e W) V hPV, hx]

theorem ambientPullback_surjective (f : C(E, F)) (hf : Topology.IsOpenEmbedding f)
    (e : C(X, E)) (degree : ℕ) : Function.Surjective (ambientPullback f e degree) := by
  intro z
  obtain ⟨V, x, rfl⟩ := exists_representative e degree z
  exact ⟨_, ambientPullback_imageRepresentative f hf e degree V x⟩

theorem ambientPullback_injective (f : C(E, F)) (hf : Topology.IsOpenEmbedding f)
    (e : C(X, E)) (degree : ℕ) : Function.Injective (ambientPullback f e degree) := by
  have hzero (z : NeighborhoodCohomology (f.comp e) degree)
      (hz : ambientPullback f e degree z = 0) : z = 0 := by
    obtain ⟨U, x, rfl⟩ := exists_representative (f.comp e) degree z
    rw [ambientPullback_ofNeighborhood] at hz
    obtain ⟨V, hUV, hV⟩ :=
      (ofNeighborhood_eq_zero_iff e degree (preimageNeighborhood f e U) _).mp hz
    let W := imageNeighborhood f hf e V
    let H := hf.isEmbedding.homeomorphImage V.carrier
    have hUW : U ≤ W := by
      rintro y ⟨a, ha, rfl⟩
      exact hUV ha
    have hfactor : TopCat.ofHom ⟨H.symm, H.symm.continuous⟩ ≫
        (IntegerHomology.setInclusion hUV ≫ TopCat.ofHom (preimageMap f U.carrier)) =
        IntegerHomology.setInclusion hUW := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro a
      apply Subtype.ext
      change f (H.symm a).val = a.val
      exact congrArg (fun z : f '' V.carrier => z.val) (H.apply_symm_apply a)
    apply (ofNeighborhood_eq_zero_iff (f.comp e) degree U x).mpr
    refine ⟨W, hUW, ?_⟩
    change integerCohomologyMap degree (IntegerHomology.setInclusion hUW) x = 0
    rw [← hfactor, integerCohomologyMap_comp, integerCohomologyMap_comp]
    change integerCohomologyMap degree (TopCat.ofHom ⟨H.symm, H.symm.continuous⟩)
      (restriction e degree (preimageNeighborhood f e U) V hUV
        (integerCohomologyMap degree (TopCat.ofHom (preimageMap f U.carrier)) x)) = 0
    rw [hV, map_zero]
  intro a b hab
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hab, sub_self]

/-- The equivalence is the actual inverse-image pullback, whose inverse
has the explicit open-image representative formula below. -/
def ambientEquiv (f : C(E, F)) (hf : Topology.IsOpenEmbedding f)
    (e : C(X, E)) (degree : ℕ) :
    NeighborhoodCohomology (f.comp e) degree ≃ₗ[ℤ] NeighborhoodCohomology e degree :=
  LinearEquiv.ofBijective (ambientPullback f e degree)
    ⟨ambientPullback_injective f hf e degree, ambientPullback_surjective f hf e degree⟩

@[simp] theorem ambientEquiv_apply (f : C(E, F)) (hf : Topology.IsOpenEmbedding f)
    (e : C(X, E)) (degree : ℕ) (z : NeighborhoodCohomology (f.comp e) degree) :
    ambientEquiv f hf e degree z = ambientPullback f e degree z := rfl

theorem ambientEquiv_symm_ofNeighborhood (f : C(E, F)) (hf : Topology.IsOpenEmbedding f)
    (e : C(X, E)) (degree : ℕ) (V : AmbientNeighborhood e)
    (x : neighborhoodFamily e degree V) :
    (ambientEquiv f hf e degree).symm (ofNeighborhood e degree V x) =
      ofNeighborhood (f.comp e) degree (imageNeighborhood f hf e V)
        (integerCohomologyMap degree
          (TopCat.ofHom ⟨(hf.isEmbedding.homeomorphImage V.carrier).symm,
            (hf.isEmbedding.homeomorphImage V.carrier).symm.continuous⟩) x) := by
  apply (ambientEquiv f hf e degree).injective
  rw [LinearEquiv.apply_symm_apply, ambientEquiv_apply,
    ambientPullback_imageRepresentative]

def ambientIso (f : C(E, F)) (hf : Topology.IsOpenEmbedding f)
    (e : C(X, E)) (degree : ℕ) :
    ModuleCat.of ℤ (NeighborhoodCohomology (f.comp e) degree) ≅
      ModuleCat.of ℤ (NeighborhoodCohomology e degree) :=
  (ambientEquiv f hf e degree).toModuleIso

end AmbientTransport

section Parametrization
variable {X Y E : Type}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

/-- The map of colimits is defined on the same literal open-set
representatives, independently of any comparison isomorphism. -/
def neighborhoodPullback (eX : C(X, E)) (eY : C(Y, E)) (f : C(X, Y))
    (he : eY.comp f = eX) (degree : ℕ) :
    NeighborhoodCohomology eY degree →ₗ[ℤ] NeighborhoodCohomology eX degree :=
  Module.DirectLimit.lift ℤ (AmbientNeighborhood eY)
    (neighborhoodFamily eY degree) (restriction eY degree)
    (fun U => ofNeighborhood eX degree (reindexNeighborhood eX eY f he U))
    (fun U V hUV x => ofNeighborhood_restriction eX degree
      (reindexNeighborhood eX eY f he U) (reindexNeighborhood eX eY f he V)
      (reindexNeighborhood_mono eX eY f he hUV) x)

@[simp] theorem neighborhoodPullback_ofNeighborhood
    (eX : C(X, E)) (eY : C(Y, E)) (f : C(X, Y))
    (he : eY.comp f = eX) (degree : ℕ) (U : AmbientNeighborhood eY)
    (x : neighborhoodFamily eY degree U) :
    neighborhoodPullback eX eY f he degree (ofNeighborhood eY degree U x) =
      ofNeighborhood eX degree (reindexNeighborhood eX eY f he U) x :=
  Module.DirectLimit.lift_of _ _ _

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

/-- A surjective change of parametrization does not lose neighborhood
classes: the exact same ambient open set represents every preimage. -/
theorem neighborhoodPullback_surjective_of_surjective
    (eX : C(X, E)) (eY : C(Y, E)) (g : C(X, Y))
    (hg : eY.comp g = eX) (hs : Function.Surjective g) (degree : ℕ) :
    Function.Surjective (neighborhoodPullback eX eY g hg degree) := by
  intro z
  obtain ⟨U, x, rfl⟩ := exists_representative eX degree z
  let V : AmbientNeighborhood eY := {
    carrier := U.carrier
    isOpen := U.isOpen
    contains := by
      rintro a ⟨y, rfl⟩
      obtain ⟨b, rfl⟩ := hs y
      have hb : eY (g b) = eX b := congrArg (fun k : C(X, E) => k b) hg
      rw [hb]
      exact U.contains ⟨b, rfl⟩ }
  refine ⟨ofNeighborhood eY degree V x, ?_⟩
  rw [neighborhoodPullback_ofNeighborhood]
  rfl

/-- A surjective change of parametrization gives the same all-neighborhood
colimit, with the same ambient-open representatives. -/
def neighborhoodParametrizationEquiv
    (eX : C(X, E)) (eY : C(Y, E)) (g : C(X, Y))
    (hg : eY.comp g = eX) (hs : Function.Surjective g) (degree : ℕ) :
    NeighborhoodCohomology eY degree ≃ₗ[ℤ] NeighborhoodCohomology eX degree :=
  LinearEquiv.ofBijective (neighborhoodPullback eX eY g hg degree)
    ⟨neighborhoodPullback_injective_of_surjective eX eY g hg hs degree,
      neighborhoodPullback_surjective_of_surjective eX eY g hg hs degree⟩

end Parametrization

/-- Pullback through the actual chart and actual boundary parametrization. -/
def sphereBoundaryToPlane (degree : ℕ) :
    NeighborhoodCohomology (subsetEmbedding actualSphereBoundary) degree →ₗ[ℤ]
      BoundaryNeighborhoodCohomology degree :=
  (ambientPullback planeToSphere boundaryAmbientInclusion degree).comp
    (neighborhoodPullback boundaryToSphere (subsetEmbedding actualSphereBoundary)
      boundarySphereParam boundarySphereParam_comp degree)

theorem sphereBoundaryToPlane_bijective (degree : ℕ) :
    Function.Bijective (sphereBoundaryToPlane degree) :=
  (show Function.Bijective (ambientPullback planeToSphere boundaryAmbientInclusion degree) from
    ⟨ambientPullback_injective planeToSphere planeToSphere_isOpenEmbedding
      boundaryAmbientInclusion degree,
     ambientPullback_surjective planeToSphere planeToSphere_isOpenEmbedding
      boundaryAmbientInclusion degree⟩).comp
    (show Function.Bijective (neighborhoodPullback boundaryToSphere
      (subsetEmbedding actualSphereBoundary) boundarySphereParam boundarySphereParam_comp degree) from
      ⟨neighborhoodPullback_injective_of_surjective boundaryToSphere
        (subsetEmbedding actualSphereBoundary) boundarySphereParam boundarySphereParam_comp
        boundarySphereParam_surjective degree,
       neighborhoodPullback_surjective_of_surjective boundaryToSphere
        (subsetEmbedding actualSphereBoundary) boundarySphereParam boundarySphereParam_comp
        boundarySphereParam_surjective degree⟩)

def sphereBoundaryToPlaneEquiv (degree : ℕ) :
    NeighborhoodCohomology (subsetEmbedding actualSphereBoundary) degree ≃ₗ[ℤ]
      BoundaryNeighborhoodCohomology degree :=
  LinearEquiv.ofBijective (sphereBoundaryToPlane degree) (sphereBoundaryToPlane_bijective degree)

@[simp] theorem sphereBoundaryToPlane_ofNeighborhood (degree : ℕ)
    (U : AmbientNeighborhood (subsetEmbedding actualSphereBoundary))
    (a : neighborhoodFamily (subsetEmbedding actualSphereBoundary) degree U) :
    sphereBoundaryToPlane degree (ofNeighborhood (subsetEmbedding actualSphereBoundary) degree U a) =
      ofNeighborhood boundaryAmbientInclusion degree
        (preimageNeighborhood planeToSphere boundaryAmbientInclusion
          (reindexNeighborhood boundaryToSphere (subsetEmbedding actualSphereBoundary)
            boundarySphereParam boundarySphereParam_comp U))
        (integerCohomologyMap degree (TopCat.ofHom (preimageMap planeToSphere U.carrier)) a) := by
  change ambientPullback planeToSphere boundaryAmbientInclusion degree
    (neighborhoodPullback boundaryToSphere (subsetEmbedding actualSphereBoundary)
      boundarySphereParam boundarySphereParam_comp degree
      (ofNeighborhood (subsetEmbedding actualSphereBoundary) degree U a)) = _
  rw [neighborhoodPullback_ofNeighborhood]
  exact ambientPullback_ofNeighborhood planeToSphere boundaryAmbientInclusion degree
    (reindexNeighborhood boundaryToSphere (subsetEmbedding actualSphereBoundary)
      boundarySphereParam boundarySphereParam_comp U) a

/-- The genuine all-neighborhood integer comparison, now in the actual S³ ambient. -/
def actualSphereBoundaryComparisonEquiv (degree : ℕ) :
    NeighborhoodCohomology (subsetEmbedding actualSphereBoundary) degree ≃ₗ[ℤ]
      BoundaryCohomology degree :=
  (sphereBoundaryToPlaneEquiv degree).trans (boundaryComparisonEquiv degree)

/-- Exact source required by the actual integral neighborhood Alexander map. -/
def actualSphereBoundaryNeighborhoodH2Equiv :
    NeighborhoodCohomology (subsetEmbedding actualSphereBoundary) 2 ≃ₗ[ℤ] ℤ :=
  (sphereBoundaryToPlaneEquiv 2).trans boundaryNeighborhoodH2Equiv

@[simp] theorem actualSphereBoundaryNeighborhoodH2Equiv_ofNeighborhood
    (U : AmbientNeighborhood (subsetEmbedding actualSphereBoundary))
    (a : neighborhoodFamily (subsetEmbedding actualSphereBoundary) 2 U) :
    actualSphereBoundaryNeighborhoodH2Equiv
      (ofNeighborhood (subsetEmbedding actualSphereBoundary) 2 U a) =
      boundaryH2CohomologyEquiv
        (stagePullback boundaryAmbientInclusion 2
          (preimageNeighborhood planeToSphere boundaryAmbientInclusion
            (reindexNeighborhood boundaryToSphere (subsetEmbedding actualSphereBoundary)
              boundarySphereParam boundarySphereParam_comp U))
          (integerCohomologyMap 2 (TopCat.ofHom (preimageMap planeToSphere U.carrier)) a)) := by
  change boundaryNeighborhoodH2Equiv
    (sphereBoundaryToPlane 2 (ofNeighborhood (subsetEmbedding actualSphereBoundary) 2 U a)) = _
  rw [sphereBoundaryToPlane_ofNeighborhood, boundaryNeighborhoodH2Equiv_ofNeighborhood]

end RauzyN4.R148IntegerSphereBoundaryNeighborhood
