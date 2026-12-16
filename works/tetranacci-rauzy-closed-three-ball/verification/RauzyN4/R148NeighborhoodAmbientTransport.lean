import RauzyN4.R148PunctureCohomologyInterleaving
import RauzyN4.R148ActualSphereCompactification

/-! Canonical transport of neighborhood cohomology through an open embedding.
The map uses inverse-image neighborhoods and the actual restricted ambient
map. Its inverse is characterized on open-image representatives. Naturality
is proved for the specified maps before any comparison equivalence is used.

The final application starts with neighborhoods of the literal compact set
`sphereClosedStage`, and transports its pro-zero hypothesis to the existing
plane-stage interleaving theorem. No Alexander-duality input is proved here.
-/

noncomputable section
open Set CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap

namespace RauzyN4.R148NeighborhoodAmbientTransport

open R148InjectiveHomologyDual R148QZHomotopy
open R148PunctureNeighborhoodCohomology
open BoundaryPunctureExhaustion R148PunctureCohomologyInterleaving
open R148ActualSphereCompactification
open DifferentialGeometry.Topology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

section AmbientTransport

variable {X E F : Type}
variable [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]

def preimageNeighborhood (f : C(E, F)) (e : C(X, E))
    (U : AmbientNeighborhood (f.comp e)) : AmbientNeighborhood e where
  carrier := f ⁻¹' U.carrier
  isOpen := U.isOpen.preimage f.continuous
  contains := by
    rintro y ⟨x, rfl⟩
    exact U.contains ⟨x, rfl⟩

def preimageMap (f : C(E, F)) (U : Set F) : C(f ⁻¹' U, U) where
  toFun x := ⟨f x.val, x.property⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

theorem preimagePullback_square (f : C(E, F)) (e : C(X, E)) (degree : ℕ)
    (U V : AmbientNeighborhood (f.comp e)) (hUV : U ≤ V)
    (x : neighborhoodFamily (f.comp e) degree U) :
    qzSingularCohomologyMap degree (TopCat.ofHom (preimageMap f V.carrier))
        (restriction (f.comp e) degree U V hUV x) =
      restriction e degree (preimageNeighborhood f e U) (preimageNeighborhood f e V)
        (show preimageNeighborhood f e U ≤ preimageNeighborhood f e V from
          fun _ hx => hUV hx)
        (qzSingularCohomologyMap degree (TopCat.ofHom (preimageMap f U.carrier)) x) := by
  have hs : TopCat.ofHom (preimageMap f V.carrier) ≫ IntegerHomology.setInclusion hUV =
      IntegerHomology.setInclusion (show f ⁻¹' V.carrier ⊆ f ⁻¹' U.carrier from
        fun _ hx => hUV hx) ≫ TopCat.ofHom (preimageMap f U.carrier) := by
    ext a
    rfl
  change (qzSingularCohomologyMap degree (IntegerHomology.setInclusion hUV) ≫
    qzSingularCohomologyMap degree (TopCat.ofHom (preimageMap f V.carrier))) x =
      (qzSingularCohomologyMap degree (TopCat.ofHom (preimageMap f U.carrier)) ≫
        qzSingularCohomologyMap degree (IntegerHomology.setInclusion
          (show f ⁻¹' V.carrier ⊆ f ⁻¹' U.carrier from fun _ hx => hUV hx))) x
  rw [← qzSingularCohomologyMap_comp, ← qzSingularCohomologyMap_comp, hs]

def ambientStagePullback (f : C(E, F)) (e : C(X, E)) (degree : ℕ)
    (U : AmbientNeighborhood (f.comp e)) :
    neighborhoodFamily (f.comp e) degree U →ₗ[Scalars] NeighborhoodCohomology e degree :=
  (ofNeighborhood e degree (preimageNeighborhood f e U)).comp
    (qzSingularCohomologyMap degree (TopCat.ofHom (preimageMap f U.carrier))).hom

theorem ambientStagePullback_compatible (f : C(E, F)) (e : C(X, E)) (degree : ℕ)
    (U V : AmbientNeighborhood (f.comp e)) (hUV : U ≤ V)
    (x : neighborhoodFamily (f.comp e) degree U) :
    ambientStagePullback f e degree V (restriction (f.comp e) degree U V hUV x) =
      ambientStagePullback f e degree U x := by
  change ofNeighborhood e degree (preimageNeighborhood f e V)
    (qzSingularCohomologyMap degree (TopCat.ofHom (preimageMap f V.carrier))
      (restriction (f.comp e) degree U V hUV x)) = _
  rw [preimagePullback_square, ofNeighborhood_restriction]
  rfl

/-- The canonical ambient map is defined on representatives using the
inverse image of the ambient open set and pullback along the actual f. -/
def ambientPullback (f : C(E, F)) (e : C(X, E)) (degree : ℕ) :
    NeighborhoodCohomology (f.comp e) degree →ₗ[Scalars] NeighborhoodCohomology e degree :=
  Module.DirectLimit.lift Scalars (AmbientNeighborhood (f.comp e))
    (neighborhoodFamily (f.comp e) degree) (restriction (f.comp e) degree)
    (ambientStagePullback f e degree) (ambientStagePullback_compatible f e degree)

@[simp] theorem ambientPullback_ofNeighborhood (f : C(E, F)) (e : C(X, E)) (degree : ℕ)
    (U : AmbientNeighborhood (f.comp e)) (x : neighborhoodFamily (f.comp e) degree U) :
    ambientPullback f e degree (ofNeighborhood (f.comp e) degree U x) =
      ofNeighborhood e degree (preimageNeighborhood f e U)
        (qzSingularCohomologyMap degree (TopCat.ofHom (preimageMap f U.carrier)) x) :=
  Module.DirectLimit.lift_of _ _ _

def imageNeighborhood (f : C(E, F)) (hf : Topology.IsOpenEmbedding f)
    (e : C(X, E)) (V : AmbientNeighborhood e) : AmbientNeighborhood (f.comp e) where
  carrier := f '' V.carrier
  isOpen := hf.isOpenMap V.carrier V.isOpen
  contains := by
    rintro y ⟨x, rfl⟩
    exact ⟨e x, V.contains ⟨x, rfl⟩, rfl⟩

/-- An open-image representative is an explicit preimage of the original
class under the canonical ambient pullback. -/
theorem ambientPullback_imageRepresentative (f : C(E, F))
    (hf : Topology.IsOpenEmbedding f) (e : C(X, E)) (degree : ℕ)
    (V : AmbientNeighborhood e) (x : neighborhoodFamily e degree V) :
    ambientPullback f e degree
      (ofNeighborhood (f.comp e) degree (imageNeighborhood f hf e V)
        (qzSingularCohomologyMap degree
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
      (qzSingularCohomologyMap degree (TopCat.ofHom (preimageMap f W.carrier))
        (qzSingularCohomologyMap degree (TopCat.ofHom ⟨H.symm, H.symm.continuous⟩) x)) = x := by
    have hq := congrArg
      (fun k : qzSingularCohomology (TopCat.of V.carrier) degree ⟶
        qzSingularCohomology (TopCat.of V.carrier) degree => k x)
      (congrArg (qzSingularCohomologyMap degree) hcomp)
    rw [qzSingularCohomologyMap_comp, qzSingularCohomologyMap_comp,
      qzSingularCohomologyMap_id] at hq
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
    change qzSingularCohomologyMap degree (IntegerHomology.setInclusion hUW) x = 0
    rw [← hfactor, qzSingularCohomologyMap_comp, qzSingularCohomologyMap_comp]
    change qzSingularCohomologyMap degree (TopCat.ofHom ⟨H.symm, H.symm.continuous⟩)
      (restriction e degree (preimageNeighborhood f e U) V hUV
        (qzSingularCohomologyMap degree (TopCat.ofHom (preimageMap f U.carrier)) x)) = 0
    rw [hV, map_zero]
  intro a b hab
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hab, sub_self]

/-- The equivalence is the actual inverse-image pullback, whose inverse
has the explicit open-image representative formula below. -/
def ambientEquiv (f : C(E, F)) (hf : Topology.IsOpenEmbedding f)
    (e : C(X, E)) (degree : ℕ) :
    NeighborhoodCohomology (f.comp e) degree ≃ₗ[Scalars] NeighborhoodCohomology e degree :=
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
        (qzSingularCohomologyMap degree
          (TopCat.ofHom ⟨(hf.isEmbedding.homeomorphImage V.carrier).symm,
            (hf.isEmbedding.homeomorphImage V.carrier).symm.continuous⟩) x) := by
  apply (ambientEquiv f hf e degree).injective
  rw [LinearEquiv.apply_symm_apply, ambientEquiv_apply,
    ambientPullback_imageRepresentative]

def ambientIso (f : C(E, F)) (hf : Topology.IsOpenEmbedding f)
    (e : C(X, E)) (degree : ℕ) :
    ModuleCat.of Scalars (NeighborhoodCohomology (f.comp e) degree) ≅
      ModuleCat.of Scalars (NeighborhoodCohomology e degree) :=
  (ambientEquiv f hf e degree).toModuleIso

end AmbientTransport

section Naturality

variable {X Y E F : Type}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace F]

theorem ambient_comp_commutes (f : C(E, F)) (eX : C(X, E)) (eY : C(Y, E))
    (g : C(X, Y)) (hg : eY.comp g = eX) :
    (f.comp eY).comp g = f.comp eX := by
  ext x
  exact congrArg f (congrArg (fun k : C(X, E) => k x) hg)

/-- Strict naturality for the actual map g and its actual ambient square. -/
theorem ambientPullback_naturality (f : C(E, F)) (eX : C(X, E)) (eY : C(Y, E))
    (g : C(X, Y)) (hg : eY.comp g = eX) (degree : ℕ) :
    (ambientPullback f eX degree).comp
        (neighborhoodPullback (f.comp eX) (f.comp eY) g
          (ambient_comp_commutes f eX eY g hg) degree) =
      (neighborhoodPullback eX eY g hg degree).comp (ambientPullback f eY degree) := by
  apply LinearMap.ext
  intro z
  obtain ⟨U, x, rfl⟩ := exists_representative (f.comp eY) degree z
  simp only [LinearMap.comp_apply, neighborhoodPullback_ofNeighborhood,
    ambientPullback_ofNeighborhood]
  rfl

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

end Naturality

section ActualSphereStages

/-- The parameterization retains An in its original plane coordinates. -/
def sphereAnAmbient (p : BoundarySpace) (n : ℕ) : C(An p n, SphereThree) :=
  planeToSphere.comp (anAmbientInclusion p n)

theorem sphereAnAmbient_range (p : BoundarySpace) (n : ℕ) :
    Set.range (sphereAnAmbient p n) = sphereClosedStage p n := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The canonical inclusion of the literal compact subset used by duality. -/
def sphereClosedAmbient (p : BoundarySpace) (n : ℕ) :
    C(sphereClosedStage p n, SphereThree) := ⟨Subtype.val, continuous_subtype_val⟩

def sphereClosedParam (p : BoundarySpace) (n : ℕ) : C(An p n, sphereClosedStage p n) where
  toFun x := ⟨sphereAnAmbient p n x, ⟨x.val, x.property, rfl⟩⟩
  continuous_toFun := (sphereAnAmbient p n).continuous.subtype_mk _

theorem sphereClosedParam_ambient (p : BoundarySpace) (n : ℕ) :
    (sphereClosedAmbient p n).comp (sphereClosedParam p n) = sphereAnAmbient p n := rfl

theorem sphereClosedParam_surjective (p : BoundarySpace) (n : ℕ) :
    Function.Surjective (sphereClosedParam p n) := by
  intro y
  obtain ⟨x, hx, hxy⟩ := y.property
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem sphereClosedStage_mono {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    sphereClosedStage p n ⊆ sphereClosedStage p m :=
  Set.image_mono (an_mono hnm)

def sphereClosedInclusion {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    C(sphereClosedStage p n, sphereClosedStage p m) :=
  ⟨Set.inclusion (sphereClosedStage_mono hnm), continuous_inclusion (sphereClosedStage_mono hnm)⟩

theorem sphereClosedInclusion_ambient {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    (sphereClosedAmbient p m).comp (sphereClosedInclusion hnm) = sphereClosedAmbient p n := by
  ext x
  rfl

abbrev SphereClosedNeighborhoodCohomology (p : BoundarySpace) (n degree : ℕ) :=
  NeighborhoodCohomology (sphereClosedAmbient p n) degree

def sphereClosedNeighborhoodMap {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m)
    (degree : ℕ) : SphereClosedNeighborhoodCohomology p m degree →ₗ[Scalars]
      SphereClosedNeighborhoodCohomology p n degree :=
  neighborhoodPullback (sphereClosedAmbient p n) (sphereClosedAmbient p m)
    (sphereClosedInclusion hnm) (sphereClosedInclusion_ambient hnm) degree

/-- Canonical restriction from actual sphere-closed-stage neighborhoods to
actual plane An neighborhoods. Both components are defined on representatives. -/
def sphereClosedToPlane (p : BoundarySpace) (n degree : ℕ) :
    SphereClosedNeighborhoodCohomology p n degree →ₗ[Scalars]
      AnNeighborhoodCohomology p n degree :=
  (ambientPullback planeToSphere (anAmbientInclusion p n) degree).comp
    (neighborhoodPullback (sphereAnAmbient p n) (sphereClosedAmbient p n)
      (sphereClosedParam p n) (sphereClosedParam_ambient p n) degree)

theorem sphereClosedToPlane_surjective (p : BoundarySpace) (n degree : ℕ) :
    Function.Surjective (sphereClosedToPlane p n degree) :=
  (ambientPullback_surjective planeToSphere planeToSphere_isOpenEmbedding
    (anAmbientInclusion p n) degree).comp
    (neighborhoodPullback_surjective_of_surjective
      (sphereAnAmbient p n) (sphereClosedAmbient p n) (sphereClosedParam p n)
      (sphereClosedParam_ambient p n) (sphereClosedParam_surjective p n) degree)

/-- This square contains the specified actual sphere and plane inclusions,
and commutes on the unchanged open-neighborhood representatives. -/
theorem sphereClosedToPlane_naturality {p : BoundarySpace} {n m : ℕ}
    (hnm : n ≤ m) (degree : ℕ) :
    (sphereClosedToPlane p n degree).comp (sphereClosedNeighborhoodMap hnm degree) =
      (anNeighborhoodMap hnm degree).comp (sphereClosedToPlane p m degree) := by
  apply LinearMap.ext
  intro z
  obtain ⟨U, x, rfl⟩ := exists_representative (sphereClosedAmbient p m) degree z
  simp only [LinearMap.comp_apply, sphereClosedToPlane, sphereClosedNeighborhoodMap,
    anNeighborhoodMap, sphereAnAmbient, neighborhoodPullback_ofNeighborhood,
    ambientPullback_ofNeighborhood]
  rfl

theorem anNeighborhoodMap_eq_zero_of_sphereClosedNeighborhoodMap_eq_zero
    {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) (degree : ℕ)
    (h : sphereClosedNeighborhoodMap (p := p) hnm degree = 0) :
    anNeighborhoodMap (p := p) hnm degree = 0 := by
  apply LinearMap.ext
  intro a
  obtain ⟨b, rfl⟩ := sphereClosedToPlane_surjective p m degree a
  have hn := LinearMap.congr_fun (sphereClosedToPlane_naturality hnm degree) b
  change sphereClosedToPlane p n degree (sphereClosedNeighborhoodMap hnm degree b) =
    anNeighborhoodMap hnm degree (sphereClosedToPlane p m degree b) at hn
  rw [h, LinearMap.zero_apply, map_zero] at hn
  exact hn.symm

/-- The remaining geometric hypothesis, now on the literal compact subsets
of the actual sphere used in the intended Alexander-duality input. -/
def EventualSphereClosedNeighborhoodZero (p : BoundarySpace) (degree : ℕ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
    sphereClosedNeighborhoodMap (p := p) hnm degree = 0

theorem eventualCompactNeighborhoodZero_of_sphere (p : BoundarySpace) (degree : ℕ)
    (h : EventualSphereClosedNeighborhoodZero p degree) :
    EventualCompactNeighborhoodZero p degree := by
  intro n
  obtain ⟨m, hnm, hz⟩ := h n
  exact ⟨m, hnm, anNeighborhoodMap_eq_zero_of_sphereClosedNeighborhoodMap_eq_zero hnm degree hz⟩

theorem h1_isZero_of_eventualSphereClosedNeighborhoodZero (p : BoundarySpace)
    (h : EventualSphereClosedNeighborhoodZero p 1) :
    IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1) :=
  h1_isZero_of_eventualCompactNeighborhoodZero p
    (eventualCompactNeighborhoodZero_of_sphere p 1 h)

end ActualSphereStages

end RauzyN4.R148NeighborhoodAmbientTransport
