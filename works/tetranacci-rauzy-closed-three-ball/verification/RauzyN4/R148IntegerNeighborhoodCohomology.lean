import RauzyN4.R148BoundaryNeighborhoodComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainHomotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereCapDuality

/-! Integer cohomology of all actual ambient neighborhoods.

The coefficient theory is the fixed canonical integral singular-cochain
complex, whose cochains are integer-linear functionals on actual singular
chains. It is the same cohomology theory used by the accepted integral cap
and compact-support duality modules. The neighborhood index, original
inclusions, and ANR open-track homotopy are the previously accepted ones.
No identification with another Cech model is asserted. Only the whole
original boundary is instantiated as a metric ANR.
-/

noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.R148IntegerNeighborhoodCohomology
open R148NeighborhoodHomotopy R148BoundaryAbsoluteHomology
open R148PunctureNeighborhoodCohomology (AmbientNeighborhood stageInclusion stageInclusion_comp)
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- The actual canonical integral singular cohomology, in categorical form. -/
abbrev integerCohomology (X : TopCat.{0}) (degree : ℕ) : ModuleCat.{0} ℤ :=
  integralSingularCohomology degree X

def integerCohomologyMap (degree : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    integerCohomology Y degree ⟶ integerCohomology X degree :=
  ModuleCat.ofHom (integralSingularCohomologyMap degree f.hom)

theorem integerCohomologyMap_id (degree : ℕ) (X : TopCat.{0}) :
    integerCohomologyMap degree (𝟙 X) = 𝟙 (integerCohomology X degree) := by
  apply ModuleCat.hom_ext
  exact integralSingularCohomologyMap_id degree

theorem integerCohomologyMap_comp (degree : ℕ) {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    integerCohomologyMap degree (f ≫ g) =
      integerCohomologyMap degree g ≫ integerCohomologyMap degree f := by
  apply ModuleCat.hom_ext
  exact integralSingularCohomologyMap_comp degree f.hom g.hom

theorem integerContinuousMap_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (degree : ℕ) :
    integerCohomologyMap degree (TopCat.ofHom f) =
      integerCohomologyMap degree (TopCat.ofHom g) := by
  apply ModuleCat.hom_ext
  exact integralSingularCohomologyMap_eq_of_homotopic ⟨H⟩ degree

section NeighborhoodSystem
variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

abbrev neighborhoodModule (degree : ℕ) {e : C(X, E)} (U : AmbientNeighborhood e) :
    ModuleCat.{0} ℤ := integerCohomology (TopCat.of U.carrier) degree

abbrev neighborhoodFamily (e : C(X, E)) (degree : ℕ) : AmbientNeighborhood e → Type :=
  fun U => neighborhoodModule degree U

/-- The transition is pullback by the actual inclusion of open subspaces. -/
def restriction (e : C(X, E)) (degree : ℕ) (U V : AmbientNeighborhood e) (hUV : U ≤ V) :
    neighborhoodFamily e degree U →ₗ[ℤ] neighborhoodFamily e degree V :=
  (integerCohomologyMap degree (IntegerHomology.setInclusion hUV)).hom

instance restriction_directedSystem (e : C(X, E)) (degree : ℕ) :
    DirectedSystem (neighborhoodFamily e degree) (restriction e degree · · ·) where
  map_self {U} x := by
    have hi : IntegerHomology.setInclusion (show U.carrier ⊆ U.carrier from Subset.rfl) =
        𝟙 (TopCat.of U.carrier) := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro a
      rfl
    change integerCohomologyMap degree
      (IntegerHomology.setInclusion (show U.carrier ⊆ U.carrier from Subset.rfl)) x = x
    rw [hi, integerCohomologyMap_id]
    rfl
  map_map {W V U} hUV hVW x := by
    change (integerCohomologyMap degree (IntegerHomology.setInclusion hUV) ≫
      integerCohomologyMap degree (IntegerHomology.setInclusion hVW)) x =
        integerCohomologyMap degree (IntegerHomology.setInclusion
          (show W.carrier ⊆ U.carrier from fun _ hx => hUV (hVW hx))) x
    rw [← integerCohomologyMap_comp, IntegerHomology.setInclusion_comp]

/-- Ordinary integral cohomology, indexed by all ambient open neighborhoods. -/
abbrev NeighborhoodCohomology (e : C(X, E)) (degree : ℕ) : Type :=
  Module.DirectLimit (neighborhoodFamily e degree) (restriction e degree)

/-- Use the module structure of the actual colimit, also used by its cocone. -/
instance (priority := 1100) neighborhoodCohomologyModule (e : C(X, E)) (degree : ℕ) :
    Module ℤ (NeighborhoodCohomology e degree) :=
  Module.DirectLimit.module (neighborhoodFamily e degree) (restriction e degree)

/-- Its categorical diagram consists of the same modules and restriction maps. -/
def neighborhoodDiagram (e : C(X, E)) (degree : ℕ) :
    AmbientNeighborhood e ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.directLimitDiagram (neighborhoodFamily e degree) (restriction e degree)

def neighborhoodCocone (e : C(X, E)) (degree : ℕ) :
    Cocone (neighborhoodDiagram e degree) :=
  ModuleCat.directLimitCocone (neighborhoodFamily e degree) (restriction e degree)

/-- Mathlib's universal property proves this model is a genuine colimit. -/
def neighborhoodIsColimit (e : C(X, E)) (degree : ℕ) :
    IsColimit (neighborhoodCocone e degree) :=
  ModuleCat.directLimitIsColimit (neighborhoodFamily e degree) (restriction e degree)

def ofNeighborhood (e : C(X, E)) (degree : ℕ) (U : AmbientNeighborhood e) :
    neighborhoodFamily e degree U →ₗ[ℤ] NeighborhoodCohomology e degree :=
  Module.DirectLimit.of ℤ (AmbientNeighborhood e)
    (neighborhoodFamily e degree) (restriction e degree) U

@[simp] theorem neighborhoodCocone_pt (e : C(X, E)) (degree : ℕ) :
    (neighborhoodCocone e degree).pt =
      ModuleCat.of ℤ (NeighborhoodCohomology e degree) := rfl

@[simp] theorem neighborhoodCocone_ι (e : C(X, E)) (degree : ℕ)
    (U : AmbientNeighborhood e) :
    (neighborhoodCocone e degree).ι.app U = ModuleCat.ofHom (ofNeighborhood e degree U) := rfl

@[simp] theorem ofNeighborhood_restriction (e : C(X, E)) (degree : ℕ)
    (U V : AmbientNeighborhood e) (hUV : U ≤ V) (x : neighborhoodFamily e degree U) :
    ofNeighborhood e degree V (restriction e degree U V hUV x) =
      ofNeighborhood e degree U x := Module.DirectLimit.of_f

theorem exists_representative (e : C(X, E)) (degree : ℕ)
    (z : NeighborhoodCohomology e degree) :
    ∃ U x, ofNeighborhood e degree U x = z := Module.DirectLimit.exists_of z

/-- Equality to zero is detected on a genuinely smaller ambient neighborhood. -/
theorem ofNeighborhood_eq_zero_iff (e : C(X, E)) (degree : ℕ)
    (U : AmbientNeighborhood e) (x : neighborhoodFamily e degree U) :
    ofNeighborhood e degree U x = 0 ↔
      ∃ (V : AmbientNeighborhood e) (hUV : U ≤ V), restriction e degree U V hUV x = 0 := by
  constructor
  · exact Module.DirectLimit.of.zero_exact
  · rintro ⟨V, hUV, hx⟩
    rw [← ofNeighborhood_restriction e degree U V hUV x, hx, map_zero]

def stagePullback (e : C(X, E)) (degree : ℕ) (U : AmbientNeighborhood e) :
    neighborhoodFamily e degree U →ₗ[ℤ] integerCohomology (TopCat.of X) degree :=
  (integerCohomologyMap degree (TopCat.ofHom (stageInclusion e U))).hom

theorem stagePullback_compatible (e : C(X, E)) (degree : ℕ)
    (U V : AmbientNeighborhood e) (hUV : U ≤ V) (x : neighborhoodFamily e degree U) :
    stagePullback e degree V (restriction e degree U V hUV x) = stagePullback e degree U x := by
  change (integerCohomologyMap degree (IntegerHomology.setInclusion hUV) ≫
    integerCohomologyMap degree (TopCat.ofHom (stageInclusion e V))) x =
      integerCohomologyMap degree (TopCat.ofHom (stageInclusion e U)) x
  rw [← integerCohomologyMap_comp, stageInclusion_comp]

/-- The canonical comparison is restriction on every representative. -/
def comparison (e : C(X, E)) (degree : ℕ) :
    NeighborhoodCohomology e degree →ₗ[ℤ] integerCohomology (TopCat.of X) degree :=
  Module.DirectLimit.lift ℤ (AmbientNeighborhood e)
    (neighborhoodFamily e degree) (restriction e degree)
    (stagePullback e degree) (stagePullback_compatible e degree)

@[simp] theorem comparison_ofNeighborhood (e : C(X, E)) (degree : ℕ)
    (U : AmbientNeighborhood e) (x : neighborhoodFamily e degree U) :
    comparison e degree (ofNeighborhood e degree U x) = stagePullback e degree U x :=
  Module.DirectLimit.lift_of _ _ _

/-- Algebraic surjectivity criterion, later discharged by an actual retraction. -/
theorem comparison_surjective_of_extensions (e : C(X, E)) (degree : ℕ)
    (hext : ∀ a : integerCohomology (TopCat.of X) degree,
      ∃ U x, stagePullback e degree U x = a) : Function.Surjective (comparison e degree) := by
  intro a
  obtain ⟨U, x, hx⟩ := hext a
  exact ⟨ofNeighborhood e degree U x, (comparison_ofNeighborhood e degree U x).trans hx⟩

/-- Algebraic injectivity criterion, later discharged by the open-track square. -/
theorem comparison_injective_of_eventual_vanishing (e : C(X, E)) (degree : ℕ)
    (hkill : ∀ (U : AmbientNeighborhood e) (x : neighborhoodFamily e degree U),
      stagePullback e degree U x = 0 →
        ∃ (V : AmbientNeighborhood e) (hUV : U ≤ V), restriction e degree U V hUV x = 0) :
    Function.Injective (comparison e degree) := by
  have hzero : ∀ z, comparison e degree z = 0 → z = 0 := by
    intro z hz
    obtain ⟨U, x, rfl⟩ := exists_representative e degree z
    rw [comparison_ofNeighborhood] at hz
    exact (ofNeighborhood_eq_zero_iff e degree U x).mpr (hkill U x hz)
  intro a b hab
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hab, sub_self]

end NeighborhoodSystem

section NormedAmbient

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual neighborhood retraction extends every singular cohomology class. -/
theorem extension_of_neighborhoodRetraction (e : C(X, E))
    (hR : ANR.NeighborhoodRetraction e) (degree : ℕ)
    (a : integerCohomology (TopCat.of X) degree) :
    ∃ (U : AmbientNeighborhood e) (x : neighborhoodFamily e degree U),
      stagePullback e degree U x = a := by
  obtain ⟨N, hN, hNe, r, hr⟩ := hR
  let U : AmbientNeighborhood e := ⟨N, hN, by rintro _ ⟨x, rfl⟩; exact hNe x⟩
  have hrj : r.comp (stageInclusion e U) = ContinuousMap.id X := by
    apply ContinuousMap.ext
    intro x
    exact hr x
  refine ⟨U, integerCohomologyMap degree (TopCat.ofHom r) a, ?_⟩
  change (integerCohomologyMap degree (TopCat.ofHom r) ≫
    integerCohomologyMap degree (TopCat.ofHom (stageInclusion e U))) a = a
  rw [← integerCohomologyMap_comp]
  change integerCohomologyMap degree (TopCat.ofHom (r.comp (stageInclusion e U))) a = a
  rw [hrj]
  change integerCohomologyMap degree (𝟙 (TopCat.of X)) a = a
  rw [integerCohomologyMap_id]
  rfl

/-- If restriction to the retract vanishes, the original class vanishes on
a smaller actual open neighborhood, by a homotopy inside the given one. -/
theorem eventual_zero_of_neighborhoodRetraction (e : C(X, E))
    (hR : ANR.NeighborhoodRetraction e) (degree : ℕ)
    (U : AmbientNeighborhood e) (x : neighborhoodFamily e degree U)
    (hx : stagePullback e degree U x = 0) :
    ∃ (V : AmbientNeighborhood e) (hUV : U ≤ V), restriction e degree U V hUV x = 0 := by
  obtain ⟨N, hN, hNe, r, hr⟩ := hR
  let j : C(X, N) := ⟨fun a => ⟨e a, hNe a⟩, e.continuous.subtype_mk _⟩
  let f : C(N, E) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(N, E) := e.comp r
  let H : f.Homotopy g := linearHomotopy f g
  let T : Set N := trackNeighborhood H.toContinuousMap U.carrier
  have hT : IsOpen T := trackNeighborhood_isOpen H.toContinuousMap U.carrier U.isOpen
  have hjT : Set.range j ⊆ T := by
    apply linear_trackNeighborhood_contains f g (Set.range j)
    · rintro _ ⟨a, rfl⟩
      change e a = e (r ⟨e a, hNe a⟩)
      rw [hr a]
    · rintro _ ⟨a, rfl⟩
      exact U.contains ⟨a, rfl⟩
  let W : Set E := Subtype.val '' T
  have hW : IsOpen W := hN.isOpenEmbedding_subtypeVal.isOpenMap T hT
  have hWN : W ⊆ N := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hWT (w : W) : (⟨w.val, hWN w.property⟩ : N) ∈ T := by
    obtain ⟨z, hz, hzw⟩ := w.property
    have heq : (⟨w.val, hWN w.property⟩ : N) = z := Subtype.ext hzw.symm
    rw [heq]
    exact hz
  have hWU : W ⊆ U.carrier := by
    rintro _ ⟨z, hz, rfl⟩
    exact ((startMap H U.carrier) ⟨z, hz⟩).property
  have heW : Set.range e ⊆ W := by
    rintro _ ⟨a, rfl⟩
    exact ⟨j a, hjT ⟨a, rfl⟩, rfl⟩
  let V : AmbientNeighborhood e := ⟨W, hW, heW⟩
  let ν : C(W, N) :=
    ⟨fun w => ⟨w.val, hWN w.property⟩, continuous_subtype_val.subtype_mk _⟩
  let τ : C(W, T) := ⟨fun w => ⟨ν w, hWT w⟩, ν.continuous.subtype_mk _⟩
  let i : C(X, U.carrier) := stageInclusion e U
  let k : C(W, U.carrier) := (startMap H U.carrier).comp τ
  let rW : C(W, X) := r.comp ν
  have hend : (endMap H U.carrier).comp τ = i.comp rW := by
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    rfl
  have hh : k.Homotopy (i.comp rW) :=
    ((restrictedHomotopy H U.carrier).compContinuousMap τ).cast rfl hend
  have hk : TopCat.ofHom k = IntegerHomology.setInclusion hWU := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro w
    rfl
  have hs : integerCohomologyMap degree (TopCat.ofHom k) =
      integerCohomologyMap degree (TopCat.ofHom i) ≫
        integerCohomologyMap degree (TopCat.ofHom rW) := by
    exact (integerContinuousMap_homotopy hh degree).trans
      (integerCohomologyMap_comp degree (TopCat.ofHom rW) (TopCat.ofHom i))
  refine ⟨V, hWU, ?_⟩
  change integerCohomologyMap degree (IntegerHomology.setInclusion hWU) x = 0
  rw [← hk, hs]
  change integerCohomologyMap degree (TopCat.ofHom rW) (stagePullback e degree U x) = 0
  rw [hx, map_zero]

/-- The canonical comparison itself is bijective; its maps are not replaced. -/
theorem comparison_bijective_of_neighborhoodRetraction (e : C(X, E))
    (hR : ANR.NeighborhoodRetraction e) (degree : ℕ) :
    Function.Bijective (comparison e degree) :=
  ⟨comparison_injective_of_eventual_vanishing e degree
      (eventual_zero_of_neighborhoodRetraction e hR degree),
    comparison_surjective_of_extensions e degree (extension_of_neighborhoodRetraction e hR degree)⟩

/-- Every closed metric-ANR embedding into a real normed space has the
actual neighborhood-colimit comparison in every degree. -/
def comparisonEquiv_of_metricANR (e : C(X, E)) (hX : ANR.MetricANR.{0,0} X)
    (he : IsClosedEmbedding e) (degree : ℕ) :
    NeighborhoodCohomology e degree ≃ₗ[ℤ] integerCohomology (TopCat.of X) degree :=
  LinearEquiv.ofBijective (comparison e degree)
    (comparison_bijective_of_neighborhoodRetraction e (hX E inferInstance e he) degree)

@[simp] theorem comparisonEquiv_of_metricANR_apply (e : C(X, E))
    (hX : ANR.MetricANR.{0,0} X) (he : IsClosedEmbedding e) (degree : ℕ)
    (z : NeighborhoodCohomology e degree) :
    comparisonEquiv_of_metricANR e hX he degree z = comparison e degree z := rfl

end NormedAmbient

section ActualBoundary

open R148BoundaryNeighborhoodComparison (boundaryAmbientInclusion
  boundaryAmbientInclusion_isClosedEmbedding boundary_neighborhoodRetraction)

/-- Supply linear operations on the existing stable-plane carrier and metric. -/
private def planeSubmodule : Submodule ℝ R4 where
  carrier := stablePlane
  zero_mem' := by simp [stablePlane, total]
  add_mem' := by
    intro x y hx hy
    change total x = 0 at hx
    change total y = 0 at hy
    change total (x + y) = 0
    rw [total_add, hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    change total x = 0 at hx
    change total (a • x) = 0
    rw [total_smul, hx, mul_zero]

private def originalPlaneMetric : MetricSpace stablePlane := inferInstance

local instance planeNormedAddCommGroup : NormedAddCommGroup stablePlane :=
  inferInstanceAs (NormedAddCommGroup planeSubmodule)

local instance planeNormedSpace : NormedSpace ℝ stablePlane :=
  inferInstanceAs (NormedSpace ℝ planeSubmodule)

private theorem planeMetric_unchanged :
    planeNormedAddCommGroup.toMetricSpace = originalPlaneMetric := rfl

abbrev BoundaryNeighborhood := AmbientNeighborhood boundaryAmbientInclusion
abbrev BoundaryNeighborhoodCohomology (degree : ℕ) :=
  NeighborhoodCohomology boundaryAmbientInclusion degree

abbrev boundaryComparison (degree : ℕ) := comparison boundaryAmbientInclusion degree

abbrev BoundaryCohomology (degree : ℕ) := integralSingularCohomology degree BoundarySpace

/-- The actual whole-boundary comparison in every degree, with no supplied ANR premise. -/
def boundaryComparisonEquiv (degree : ℕ) :
    BoundaryNeighborhoodCohomology degree ≃ₗ[ℤ] BoundaryCohomology degree :=
  comparisonEquiv_of_metricANR boundaryAmbientInclusion BoundaryANR.original_boundary_ANR
    boundaryAmbientInclusion_isClosedEmbedding degree

@[simp] theorem boundaryComparisonEquiv_apply (degree : ℕ)
    (z : BoundaryNeighborhoodCohomology degree) :
    boundaryComparisonEquiv degree z = boundaryComparison degree z := rfl

@[simp] theorem boundaryComparisonEquiv_ofNeighborhood (degree : ℕ)
    (U : BoundaryNeighborhood) (a : neighborhoodFamily boundaryAmbientInclusion degree U) :
    boundaryComparisonEquiv degree (ofNeighborhood boundaryAmbientInclusion degree U a) =
      stagePullback boundaryAmbientInclusion degree U a :=
  comparison_ofNeighborhood boundaryAmbientInclusion degree U a

/-- Pullback by the original accepted boundary homotopy equivalence. -/
def sphereToBoundaryCohomologyEquiv (degree : ℕ) :
    integralSingularCohomology degree Sphere ≃ₗ[ℤ] BoundaryCohomology degree :=
  LinearEquiv.ofBijective
    (integralSingularCohomologyMap degree BoundaryHomotopySphere.boundarySphereHomotopyEquiv.toFun)
    (integralSingularCohomologyMap_bijective_of_homotopyEquiv
      BoundaryHomotopySphere.boundarySphereHomotopyEquiv degree)

/-- The genuine integer sphere cap calculation and the ordinary augmentation
provide an integer coordinate on top cohomology. -/
def sphereH2CohomologyEquiv : integralSingularCohomology 2 Sphere ≃ₗ[ℤ] ℤ := by
  letI : PathConnectedSpace Sphere := unitSphere_pathConnected_of_finrank
    (E := R148Reference.E) (by rw [referenceSphere_finrank]; omega)
  let c : integralSingularHomology 2 Sphere :=
    (integralSphereTopHomologyEquiv 1 R148Reference.E referenceSphere_finrank).symm 1
  let capAdd : integralSingularCohomology 2 Sphere →+ integralSingularHomology 0 Sphere :=
    (LinearMap.evalAddMonoidHom c).comp
      (integralSingularCohomologyCapProduct (X := Sphere) 2 0).toAddMonoidHom
  let cap : integralSingularCohomology 2 Sphere →ₗ[ℤ] integralSingularHomology 0 Sphere :=
    { toFun := capAdd
      map_add' := capAdd.map_add
      map_smul' := by
        intro z a
        simpa only [Int.cast_id, RingHom.id_apply] using!
          map_intCast_smul capAdd ℤ ℤ z a }
  exact (LinearEquiv.ofBijective cap
    (integralSphereTopHomologyEquiv_cap_bijective 1 R148Reference.E referenceSphere_finrank)).trans
      (integralConnectedZeroAugmentationEquiv (X := Sphere))

/-- This is the whole-boundary integer H² coordinate, not its Q/Z dual. -/
def boundaryH2CohomologyEquiv : BoundaryCohomology 2 ≃ₗ[ℤ] ℤ :=
  (sphereToBoundaryCohomologyEquiv 2).symm.trans sphereH2CohomologyEquiv

def boundaryNeighborhoodH2Equiv : BoundaryNeighborhoodCohomology 2 ≃ₗ[ℤ] ℤ :=
  (boundaryComparisonEquiv 2).trans boundaryH2CohomologyEquiv

@[simp] theorem boundaryNeighborhoodH2Equiv_ofNeighborhood (U : BoundaryNeighborhood)
    (a : neighborhoodFamily boundaryAmbientInclusion 2 U) :
    boundaryNeighborhoodH2Equiv (ofNeighborhood boundaryAmbientInclusion 2 U a) =
      boundaryH2CohomologyEquiv (stagePullback boundaryAmbientInclusion 2 U a) := by
  exact congrArg boundaryH2CohomologyEquiv
    (boundaryComparisonEquiv_ofNeighborhood 2 U a)

/-- Positive off-top vanishing is transported through the actual homotopy pullback. -/
theorem boundaryPositiveCohomology_subsingleton (degree : ℕ)
    (hpos : 0 < degree) (hne : degree ≠ 2) : Subsingleton (BoundaryCohomology degree) := by
  letI : Subsingleton (integralSingularCohomology degree Sphere) :=
    integralSphereCohomology_subsingleton 2 degree R148Reference.E referenceSphere_finrank
      (by omega) hne
  exact (sphereToBoundaryCohomologyEquiv degree).symm.injective.subsingleton

theorem boundaryPositiveNeighborhood_subsingleton (degree : ℕ)
    (hpos : 0 < degree) (hne : degree ≠ 2) : Subsingleton (BoundaryNeighborhoodCohomology degree) := by
  letI := boundaryPositiveCohomology_subsingleton degree hpos hne
  exact (boundaryComparisonEquiv degree).injective.subsingleton

end ActualBoundary
end RauzyN4.R148IntegerNeighborhoodCohomology
