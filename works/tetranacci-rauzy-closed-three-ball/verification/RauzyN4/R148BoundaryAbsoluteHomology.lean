import RauzyN4.OriginalBoundaryHomotopySphere
import RauzyN4.SingularRelativeLowDegrees
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
import DifferentialGeometry.Topology.Homology.IntegralCoefficientLinearBridge

/-!
Absolute integral singular homology of the entire actual original boundary.

The geometry input is exactly the accepted homotopy equivalence
`BoundarySpace ≃ₕ Metric.sphere (0 : E) 1`.  The sphere calculations below
are the vendor's actual integral singular homology calculations.  The vendor
coefficient object is `ULift ℤ`; the explicit natural coefficient comparison
below transports it to the project's `IntegerHomology`, whose coefficient
object is `ℤ`.  No puncture, local homology, or relative boundary claim is
made here.
-/
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.R148BoundaryAbsoluteHomology

open R148Reference
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev BoundaryIntegerHomology (n : ℕ) : ModuleCat.{0} ℤ :=
  IntegerHomology.homology (TopCat.of BoundarySpace) n

abbrev Sphere : Type := Metric.sphere (0 : R148Reference.E) 1

abbrev SphereIntegerHomology (n : ℕ) : ModuleCat.{0} ℤ :=
  IntegerHomology.homology (TopCat.of Sphere) n

/-! ## The explicit vendor coefficient comparison -/

/-- The vendor's actual coefficient object is `ULift ℤ`, and this is the
explicit coefficient isomorphism used below. -/
def vendorCoefficientIso :
    integralSingularCoefficients ≅ ModuleCat.of ℤ ℤ :=
  integralSingularCoefficientsIso

/-- Apply the explicit `ULift ℤ ≅ ℤ` coefficient isomorphism to the actual
singular homology functor.  This is a natural isomorphism, not an
identification of the two coefficient objects by definitional equality. -/
def integerCoefficientComparison (n : ℕ) :
    (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        integralSingularCoefficients ≅ IntegralSingular.homology n :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso vendorCoefficientIso

/-- The component of the coefficient comparison at an actual topological
space, with the target written as the project's genuine integer homology. -/
def integerCoefficientIso (n : ℕ) (X : Type) [TopologicalSpace X] :
    integralSingularHomology n X ≅
      IntegerHomology.homology (TopCat.of X) n :=
  (integerCoefficientComparison n).app (TopCat.of X)

/-- Naturality of the explicit coefficient comparison, including the
specified induced homology maps. -/
theorem integerCoefficientIso_naturality (n : ℕ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (a : integralSingularHomology n X) :
    IntegerHomology.homologyMap (TopCat.ofHom f) n
        ((integerCoefficientIso n X).hom a) =
      (integerCoefficientIso n Y).hom
        (integralSingularHomologyMap n f a) := by
  have h := congrArg
    (fun g : integralSingularHomology n X ⟶
      IntegerHomology.homology (TopCat.of Y) n => g a)
    ((integerCoefficientComparison n).hom.naturality (TopCat.ofHom f))
  exact h.symm

/-! ## The actual boundary-to-sphere homology isomorphisms -/

/-- The vendor homology isomorphism induced by the already accepted actual
homotopy equivalence.  Its forward map is the vendor singular homology map of
`BoundaryHomotopySphere.boundarySphereHomotopyEquiv.toFun`. -/
def boundarySphereVendorHomologyEquiv (n : ℕ) :
    integralSingularHomology n BoundarySpace ≃ₗ[ℤ]
      integralSingularHomology n Sphere :=
  integralSingularHomologyHomotopyEquiv n
    BoundaryHomotopySphere.boundarySphereHomotopyEquiv

/-- The same actual homotopy-induced isomorphism after the explicit natural
coefficient comparison on both source and target. -/
def boundarySphereIntegerHomologyEquiv (n : ℕ) :
    BoundaryIntegerHomology n ≃ₗ[ℤ] SphereIntegerHomology n :=
  ((moduleCatIsoLinearEquiv (integerCoefficientIso n BoundarySpace)).symm.trans
      (boundarySphereVendorHomologyEquiv n)).trans
    (moduleCatIsoLinearEquiv (integerCoefficientIso n Sphere))

/-- The forward map retained by `boundarySphereIntegerHomologyEquiv` is the
actual induced map, with the coefficient comparison displayed explicitly. -/
theorem boundarySphereIntegerHomologyEquiv_apply (n : ℕ)
    (a : BoundaryIntegerHomology n) :
    boundarySphereIntegerHomologyEquiv n a =
      (integerCoefficientIso n Sphere).hom
        (integralSingularHomologyMap n
          BoundaryHomotopySphere.boundarySphereHomotopyEquiv.toFun
          ((integerCoefficientIso n BoundarySpace).inv a)) := rfl

/-! ## Vendor sphere calculations -/

theorem referenceSphere_finrank :
    Module.finrank ℝ R148Reference.E = 3 := by
  exact finrank_euclideanSpace

/-- The vendor's genuine top-dimensional sphere computation. -/
def vendorSphereH2Equiv :
    integralSingularHomology 2 Sphere ≃ₗ[ℤ] ℤ :=
  integralSphereTopHomologyEquiv 1 R148Reference.E (by
    simpa using referenceSphere_finrank)

/-- The vendor's genuine positive-degree vanishing computation away from
the top degree. -/
theorem vendorSpherePositiveSubsingleton (k : ℕ)
    (hk0 : k ≠ 0) (hk2 : k ≠ 2) :
    Subsingleton (integralSingularHomology k Sphere) :=
  integralSphereHomology_subsingleton 2 k R148Reference.E
    (by simpa using referenceSphere_finrank) hk0 hk2

/-! ## Integer homology of the sphere and of the actual boundary -/

/-- The vendor sphere H2 class transported through the explicit coefficient
isomorphism. -/
def sphereIntegerH2Equiv :
    SphereIntegerHomology 2 ≃ₗ[ℤ] ℤ :=
  (moduleCatIsoLinearEquiv (integerCoefficientIso 2 Sphere)).symm.trans
    vendorSphereH2Equiv

theorem sphereIntegerPositiveSubsingleton (k : ℕ)
    (hk0 : k ≠ 0) (hk2 : k ≠ 2) :
    Subsingleton (SphereIntegerHomology k) := by
  let e := moduleCatIsoLinearEquiv (integerCoefficientIso k Sphere)
  letI : Subsingleton (integralSingularHomology k Sphere) :=
    vendorSpherePositiveSubsingleton k hk0 hk2
  refine ⟨fun a b => ?_⟩
  apply e.symm.injective
  exact Subsingleton.elim _ _

theorem sphereIntegerIsZeroOfPositiveNeTwo (k : ℕ) (hk : 0 < k)
    (hk2 : k ≠ 2) : IsZero (SphereIntegerHomology k) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact sphereIntegerPositiveSubsingleton k (Nat.ne_of_gt hk) hk2

theorem boundaryIntegerPositiveSubsingleton (k : ℕ)
    (hk0 : k ≠ 0) (hk2 : k ≠ 2) :
    Subsingleton (BoundaryIntegerHomology k) := by
  let e := boundarySphereIntegerHomologyEquiv k
  letI : Subsingleton (SphereIntegerHomology k) :=
    sphereIntegerPositiveSubsingleton k hk0 hk2
  refine ⟨fun a b => ?_⟩
  apply e.injective
  exact Subsingleton.elim _ _

/-- Every positive degree other than the sphere's top degree vanishes for
the entire actual boundary. -/
theorem boundaryIntegerHomologyIsZeroOfPositiveNeTwo (k : ℕ) (hk : 0 < k)
    (hk2 : k ≠ 2) : IsZero (BoundaryIntegerHomology k) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact boundaryIntegerPositiveSubsingleton k (Nat.ne_of_gt hk) hk2

/-- The entire actual boundary has zero integral H1. -/
theorem boundaryIntegerH1IsZero : IsZero (BoundaryIntegerHomology 1) :=
  boundaryIntegerHomologyIsZeroOfPositiveNeTwo 1 (by norm_num) (by norm_num)

/-- The entire actual boundary has integral H2 explicitly equivalent to ℤ.
This equivalence is the actual boundary-to-sphere homology map followed by
the vendor sphere top-homology equivalence and the explicit coefficient
comparison. -/
def boundaryIntegerH2Equiv : BoundaryIntegerHomology 2 ≃ₗ[ℤ] ℤ :=
  (boundarySphereIntegerHomologyEquiv 2).trans sphereIntegerH2Equiv

end RauzyN4.R148BoundaryAbsoluteHomology
