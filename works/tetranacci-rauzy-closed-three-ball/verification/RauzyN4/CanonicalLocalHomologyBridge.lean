import RauzyN4.OriginalRootLocalH1Zero
import RauzyN4.OriginalRootIntrinsicPointTypes
import DifferentialGeometry.Topology.Homology.IntegralReducedCoefficientBridge
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalHomology

/-! Exact coefficient bridge for the same original punctured pairs. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set
open DifferentialGeometry.Topology
namespace RauzyN4.CanonicalLocalBridge

def relativeChainsCoeffIso (X : Type) [TopologicalSpace X] (A : Set X) :
    DifferentialGeometry.Topology.integralRelativeChains A ≅
      RauzyN4.IntegerHomology.relativeChains (TopCat.of X) A := by
  let p := integralSingularChainsCoeffIso A
  let q := integralSingularChainsCoeffIso X
  refine cokernel.mapIso
      (DifferentialGeometry.Topology.integralSingularChainMap
        (DifferentialGeometry.Topology.singularSubspaceInclusion A))
      (RauzyN4.IntegerHomology.chains.map
        (RauzyN4.IntegerHomology.inclusion (TopCat.of X) A)) p q ?_
  change
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
      (DifferentialGeometry.Topology.singularSubspaceInclusion A)))
        DifferentialGeometry.Topology.integralSingularCoefficients ≫
      (DifferentialGeometry.Topology.integralSingularChainsCoeffIso X).hom =
    (DifferentialGeometry.Topology.integralSingularChainsCoeffIso A).hom ≫
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
        (DifferentialGeometry.Topology.singularSubspaceInclusion A))) (ModuleCat.of ℤ ℤ)
  exact (DifferentialGeometry.Topology.integralSingularChainsCoeffIso_naturality
    (DifferentialGeometry.Topology.singularSubspaceInclusion A)).symm


def relativeHomologyCoeffIso (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    integralRelativeHomology n A ≅ IntegerHomology.relativeHomology (TopCat.of X) A n :=
  HomologicalComplex.homologyMapIso (relativeChainsCoeffIso X A) n

def localHomologyCoeffIso (X : Type) [TopologicalSpace X] (x : X) (n : ℕ) :
    integralLocalHomology n x ≅
      IntegerHomology.relativeHomology (TopCat.of X) ({x}ᶜ : Set X) n :=
  relativeHomologyCoeffIso X ({x}ᶜ : Set X) n

theorem puncturedRoot_eq_compl_singleton (r : Fin 12) (x : rootContact r) :
    OriginalIntegralHomology.puncturedRoot r x = ({x}ᶜ : Set (rootContact r)) := by
  ext y
  simp [OriginalIntegralHomology.puncturedRoot]

def originalCanonicalLocalHomologyIso (r : Fin 12) (x : rootContact r) (n : ℕ) :
    integralLocalHomology n x ≅ OriginalIntegralHomology.rootLocalHomology r x n := by
  change integralLocalHomology n x ≅
    IntegerHomology.relativeHomology (TopCat.of (rootContact r))
      (OriginalIntegralHomology.puncturedRoot r x) n
  rw [puncturedRoot_eq_compl_singleton r x]
  exact localHomologyCoeffIso (rootContact r) x n

theorem originalCanonicalLocalH0_isZero (r : Fin 12) (x : rootContact r) :
    IsZero (integralLocalHomology 0 x) :=
  (OriginalIntegralHomology.original_local_H0_zero r x).of_iso
    (originalCanonicalLocalHomologyIso r x 0)

theorem originalCanonicalLocalH1_isZero (r : Fin 12) (x : rootContact r) :
    IsZero (integralLocalHomology 1 x) :=
  (OriginalIntegralHomology.original_local_H1_zero r x).of_iso
    (originalCanonicalLocalHomologyIso r x 1)

def perimeterInclusion (r : Fin 12) : C(rootIntrinsicPerimeter r, rootContact r) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem perimeterInclusion_mapsTo_puncture (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    MapsTo (perimeterInclusion r) ({x}ᶜ : Set (rootIntrinsicPerimeter r))
      ({(x : rootContact r)}ᶜ : Set (rootContact r)) := by
  intro y hy h
  apply hy
  apply Subtype.ext
  exact h

def perimeterLocalH1ToRootLocalH1 (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    integralLocalHomology 1 x →ₗ[ℤ] integralLocalHomology 1 (x : rootContact r) :=
  integralRelativeHomologyMap 1 (perimeterInclusion r)
    (perimeterInclusion_mapsTo_puncture r x)

theorem perimeterLocalH1ToRootLocalH1_eq_zero (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    perimeterLocalH1ToRootLocalH1 r x = 0 := by
  letI : Subsingleton (integralLocalHomology 1 (x : rootContact r)) :=
    ModuleCat.subsingleton_of_isZero
      (originalCanonicalLocalH1_isZero r (x : rootContact r))
  apply LinearMap.ext
  intro z
  exact Subsingleton.elim _ _

end RauzyN4.CanonicalLocalBridge
