import RauzyN4.OriginalRootIntrinsicPointTypes
import RauzyN4.OriginalRootStrongContraction
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereRank
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalHomology

noncomputable section
open Set Metric CategoryTheory CategoryTheory.Limits ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4


def circleH1EquivInt : integralSingularHomology 1 Circle ≃ₗ[ℤ] ℤ := by
  letI : PathConnectedSpace (sphere (0 : ℂ) 1) :=
    unitSphere_pathConnected_of_finrank (E := ℂ) (by simp [Module.finrank])
  let v : Circle := 1
  let e := integralSphereHomologyOneReducedEquiv v
  have hd : Module.finrank ℝ ℂ = 2 := by simp [Module.finrank]
  have hp : Module.finrank ℝ (ℝ ∙ ((-v : Circle) : ℂ))ᗮ = 1 :=
    unitSpherePoleHyperplane_finrank 1 hd (-v)
  exact e.trans (integralZeroSphereReducedEquiv hp)

def rootPerimeterH1EquivInt (r : Fin 12) :
    integralSingularHomology 1 (rootPerimeter r) ≃ₗ[ℤ] ℤ :=
  (integralSingularHomologyHomotopyEquiv 1
    (rootPerimeterCircle r).symm.toHomotopyEquiv).trans circleH1EquivInt


def rootIntrinsicPerimeterHomeomorph (r : Fin 12) :
    rootIntrinsicPerimeter r ≃ₜ rootPerimeter r where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, rootPerimeter_subset_root r y.property⟩, y.property⟩
  left_inv x := by rfl
  right_inv y := by rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk continuous_subtype_val _) _

def rootIntrinsicPerimeterH1EquivInt (r : Fin 12) :
    integralSingularHomology 1 (rootIntrinsicPerimeter r) ≃ₗ[ℤ] ℤ :=
  (integralSingularHomologyHomotopyEquiv 1
    (rootIntrinsicPerimeterHomeomorph r).toHomotopyEquiv).trans
      (rootPerimeterH1EquivInt r)

def rootRelativeH2EquivInt (r : Fin 12) :
    integralRelativeHomology 2 (rootIntrinsicPerimeter r) ≃ₗ[ℤ] ℤ := by
  letI := RauzyN4.OriginalExtensor.original_roots_contractible r
  exact (integralRelativeConnectingEquivOfContractible 1 (by decide)
    (rootIntrinsicPerimeter r)).trans (rootIntrinsicPerimeterH1EquivInt r)

def rootRelativeFundamentalClass (r : Fin 12) :
    integralRelativeHomology 2 (rootIntrinsicPerimeter r) :=
  (rootRelativeH2EquivInt r).symm 1

theorem rootRelativeFundamentalClass_coordinate (r : Fin 12) :
    rootRelativeH2EquivInt r (rootRelativeFundamentalClass r) = 1 :=
  (rootRelativeH2EquivInt r).apply_symm_apply 1


theorem rootRelativeFundamentalClass_boundary_coordinate (r : Fin 12) :
    rootIntrinsicPerimeterH1EquivInt r
      (integralRelativeConnecting 1 (rootIntrinsicPerimeter r)
        (rootRelativeFundamentalClass r)) = 1 := by
  exact rootRelativeFundamentalClass_coordinate r

theorem rootIntrinsicPerimeter_mapsTo_puncture (r : Fin 12)
    (x : rootContact r) (hi : x ∈ rootIntrinsicInterior r) :
    MapsTo (ContinuousMap.id (rootContact r)) (rootIntrinsicPerimeter r)
      ({x}ᶜ : Set (rootContact r)) := by
  intro y hy
  change y ≠ x
  intro h
  subst y
  exact (root_intrinsic_interior_iff_not_perimeter r x).mp hi hy

def rootInteriorLocalizationMap (r : Fin 12) (x : rootContact r)
    (hi : x ∈ rootIntrinsicInterior r) :
    integralRelativeHomology 2 (rootIntrinsicPerimeter r) →ₗ[ℤ]
      integralLocalHomology 2 x :=
  integralRelativeHomologyMap 2 (ContinuousMap.id (rootContact r))
    (rootIntrinsicPerimeter_mapsTo_puncture r x hi)

def rootInteriorLocalFundamentalClass (r : Fin 12) (x : rootContact r)
    (hi : x ∈ rootIntrinsicInterior r) : integralLocalHomology 2 x :=
  rootInteriorLocalizationMap r x hi (rootRelativeFundamentalClass r)

end RauzyN4
