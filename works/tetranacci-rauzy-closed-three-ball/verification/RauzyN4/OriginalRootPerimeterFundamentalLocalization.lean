import RauzyN4.OriginalRootPerimeterLocalHomology
import RauzyN4.CanonicalLocalHomologyBridge
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractiblePairOne

noncomputable section
open Set Metric Module CategoryTheory CategoryTheory.Limits ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PerimeterFundamentalLocalization

def rootRelativeConnectingEquiv (r : Fin 12) :
    integralRelativeHomology 2 (rootIntrinsicPerimeter r) ≃ₗ[ℤ]
      integralSingularHomology 1 (rootIntrinsicPerimeter r) := by
  letI := OriginalExtensor.original_roots_contractible r
  exact integralRelativeConnectingEquivOfContractible 1 (by decide)
    (rootIntrinsicPerimeter r)

theorem rootRelativeConnectingEquiv_apply (r : Fin 12)
    (a : integralRelativeHomology 2 (rootIntrinsicPerimeter r)) :
    rootRelativeConnectingEquiv r a =
      integralRelativeConnecting 1 (rootIntrinsicPerimeter r) a := rfl

theorem rootRelativeH2EquivInt_eq (r : Fin 12) :
    rootRelativeH2EquivInt r =
      (rootRelativeConnectingEquiv r).trans (rootIntrinsicPerimeterH1EquivInt r) := rfl

theorem rootRelativeFundamentalClass_generator (r : Fin 12) :
    Function.Bijective (fun z : ℤ => z • rootRelativeFundamentalClass r) := by
  let e := rootRelativeH2EquivInt r
  have hc : e (rootRelativeFundamentalClass r) = 1 :=
    rootRelativeFundamentalClass_coordinate r
  constructor
  · intro a b hab
    have h := congrArg e hab
    rw [map_zsmul, map_zsmul, hc] at h
    simpa using h
  · intro c
    refine ⟨e c, ?_⟩
    apply e.injective
    rw [map_zsmul, hc]
    simp

def rootIntrinsicPerimeterFundamentalClass (r : Fin 12) :
    integralSingularHomology 1 (rootIntrinsicPerimeter r) :=
  integralRelativeConnecting 1 (rootIntrinsicPerimeter r)
    (rootRelativeFundamentalClass r)

theorem rootIntrinsicPerimeterFundamentalClass_coordinate (r : Fin 12) :
    rootIntrinsicPerimeterH1EquivInt r
      (rootIntrinsicPerimeterFundamentalClass r) = 1 :=
  rootRelativeFundamentalClass_boundary_coordinate r

theorem rootIntrinsicPerimeterFundamentalClass_generator (r : Fin 12) :
    Function.Bijective (fun z : ℤ => z • rootIntrinsicPerimeterFundamentalClass r) := by
  let e := rootIntrinsicPerimeterH1EquivInt r
  have hc : e (rootIntrinsicPerimeterFundamentalClass r) = 1 :=
    rootIntrinsicPerimeterFundamentalClass_coordinate r
  constructor
  · intro a b hab
    have h := congrArg e hab
    rw [map_zsmul, map_zsmul, hc] at h
    simpa using h
  · intro c
    refine ⟨e c, ?_⟩
    apply e.injective
    rw [map_zsmul, hc]
    simp

theorem perimeter_pathConnectedSpace (r : Fin 12) :
    PathConnectedSpace (rootIntrinsicPerimeter r) := by
  let e := PerimeterLocalHomology.perimeterCircleHomeomorph r
  letI : PathConnectedSpace Circle :=
    unitSphere_pathConnected_of_finrank (E := ℂ) (by simp [Module.finrank])
  exact e.surjective.pathConnectedSpace e.continuous

theorem perimeterPuncture_contractibleSpace (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    ContractibleSpace ({x}ᶜ : Set (rootIntrinsicPerimeter r)) := by
  let e := PerimeterLocalHomology.perimeterCircleHomeomorph r
  let t : Circle := e.symm x
  letI : ContractibleSpace ({t}ᶜ : Set Circle) := spherePuncture_contractible t
  exact (PerimeterLocalHomology.perimeterPunctureHomeomorph r x).symm.contractibleSpace

def perimeterAbsoluteToLocalH1Iso (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    integralSingularHomology 1 (rootIntrinsicPerimeter r) ≅
      integralLocalHomology 1 x := by
  letI : PathConnectedSpace (rootIntrinsicPerimeter r) := perimeter_pathConnectedSpace r
  letI : ContractibleSpace ({x}ᶜ : Set (rootIntrinsicPerimeter r)) :=
    perimeterPuncture_contractibleSpace r x
  exact integralAbsoluteToRelativeOneIsoOfContractible
    ({x}ᶜ : Set (rootIntrinsicPerimeter r))

theorem perimeterAbsoluteToLocalH1Iso_hom (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    (perimeterAbsoluteToLocalH1Iso r x).hom.hom =
      integralAbsoluteToRelative 1 ({x}ᶜ : Set (rootIntrinsicPerimeter r)) := rfl

def perimeterBoundaryLocalClass (r : Fin 12)
    (x : rootIntrinsicPerimeter r) : integralLocalHomology 1 x :=
  (perimeterAbsoluteToLocalH1Iso r x).hom.hom
    (rootIntrinsicPerimeterFundamentalClass r)

theorem perimeterBoundaryLocalClass_eq (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    perimeterBoundaryLocalClass r x =
      integralAbsoluteToRelative 1 ({x}ᶜ : Set (rootIntrinsicPerimeter r))
        (rootIntrinsicPerimeterFundamentalClass r) := rfl

def perimeterBoundaryLocalH1EquivInt (r : Fin 12)
    (x : rootIntrinsicPerimeter r) : integralLocalHomology 1 x ≃ₗ[ℤ] ℤ :=
  (perimeterAbsoluteToLocalH1Iso r x).symm.toLinearEquiv.trans
    (rootIntrinsicPerimeterH1EquivInt r)

theorem perimeterBoundaryLocalClass_coordinate (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    perimeterBoundaryLocalH1EquivInt r x (perimeterBoundaryLocalClass r x) = 1 := by
  let I := (perimeterAbsoluteToLocalH1Iso r x).toLinearEquiv
  change rootIntrinsicPerimeterH1EquivInt r (I.symm (I
    (rootIntrinsicPerimeterFundamentalClass r))) = 1
  rw [I.symm_apply_apply]
  exact rootIntrinsicPerimeterFundamentalClass_coordinate r

theorem perimeterBoundaryLocalClass_generator (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    Function.Bijective (fun z : ℤ => z • perimeterBoundaryLocalClass r x) := by
  let I := (perimeterAbsoluteToLocalH1Iso r x).toLinearEquiv
  let g := rootIntrinsicPerimeterFundamentalClass r
  have hclass : perimeterBoundaryLocalClass r x = I g := rfl
  have hg := rootIntrinsicPerimeterFundamentalClass_generator r
  constructor
  · intro a b hab
    rw [hclass] at hab
    have h := congrArg I.symm hab
    rw [map_zsmul, map_zsmul, I.symm_apply_apply] at h
    exact hg.1 (by simpa only [g] using h)
  · intro c
    obtain ⟨z, hz⟩ := hg.2 (I.symm c)
    refine ⟨z, ?_⟩
    rw [hclass]
    apply I.symm.injective
    rw [map_zsmul, I.symm_apply_apply]
    simpa only [g] using hz

theorem perimeterBoundaryLocalClass_toRoot_eq_zero (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    CanonicalLocalBridge.perimeterLocalH1ToRootLocalH1 r x
      (perimeterBoundaryLocalClass r x) = 0 := by
  rw [CanonicalLocalBridge.perimeterLocalH1ToRootLocalH1_eq_zero]
  rfl

end RauzyN4.PerimeterFundamentalLocalization
