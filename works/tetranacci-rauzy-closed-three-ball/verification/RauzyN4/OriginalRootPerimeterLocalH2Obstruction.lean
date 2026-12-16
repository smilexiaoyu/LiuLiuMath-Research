import RauzyN4.OriginalRootPerimeterFundamentalLocalization
import RauzyN4.OriginalRootLocalNeighborhoodExcision
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractiblePairOne

/-! Exact obstruction group for full-root local H2 at intrinsic-perimeter points. -/
noncomputable section
open Set Metric Module CategoryTheory CategoryTheory.Limits ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PerimeterRootLocalH2Obstruction

def rootPuncture (r : Fin 12) (x : rootIntrinsicPerimeter r) :
    Set (rootContact r) := ({(x.val : rootContact r)}ᶜ : Set (rootContact r))

def perimeterPuncture (r : Fin 12) (x : rootIntrinsicPerimeter r) :
    Set (rootIntrinsicPerimeter r) := ({x}ᶜ : Set (rootIntrinsicPerimeter r))

def puncturedPerimeterInRootPuncture (r : Fin 12)
    (x : rootIntrinsicPerimeter r) : Set (rootPuncture r x) :=
  {y | (y.val : rootContact r) ∈ rootIntrinsicPerimeter r}

def perimeterPunctureHomeomorphInRootPuncture (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    perimeterPuncture r x ≃ₜ puncturedPerimeterInRootPuncture r x where
  toFun y := ⟨⟨y.val.val, by
    intro h
    apply y.property
    apply Subtype.ext
    exact h⟩, y.val.property⟩
  invFun z := ⟨⟨z.val.val, z.property⟩, by
    intro h
    apply z.val.property
    exact congrArg Subtype.val h⟩
  left_inv y := by rfl
  right_inv z := by rfl
  continuous_toFun := Continuous.subtype_mk
    (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _) _

theorem rootPuncture_pathConnectedSpace (r : Fin 12)
    (x : rootIntrinsicPerimeter r) : PathConnectedSpace (rootPuncture r x) := by
  rw [show rootPuncture r x =
    OriginalIntegralHomology.puncturedRoot r x.val from rfl]
  exact OriginalIntegralHomology.original_punctured_root_pathConnectedSpace r x.val

theorem perimeterPuncture_contractibleSpace (r : Fin 12)
    (x : rootIntrinsicPerimeter r) : ContractibleSpace (perimeterPuncture r x) :=
  PerimeterFundamentalLocalization.perimeterPuncture_contractibleSpace r x

theorem puncturedPerimeterInRootPuncture_contractibleSpace (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    ContractibleSpace (puncturedPerimeterInRootPuncture r x) := by
  letI : ContractibleSpace (perimeterPuncture r x) :=
    perimeterPuncture_contractibleSpace r x
  exact (perimeterPunctureHomeomorphInRootPuncture r x).symm.contractibleSpace

def rootLocalH2ToPuncturedRootH1Equiv (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    integralLocalHomology 2 x.val ≃ₗ[ℤ]
      integralSingularHomology 1 (rootPuncture r x) := by
  letI := OriginalExtensor.original_roots_contractible r
  exact integralRelativeConnectingEquivOfContractible 1 (by decide)
    (rootPuncture r x)

theorem rootLocalH2ToPuncturedRootH1Equiv_apply (r : Fin 12)
    (x : rootIntrinsicPerimeter r)
    (a : integralLocalHomology 2 x.val) :
    rootLocalH2ToPuncturedRootH1Equiv r x a =
      integralRelativeConnecting 1 (rootPuncture r x) a := rfl

def puncturedRootH1ToRelativePerimeterH1Iso (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    integralSingularHomology 1 (rootPuncture r x) ≅
      integralRelativeHomology 1 (puncturedPerimeterInRootPuncture r x) := by
  letI : PathConnectedSpace (rootPuncture r x) :=
    rootPuncture_pathConnectedSpace r x
  letI : ContractibleSpace (puncturedPerimeterInRootPuncture r x) :=
    puncturedPerimeterInRootPuncture_contractibleSpace r x
  exact integralAbsoluteToRelativeOneIsoOfContractible
    (puncturedPerimeterInRootPuncture r x)

theorem puncturedRootH1ToRelativePerimeterH1Iso_hom (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    (puncturedRootH1ToRelativePerimeterH1Iso r x).hom.hom =
      integralAbsoluteToRelative 1 (puncturedPerimeterInRootPuncture r x) := rfl

def perimeterRootLocalH2ObstructionEquiv (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    integralLocalHomology 2 x.val ≃ₗ[ℤ]
      integralRelativeHomology 1 (puncturedPerimeterInRootPuncture r x) :=
  (rootLocalH2ToPuncturedRootH1Equiv r x).trans
    (puncturedRootH1ToRelativePerimeterH1Iso r x).toLinearEquiv

theorem perimeterRootLocalH2_isZero_of_obstruction_subsingleton (r : Fin 12)
    (x : rootIntrinsicPerimeter r)
    [Subsingleton (integralRelativeHomology 1
      (puncturedPerimeterInRootPuncture r x))] :
    IsZero (integralLocalHomology 2 x.val) := by
  let e := perimeterRootLocalH2ObstructionEquiv r x
  letI : Subsingleton (integralLocalHomology 2 x.val) :=
    ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
  exact ModuleCat.isZero_of_subsingleton _

theorem obstruction_subsingleton_of_perimeterRootLocalH2_isZero (r : Fin 12)
    (x : rootIntrinsicPerimeter r)
    (h : IsZero (integralLocalHomology 2 x.val)) :
    Subsingleton (integralRelativeHomology 1
      (puncturedPerimeterInRootPuncture r x)) := by
  let e := perimeterRootLocalH2ObstructionEquiv r x
  letI : Subsingleton (integralLocalHomology 2 x.val) :=
    ModuleCat.subsingleton_of_isZero h
  exact ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩

theorem perimeterRootLocalH2_isZero_iff_obstruction_subsingleton (r : Fin 12)
    (x : rootIntrinsicPerimeter r) :
    IsZero (integralLocalHomology 2 x.val) ↔
      Subsingleton (integralRelativeHomology 1
        (puncturedPerimeterInRootPuncture r x)) := by
  constructor
  · exact obstruction_subsingleton_of_perimeterRootLocalH2_isZero r x
  · intro h
    letI := h
    exact perimeterRootLocalH2_isZero_of_obstruction_subsingleton r x

end RauzyN4.PerimeterRootLocalH2Obstruction
