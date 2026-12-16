import RauzyN4.OriginalRootInteriorLocalH2BoundaryCriterion

/-! Geometric certificates sufficient for the two remaining full-root local-H2 values. -/
noncomputable section
open Set Metric Module CategoryTheory CategoryTheory.Limits ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.RootLocalH2GeometricCertificates

theorem perimeterRootLocalH2_isZero_iff_punctureH1_subsingleton
    (r : Fin 12) (x : rootIntrinsicPerimeter r) :
    IsZero (integralLocalHomology 2 x.val) ↔
      Subsingleton (integralSingularHomology 1
        (PerimeterRootLocalH2Obstruction.rootPuncture r x)) := by
  let e := PerimeterRootLocalH2Obstruction.rootLocalH2ToPuncturedRootH1Equiv r x
  constructor
  · intro h
    letI : Subsingleton (integralLocalHomology 2 x.val) :=
      ModuleCat.subsingleton_of_isZero h
    exact ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩
  · intro h
    letI := h
    letI : Subsingleton (integralLocalHomology 2 x.val) :=
      ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
    exact ModuleCat.isZero_of_subsingleton _

theorem perimeterRootLocalH2_isZero_of_puncture_contractible
    (r : Fin 12) (x : rootIntrinsicPerimeter r)
    [ContractibleSpace (PerimeterRootLocalH2Obstruction.rootPuncture r x)] :
    IsZero (integralLocalHomology 2 x.val) := by
  apply (perimeterRootLocalH2_isZero_iff_punctureH1_subsingleton r x).2
  exact integralSingularHomology_subsingleton_of_contractible 1 (by decide)
    (PerimeterRootLocalH2Obstruction.rootPuncture r x)

theorem interior_local_fundamental_generator_of_boundary_homotopyEquiv
    (r : Fin 12) (x : rootIntrinsicInterior r)
    (e : (rootIntrinsicPerimeter r) ≃ₕ
      InteriorRootLocalH2BoundaryCriterion.interiorRootPuncture r x)
    (he : e.toFun =
      InteriorRootLocalH2BoundaryCriterion.perimeterToInteriorRootPuncture r x) :
    Function.Bijective (fun z : ℤ =>
      z • rootInteriorLocalFundamentalClass r x.val x.property) := by
  apply (InteriorRootLocalH2BoundaryCriterion.interior_local_fundamental_generator_iff_boundary_map_bijective r x).2
  have hb := (integralSingularHomologyHomotopyEquiv 1 e).bijective
  change Function.Bijective
    (integralSingularHomologyMap 1
      (InteriorRootLocalH2BoundaryCriterion.perimeterToInteriorRootPuncture r x))
  rw [← he]
  exact hb

theorem interior_local_fundamental_nonzero_of_boundary_homotopyEquiv
    (r : Fin 12) (x : rootIntrinsicInterior r)
    (e : (rootIntrinsicPerimeter r) ≃ₕ
      InteriorRootLocalH2BoundaryCriterion.interiorRootPuncture r x)
    (he : e.toFun =
      InteriorRootLocalH2BoundaryCriterion.perimeterToInteriorRootPuncture r x) :
    rootInteriorLocalFundamentalClass r x.val x.property ≠ 0 := by
  have hg := interior_local_fundamental_generator_of_boundary_homotopyEquiv r x e he
  intro hz
  have h10 := hg.1 (show (1 : ℤ) • rootInteriorLocalFundamentalClass r x.val x.property =
    (0 : ℤ) • rootInteriorLocalFundamentalClass r x.val x.property by simp [hz])
  exact one_ne_zero h10

end RauzyN4.RootLocalH2GeometricCertificates
