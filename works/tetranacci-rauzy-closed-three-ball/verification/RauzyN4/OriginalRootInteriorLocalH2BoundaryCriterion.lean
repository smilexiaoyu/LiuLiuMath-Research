import RauzyN4.OriginalRootPerimeterLocalH2Obstruction

/-! Exact boundary-inclusion criterion for the interior root-local H2 generator. -/
noncomputable section
open Set Metric Module CategoryTheory CategoryTheory.Limits ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.InteriorRootLocalH2BoundaryCriterion

theorem linearMap_bijective_iff_maps_integer_generator
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (f : M →ₗ[ℤ] N) (g : M)
    (hg : Function.Bijective (fun z : ℤ => z • g)) :
    Function.Bijective f ↔ Function.Bijective (fun z : ℤ => z • f g) := by
  have hfun : (fun z : ℤ => z • f g) = f ∘ (fun z : ℤ => z • g) := by
    funext z
    exact (map_zsmul f z g).symm
  rw [hfun]
  exact (Function.Bijective.of_comp_iff f hg).symm

theorem integer_generator_bijective_iff_linearEquiv_image
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (e : M ≃ₗ[ℤ] N) (g : M) :
    Function.Bijective (fun z : ℤ => z • g) ↔
      Function.Bijective (fun z : ℤ => z • e g) := by
  have hfun : (fun z : ℤ => z • e g) = e ∘ (fun z : ℤ => z • g) := by
    funext z
    exact (map_zsmul e z g).symm
  rw [hfun]
  exact (Function.Bijective.of_comp_iff' e.bijective
    (fun z : ℤ => z • g)).symm

def interiorRootPuncture (r : Fin 12) (x : rootIntrinsicInterior r) :
    Set (rootContact r) := ({x.val}ᶜ : Set (rootContact r))

def perimeterToInteriorRootPuncture (r : Fin 12)
    (x : rootIntrinsicInterior r) :
    C(rootIntrinsicPerimeter r, interiorRootPuncture r x) :=
  singularPairRestriction (ContinuousMap.id (rootContact r))
    (rootIntrinsicPerimeter_mapsTo_puncture r x.val x.property)

def perimeterToInteriorPunctureH1 (r : Fin 12)
    (x : rootIntrinsicInterior r) :
    integralSingularHomology 1 (rootIntrinsicPerimeter r) →ₗ[ℤ]
      integralSingularHomology 1 (interiorRootPuncture r x) :=
  integralSingularHomologyMap 1 (perimeterToInteriorRootPuncture r x)

def interiorRootLocalH2ToPuncturedH1Equiv (r : Fin 12)
    (x : rootIntrinsicInterior r) :
    integralLocalHomology 2 x.val ≃ₗ[ℤ]
      integralSingularHomology 1 (interiorRootPuncture r x) := by
  letI := OriginalExtensor.original_roots_contractible r
  exact integralRelativeConnectingEquivOfContractible 1 (by decide)
    (interiorRootPuncture r x)

theorem interiorRootLocalH2ToPuncturedH1Equiv_apply (r : Fin 12)
    (x : rootIntrinsicInterior r) (a : integralLocalHomology 2 x.val) :
    interiorRootLocalH2ToPuncturedH1Equiv r x a =
      integralRelativeConnecting 1 (interiorRootPuncture r x) a := rfl

theorem interior_local_fundamental_boundary_naturality (r : Fin 12)
    (x : rootIntrinsicInterior r) :
    interiorRootLocalH2ToPuncturedH1Equiv r x
      (rootInteriorLocalFundamentalClass r x.val x.property) =
    perimeterToInteriorPunctureH1 r x
      (PerimeterFundamentalLocalization.rootIntrinsicPerimeterFundamentalClass r) := by
  have h := LinearMap.congr_fun
    (integralRelativeConnecting_natural 1
      (ContinuousMap.id (rootContact r))
      (rootIntrinsicPerimeter_mapsTo_puncture r x.val x.property))
    (rootRelativeFundamentalClass r)
  exact h.symm

theorem interior_local_fundamental_generator_iff_boundary_map_bijective
    (r : Fin 12) (x : rootIntrinsicInterior r) :
    Function.Bijective (fun z : ℤ =>
      z • rootInteriorLocalFundamentalClass r x.val x.property) ↔
    Function.Bijective (perimeterToInteriorPunctureH1 r x) := by
  let C := interiorRootLocalH2ToPuncturedH1Equiv r x
  let c := rootInteriorLocalFundamentalClass r x.val x.property
  let F := perimeterToInteriorPunctureH1 r x
  let g := PerimeterFundamentalLocalization.rootIntrinsicPerimeterFundamentalClass r
  have hC : Function.Bijective (fun z : ℤ => z • c) ↔
      Function.Bijective (fun z : ℤ => z • C c) :=
    integer_generator_bijective_iff_linearEquiv_image C c
  have hnat : C c = F g :=
    interior_local_fundamental_boundary_naturality r x
  have hg : Function.Bijective (fun z : ℤ => z • g) :=
    PerimeterFundamentalLocalization.rootIntrinsicPerimeterFundamentalClass_generator r
  have hF : Function.Bijective F ↔
      Function.Bijective (fun z : ℤ => z • F g) :=
    linearMap_bijective_iff_maps_integer_generator F g hg
  rw [hnat] at hC
  exact hC.trans hF.symm

theorem interior_local_fundamental_nonzero_of_boundary_map_bijective
    (r : Fin 12) (x : rootIntrinsicInterior r)
    (hF : Function.Bijective (perimeterToInteriorPunctureH1 r x)) :
    rootInteriorLocalFundamentalClass r x.val x.property ≠ 0 := by
  have hgen := (interior_local_fundamental_generator_iff_boundary_map_bijective r x).2 hF
  intro hz
  have h10 := hgen.1 (show (1 : ℤ) • rootInteriorLocalFundamentalClass r x.val x.property =
    (0 : ℤ) • rootInteriorLocalFundamentalClass r x.val x.property by simp [hz])
  exact one_ne_zero h10

end RauzyN4.InteriorRootLocalH2BoundaryCriterion
