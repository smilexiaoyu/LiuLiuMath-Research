import RauzyN4.OriginalRootRelativeFundamentalClass
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalVanishing
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SpherePuncture
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeZero
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
open Set Metric Module CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.PerimeterLocalHomology

abbrev E1 := EuclideanSpace ℝ (Fin 1)

def localFinrankOneEquivInt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : finrank ℝ E = 1) (p : E) :
    integralLocalHomology 1 p ≃ₗ[ℤ] ℤ := by
  have hex := exists_integralLocalHomology_generator p
  rw [hd] at hex
  let c := Classical.choose hex
  have hc : Function.Bijective (fun k : ℤ => k • c) := Classical.choose_spec hex
  let f : ℤ →+ integralLocalHomology 1 p :=
    { toFun := fun k => k • c
      map_zero' := zero_zsmul c
      map_add' := fun a b => add_zsmul c a b }
  have hf : Function.Bijective f := hc
  exact (AddEquiv.ofBijective f hf).toIntLinearEquiv.symm

def circleLocalH1EquivInt (t : Circle) : integralLocalHomology 1 t ≃ₗ[ℤ] ℤ :=
  (integralLocalHomologyChartIso (Y := E1) 1 t).toLinearEquiv.trans
    (localFinrankOneEquivInt E1 (by simp [E1, finrank_euclideanSpace]) (chartAt E1 t t))

def perimeterCircleHomeomorph (r : Fin 12) : Circle ≃ₜ rootIntrinsicPerimeter r :=
  (rootPerimeterCircle r).trans (rootIntrinsicPerimeterHomeomorph r).symm

def perimeterLocalH1EquivInt (r : Fin 12) (x : rootIntrinsicPerimeter r) :
    integralLocalHomology 1 x ≃ₗ[ℤ] ℤ := by
  let e := perimeterCircleHomeomorph r
  let t := e.symm x
  rw [← e.apply_symm_apply x]
  exact (integralLocalHomologyHomeomorphIso 1 e t).symm.toLinearEquiv.trans
    (circleLocalH1EquivInt t)

def perimeterLocalH1Generator (r : Fin 12) (x : rootIntrinsicPerimeter r) :
    integralLocalHomology 1 x := (perimeterLocalH1EquivInt r x).symm 1

theorem perimeterLocalH1Generator_coordinate (r : Fin 12) (x : rootIntrinsicPerimeter r) :
    perimeterLocalH1EquivInt r x (perimeterLocalH1Generator r x) = 1 :=
  (perimeterLocalH1EquivInt r x).apply_symm_apply 1

theorem perimeterLocalH1Generator_ne_zero (r : Fin 12) (x : rootIntrinsicPerimeter r) :
    perimeterLocalH1Generator r x ≠ 0 := by
  intro h
  have := congrArg (perimeterLocalH1EquivInt r x) h
  simpa [perimeterLocalH1Generator_coordinate] using this

def perimeterPunctureHomeomorph (r : Fin 12) (x : rootIntrinsicPerimeter r) :
    ({(perimeterCircleHomeomorph r).symm x}ᶜ : Set Circle) ≃ₜ
      ({x}ᶜ : Set (rootIntrinsicPerimeter r)) := by
  let e := perimeterCircleHomeomorph r
  refine e.subtype (fun y => ?_)
  change y ≠ e.symm x ↔ e y ≠ x
  constructor
  · intro hy heq
    apply hy
    apply e.injective
    rw [e.apply_symm_apply x]
    exact heq
  · intro hey hy
    apply hey
    rw [hy, e.apply_symm_apply x]


theorem perimeterLocalH0_isZero (r : Fin 12) (x : rootIntrinsicPerimeter r) :
    IsZero (integralLocalHomology 0 x) := by
  let e := perimeterCircleHomeomorph r
  let t : Circle := e.symm x
  letI : PathConnectedSpace Circle :=
    unitSphere_pathConnected_of_finrank (E := ℂ) (by simp [Module.finrank])
  letI : PathConnectedSpace (rootIntrinsicPerimeter r) :=
    e.surjective.pathConnectedSpace e.continuous
  letI : ContractibleSpace ({t}ᶜ : Set Circle) := spherePuncture_contractible t
  let h := perimeterPunctureHomeomorph r x
  letI : PathConnectedSpace ({x}ᶜ : Set (rootIntrinsicPerimeter r)) :=
    h.surjective.pathConnectedSpace h.continuous
  letI : Subsingleton (integralLocalHomology 0 x) :=
    integralRelativeZero_subsingleton ({x}ᶜ : Set (rootIntrinsicPerimeter r))
  exact ModuleCat.isZero_of_subsingleton _

theorem perimeterLocalHomology_isZero_of_one_lt (r : Fin 12)
    (x : rootIntrinsicPerimeter r) (k : ℕ) (hk : 1 < k) :
    IsZero (integralLocalHomology k x) := by
  let e := perimeterCircleHomeomorph r
  let t : Circle := e.symm x
  let J := integralLocalHomologyHomeomorphIso k e t
  let C := integralLocalHomologyChartIso (Y := E1) k t
  have hdim : finrank ℝ E1 = 1 := by simp [E1, finrank_euclideanSpace]
  letI : Subsingleton (integralLocalHomology k (chartAt E1 t t)) :=
    integralLocalHomology_subsingleton_of_finrank_lt k (by omega) (chartAt E1 t t)
  letI : Subsingleton (integralLocalHomology k (e t)) :=
    ⟨fun a b => J.symm.toLinearEquiv.injective
      (C.toLinearEquiv.injective (Subsingleton.elim _ _))⟩
  have hz : IsZero (integralLocalHomology k (e t)) :=
    ModuleCat.isZero_of_subsingleton _
  have hx : e t = x := e.apply_symm_apply x
  simpa only [hx] using hz

end RauzyN4.PerimeterLocalHomology
