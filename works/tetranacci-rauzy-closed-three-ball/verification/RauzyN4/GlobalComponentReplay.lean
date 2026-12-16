import RauzyN4.FaithfulComponentRepresentation

/-! Replaying the actual component representation in an arbitrary group.

Every one-object representation factors through the explicit free product of
actual component vertex groups, up to the recorded pointwise connector gauge.
The gauge is the image of the very same normalized representative connector.
-/

noncomputable section
open CategoryTheory Set Function
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.GlobalComponentReplay

open FaithfulComponentRepresentation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

universe u v

variable {X : Type u} [TopologicalSpace X]
    {K : Type v} [Group K] (F : FundamentalGroupoid X ⥤ SingleObj K)

def vertexReplay (x : Skeleton X) : VertexGroup X x →* K where
  toFun p := F.map p.1
  map_one' := F.map_id x.1
  map_mul' p q := F.map_comp q.1 p.1

def replay : RepresentationGroup X →* K :=
  Monoid.CoprodI.lift (vertexReplay F)

theorem replay_skeleton_map {x y : Skeleton X} (p : x ⟶ y) :
    replay F ((skeletonRepresentation X).map p) = F.map p.1 := by
  have hxy := skeleton_eq_of_hom X x y p
  subst y
  change vertexReplay F x (p ≫ eqToHom _) = F.map p.1
  simp only [eqToHom_refl, Category.comp_id]
  rfl

def weight (x : FundamentalGroupoid X) : K :=
  F.map ((componentChoice X).normalizedHom x)

/-- The exact connector conjugation; no arbitrary ambient path is added. -/
theorem replay_map {x y : FundamentalGroupoid X} (p : x ⟶ y) :
    replay F ((representation X).map p) =
      (weight F y)⁻¹ * F.map p * weight F x := by
  change replay F ((skeletonRepresentation X).map
    ((representativeRetraction (componentChoice X)).map p)) = _
  rw [replay_skeleton_map]
  change F.map ((componentChoice X).normalizedHom x ≫ p ≫
    inv ((componentChoice X).normalizedHom y)) = _
  rw [F.map_comp, F.map_comp]
  simp only [Functor.map_inv, SingleObj.comp_as_mul, SingleObj.inv_as_inv,
    weight, mul_assoc]

end RauzyN4.GlobalComponentReplay
