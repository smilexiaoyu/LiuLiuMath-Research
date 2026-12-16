import RauzyN4.AnnularTwoComponentUniqueness

/-!
Actual edge conditions for the two-component HNN construction.
Injectivity of the component in the whole space already implies
injectivity of its conjugated map into the cut-side piece.  Actual
component-to-collar bijectivity likewise pays the conjugated right edge
condition.  No cut-side inclusion injectivity is assumed.
-/

noncomputable section
open Set Topology Classical CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularTwoComponentCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v

/-- Conjugation along an actual groupoid arrow is bijective. -/
theorem conjugationHom_bijective {C : Type u} [Groupoid C]
    {a b : C} (p : a ⟶ b) : Function.Bijective (conjugationHom p) := by
  constructor
  · intro g h hgh
    have hc := congrArg (fun k : End a => Groupoid.inv p ≫ k ≫ p) hgh
    simpa [conjugationHom, Category.assoc] using hc
  · intro g
    refine ⟨Groupoid.inv p ≫ g ≫ p, ?_⟩
    simp [conjugationHom, Category.assoc]

namespace Data

variable {X : Type v} [TopologicalSpace X] (D : Data X)
  (pU : Path (D.pointU false) (D.pointU true))
  (pV : Path (D.pointV false) (D.pointV true))

def ambientLeftSpoke (i : Bool) :
    FundamentalGroupoid.mk (D.point false : X) ⟶
      FundamentalGroupoid.mk (D.point i : X) :=
  (FundamentalGroupoid.map (subsetToAmbient D.U)).map
    (X := FundamentalGroupoid.mk (D.pointU false))
    (Y := FundamentalGroupoid.mk (D.pointU i))
    (D.leftSpoke pU i :
      FundamentalGroupoid.mk (D.pointU false) ⟶ FundamentalGroupoid.mk (D.pointU i))

theorem componentToU_ambient (i : Bool)
    {x y : FundamentalGroupoid (D.component i)} (p : x ⟶ y) :
    (FundamentalGroupoid.map (subsetToAmbient D.U)).map
      ((FundamentalGroupoid.map (D.componentToU i)).map p) =
      (FundamentalGroupoid.map (subsetToAmbient (D.component i))).map p := by
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p (D.componentToU i)) (subsetToAmbient D.U) =
    Path.Homotopic.Quotient.map p (subsetToAmbient (D.component i))
  rw [← Path.Homotopic.Quotient.map_comp]
  rfl

/-- The actual left edge followed by ambient inclusion is the actual
component inclusion, conjugated by the actual left bridge. -/
theorem left_edge_ambient (i : Bool) :
    D.ambientLeftMap.comp (D.leftEdgeMap pU i) =
      (conjugationHom (D.ambientLeftSpoke pU i)).comp
        (FundamentalGroup.map (subsetToAmbient (D.component i)) (D.point i)) := by
  apply MonoidHom.ext
  intro g
  change (FundamentalGroupoid.map (subsetToAmbient D.U)).map
    (X := FundamentalGroupoid.mk (D.pointU false))
    (Y := FundamentalGroupoid.mk (D.pointU false))
    (D.leftSpoke pU i ≫ (FundamentalGroupoid.map (D.componentToU i)).map g ≫
      Groupoid.inv (D.leftSpoke pU i)) =
    D.ambientLeftSpoke pU i ≫
      (FundamentalGroupoid.map (subsetToAmbient (D.component i))).map g ≫
      Groupoid.inv (D.ambientLeftSpoke pU i)
  simp only [Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv,
    componentToU_ambient, ambientLeftSpoke]

/-- Whole-space essentiality in the strong injective sense supplies
the needed cut-side edge injection internally. -/
theorem left_edge_injective_of_component_inclusion (i : Bool)
    (hi : Function.Injective
      (FundamentalGroup.map (subsetToAmbient (D.component i)) (D.point i))) :
    Function.Injective (D.leftEdgeMap pU i) := by
  have hc := (conjugationHom_bijective (D.ambientLeftSpoke pU i)).1.comp hi
  intro a b hab
  apply hc
  change ((conjugationHom (D.ambientLeftSpoke pU i)).comp
    (FundamentalGroup.map (subsetToAmbient (D.component i)) (D.point i))) a =
    ((conjugationHom (D.ambientLeftSpoke pU i)).comp
    (FundamentalGroup.map (subsetToAmbient (D.component i)) (D.point i))) b
  rw [← D.left_edge_ambient pU i]
  exact congrArg D.ambientLeftMap hab

/-- A genuine collar component equivalence gives the right edge
bijection even at the common HNN basepoint. -/
theorem right_edge_bijective_of_component_inclusion (i : Bool)
    (hi : Function.Bijective (FundamentalGroup.map (D.componentToV i) (D.point i))) :
    Function.Bijective (D.rightEdgeMap pV i) :=
  (conjugationHom_bijective (C := FundamentalGroupoid D.V)
    (a := FundamentalGroupoid.mk (D.pointV false))
    (b := FundamentalGroupoid.mk (D.pointV i))
    (D.rightSpoke pV i)).comp hi

end Data
end RauzyN4.AnnularTwoComponentCover
