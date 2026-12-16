import RauzyN4.AnnularTopologicalHNN
import RauzyN4.AnnularOpenCoverDescent

/-!
Naturality for actual maps of covers with two intersection components.
The target component basepoints and both target bridge paths are the
literal images of the source ones.  Every induced piece and edge map
is therefore a restriction of the same actual continuous map.
-/

noncomputable section
open Set Topology Classical CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularTwoComponentCover
namespace CoverMap

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (D : Data X) (E : Data Y) (f : C(X, Y))
  (hfU : MapsTo f D.U E.U) (hfV : MapsTo f D.V E.V)
  (hfC : ∀ i, MapsTo f (D.component i) (E.component i))

/-- The target uses its original actual open sets, with the actual
images of the two source component basepoints. -/
def targetData : Data Y where
  U := E.U
  V := E.V
  component := E.component
  openU := E.openU
  openV := E.openV
  openComponent := E.openComponent
  cover := E.cover
  overlap := E.overlap
  disjoint := E.disjoint
  connectedU := E.connectedU
  connectedV := E.connectedV
  connectedComponent := E.connectedComponent
  point i := ⟨f (D.point i), hfC i (D.point i).property⟩

def leftRestriction : C(D.U, E.U) := AnnularVanKampen.restrictMap f D.U E.U hfU

def rightRestriction : C(D.V, E.V) := AnnularVanKampen.restrictMap f D.V E.V hfV

def componentRestriction (i : Bool) : C(D.component i, E.component i) :=
  AnnularVanKampen.restrictMap f (D.component i) (E.component i) (hfC i)

def leftMap : FundamentalGroup D.U (D.pointU false) →*
    FundamentalGroup (targetData D E f hfC).U ((targetData D E f hfC).pointU false) :=
  FundamentalGroup.map (leftRestriction D E f hfU) (D.pointU false)

def rightMap : FundamentalGroup D.V (D.pointV false) →*
    FundamentalGroup (targetData D E f hfC).V ((targetData D E f hfC).pointV false) :=
  FundamentalGroup.map (rightRestriction D E f hfV) (D.pointV false)

def componentMap (i : Bool) :
    FundamentalGroup (D.component i) (D.point i) →*
      FundamentalGroup ((targetData D E f hfC).component i)
        ((targetData D E f hfC).point i) :=
  FundamentalGroup.map (componentRestriction D E f hfC i) (D.point i)

def wholeMap : FundamentalGroup X (D.point false : X) →*
    FundamentalGroup Y ((targetData D E f hfC).point false : Y) :=
  FundamentalGroup.map f (D.point false : X)

variable (pU : Path (D.pointU false) (D.pointU true))
  (pV : Path (D.pointV false) (D.pointV true))

/-- Both target bridge paths are actual mapped paths. -/
def leftPath : Path ((targetData D E f hfC).pointU false)
    ((targetData D E f hfC).pointU true) :=
  pU.map (leftRestriction D E f hfU).continuous

def rightPath : Path ((targetData D E f hfC).pointV false)
    ((targetData D E f hfC).pointV true) :=
  pV.map (rightRestriction D E f hfV).continuous

theorem leftSpoke_naturality (i : Bool) :
    (FundamentalGroupoid.map (leftRestriction D E f hfU)).map (D.leftSpoke pU i) =
      (targetData D E f hfC).leftSpoke (leftPath D E f hfU hfC pU) i := by
  cases i <;> rfl

theorem rightSpoke_naturality (i : Bool) :
    (FundamentalGroupoid.map (rightRestriction D E f hfV)).map (D.rightSpoke pV i) =
      (targetData D E f hfC).rightSpoke (rightPath D E f hfV hfC pV) i := by
  cases i <;> rfl

theorem component_left_naturality (i : Bool)
    {x y : FundamentalGroupoid (D.component i)} (p : x ⟶ y) :
    (FundamentalGroupoid.map (leftRestriction D E f hfU)).map
      ((FundamentalGroupoid.map (D.componentToU i)).map p) =
    (FundamentalGroupoid.map ((targetData D E f hfC).componentToU i)).map
      ((FundamentalGroupoid.map (componentRestriction D E f hfC i)).map p) := by
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p (D.componentToU i)) (leftRestriction D E f hfU) =
    Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p (componentRestriction D E f hfC i))
      ((targetData D E f hfC).componentToU i)
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  rfl

theorem component_right_naturality (i : Bool)
    {x y : FundamentalGroupoid (D.component i)} (p : x ⟶ y) :
    (FundamentalGroupoid.map (rightRestriction D E f hfV)).map
      ((FundamentalGroupoid.map (D.componentToV i)).map p) =
    (FundamentalGroupoid.map ((targetData D E f hfC).componentToV i)).map
      ((FundamentalGroupoid.map (componentRestriction D E f hfC i)).map p) := by
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p (D.componentToV i)) (rightRestriction D E f hfV) =
    Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p (componentRestriction D E f hfC i))
      ((targetData D E f hfC).componentToV i)
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  rfl

/-- The square on each actual left edge commutes, including its actual
basepoint conjugation. -/
theorem left_edge_naturality (i : Bool) :
    (leftMap D E f hfU hfC).comp (D.leftEdgeMap pU i) =
      ((targetData D E f hfC).leftEdgeMap (leftPath D E f hfU hfC pU) i).comp
        (componentMap D E f hfC i) := by
  apply MonoidHom.ext
  intro g
  change (FundamentalGroupoid.map (leftRestriction D E f hfU)).map
    (D.leftSpoke pU i ≫ (FundamentalGroupoid.map (D.componentToU i)).map g ≫
      Groupoid.inv (D.leftSpoke pU i)) =
    (targetData D E f hfC).leftSpoke (leftPath D E f hfU hfC pU) i ≫
      (FundamentalGroupoid.map ((targetData D E f hfC).componentToU i)).map
        ((FundamentalGroupoid.map (componentRestriction D E f hfC i)).map g) ≫
      Groupoid.inv ((targetData D E f hfC).leftSpoke (leftPath D E f hfU hfC pU) i)
  simp only [Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv,
    leftSpoke_naturality D E f hfU hfC pU i,
    component_left_naturality D E f hfU hfC i g]

theorem right_edge_naturality (i : Bool) :
    (rightMap D E f hfV hfC).comp (D.rightEdgeMap pV i) =
      ((targetData D E f hfC).rightEdgeMap (rightPath D E f hfV hfC pV) i).comp
        (componentMap D E f hfC i) := by
  apply MonoidHom.ext
  intro g
  change (FundamentalGroupoid.map (rightRestriction D E f hfV)).map
    (D.rightSpoke pV i ≫ (FundamentalGroupoid.map (D.componentToV i)).map g ≫
      Groupoid.inv (D.rightSpoke pV i)) =
    (targetData D E f hfC).rightSpoke (rightPath D E f hfV hfC pV) i ≫
      (FundamentalGroupoid.map ((targetData D E f hfC).componentToV i)).map
        ((FundamentalGroupoid.map (componentRestriction D E f hfC i)).map g) ≫
      Groupoid.inv ((targetData D E f hfC).rightSpoke (rightPath D E f hfV hfC pV) i)
  simp only [Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv,
    rightSpoke_naturality D E f hfV hfC pV i,
    component_right_naturality D E f hfV hfC i g]

theorem left_ambient_naturality :
    (targetData D E f hfC).ambientLeftMap.comp (leftMap D E f hfU hfC) =
      (wholeMap D E f hfC).comp D.ambientLeftMap := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p (leftRestriction D E f hfU))
      (subsetToAmbient E.U) =
    Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map p (subsetToAmbient D.U)) f
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  rfl

theorem right_ambient_naturality :
    (targetData D E f hfC).ambientRightMap.comp (rightMap D E f hfV hfC) =
      (wholeMap D E f hfC).comp D.ambientRightMap := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p (rightRestriction D E f hfV))
      (subsetToAmbient E.V) =
    Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map p (subsetToAmbient D.V)) f
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  rfl

theorem leftBridge_naturality :
    (FundamentalGroupoid.map f).map (D.leftBridge pU) =
      (targetData D E f hfC).leftBridge (leftPath D E f hfU hfC pU) := by
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk pU) (subsetToAmbient D.U)) f =
    Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk pU)
        (leftRestriction D E f hfU)) (subsetToAmbient E.U)
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  rfl

theorem rightBridge_naturality :
    (FundamentalGroupoid.map f).map (D.rightBridge pV) =
      (targetData D E f hfC).rightBridge (rightPath D E f hfV hfC pV) := by
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk pV) (subsetToAmbient D.V)) f =
    Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk pV)
        (rightRestriction D E f hfV)) (subsetToAmbient E.V)
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  rfl

/-- The actual stable generator maps to the actual target stable
generator, because both target bridge paths were produced by mapping. -/
theorem stable_naturality :
    wholeMap D E f hfC (D.stableClass pU pV) =
      (targetData D E f hfC).stableClass (leftPath D E f hfU hfC pU)
        (rightPath D E f hfV hfC pV) := by
  change (FundamentalGroupoid.map f).map
      (D.rightBridge pV ≫ Groupoid.inv (D.leftBridge pU)) =
    (targetData D E f hfC).rightBridge (rightPath D E f hfV hfC pV) ≫
      Groupoid.inv ((targetData D E f hfC).leftBridge (leftPath D E f hfU hfC pU))
  simp only [Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv,
    leftBridge_naturality D E f hfU hfC pU,
    rightBridge_naturality D E f hfV hfC pV]

end CoverMap
end RauzyN4.AnnularTwoComponentCover
