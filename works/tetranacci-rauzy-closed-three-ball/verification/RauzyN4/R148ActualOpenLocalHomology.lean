import RauzyN4.R148ActualBoundaryLocalHomologyProfile
import RauzyN4.R148QZRelativeCapHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalHomology

/-! Actual open-subspace local homology, with the inclusion map retained.
The coefficient bridge and open excision give the isomorphism in every
integer degree. The same global class determines the local generator,
compatibly with nested open subspaces. No chart or dimension is assumed. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148ActualOpenLocalHomology
open R148QZRelativeCapHomology R148ActualBoundaryLocalH2
open R148ActualBoundaryLocalH2Closed R148ActualBoundaryLocalHomologyProfile
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

abbrev OpenLocalHomology (U : Set BoundarySpace) (p : U) (n : ℕ) : ModuleCat ℤ :=
  IntegerHomology.relativeHomology (TopCat.of U) ({p}ᶜ : Set U) n

/-- The genuine map of singleton-complement pairs. -/
def openLocalInclusion (U : Set BoundarySpace) (p : U) (n : ℕ) :
    OpenLocalHomology U p n ⟶ BoundaryLocalHomology p.val n :=
  IntegerHomology.relativeHomologyMap (TopCat.ofHom (singularSubspaceInclusion U))
    (neighborhoodPointComplement_mapsTo p.val U p.property) n

/-- The two coefficient changes surround actual open-neighborhood excision. -/
def actualOpenLocalHomologyIso (U : Set BoundarySpace) (hU : IsOpen U)
    (p : U) (n : ℕ) :
    OpenLocalHomology U p n ≅ BoundaryLocalHomology p.val n :=
  (vendorIntegerRelativeHomologyIso ({p}ᶜ : Set U) n).symm ≪≫
    integralLocalHomologyNeighborhoodIso n p.val U hU p.property ≪≫
    vendorIntegerRelativeHomologyIso ({p.val}ᶜ : Set BoundarySpace) n

/-- Not merely an abstract isomorphism: its forward arrow is inclusion. -/
@[simp] theorem actualOpenLocalHomologyIso_hom (U : Set BoundarySpace) (hU : IsOpen U)
    (p : U) (n : ℕ) :
    (actualOpenLocalHomologyIso U hU p n).hom = openLocalInclusion U p n := by
  change (vendorIntegerRelativeHomologyIso ({p}ᶜ : Set U) n).inv ≫
    (HomologicalComplex.homologyMap
      (integralRelativeChainMap (singularSubspaceInclusion U)
        (neighborhoodPointComplement_mapsTo p.val U p.property)) n ≫
      (vendorIntegerRelativeHomologyIso ({p.val}ᶜ : Set BoundarySpace) n).hom) = _
  rw [vendorIntegerRelativeHomologyIso_natural]
  simp [openLocalInclusion]

theorem openLocalInclusion_isIso (U : Set BoundarySpace) (hU : IsOpen U)
    (p : U) (n : ℕ) : IsIso (openLocalInclusion U p n) := by
  rw [← actualOpenLocalHomologyIso_hom U hU p n]
  infer_instance

def actualOpenLocalH2Equiv (U : Set BoundarySpace) (hU : IsOpen U) (p : U) :
    OpenLocalHomology U p 2 ≃ₗ[ℤ] ℤ :=
  (actualOpenLocalHomologyIso U hU p 2).toLinearEquiv.trans
    (actualBoundaryLocalH2Equiv p.val)

theorem actualOpenLocalHomology_isZero (U : Set BoundarySpace) (hU : IsOpen U)
    (p : U) (n : ℕ) (hn : n ≠ 2) : IsZero (OpenLocalHomology U p n) :=
  (actualBoundaryLocalHomology_isZero_of_ne_two p.val n hn).of_iso
    (actualOpenLocalHomologyIso U hU p n)

/-- Defined from the same global boundary class, not from a fresh generator choice. -/
def actualOpenLocalGenerator (U : Set BoundarySpace) (hU : IsOpen U) (p : U) :
    OpenLocalHomology U p 2 :=
  (actualOpenLocalHomologyIso U hU p 2).inv (boundaryLocalH2Class p.val)

@[simp] theorem actualOpenLocalGenerator_inclusion (U : Set BoundarySpace)
    (hU : IsOpen U) (p : U) :
    openLocalInclusion U p 2 (actualOpenLocalGenerator U hU p) = boundaryLocalH2Class p.val := by
  rw [← actualOpenLocalHomologyIso_hom U hU p 2]
  exact Iso.inv_hom_id_apply _ _

@[simp] theorem actualOpenLocalH2Equiv_generator (U : Set BoundarySpace)
    (hU : IsOpen U) (p : U) :
    actualOpenLocalH2Equiv U hU p (actualOpenLocalGenerator U hU p) = 1 := by
  change actualBoundaryLocalH2Equiv p.val
    ((actualOpenLocalHomologyIso U hU p 2).hom
      ((actualOpenLocalHomologyIso U hU p 2).inv (boundaryLocalH2Class p.val))) = 1
  rw [Iso.inv_hom_id_apply, actualBoundaryLocalH2Equiv_class]

theorem actualOpenLocalGenerator_ne_zero (U : Set BoundarySpace) (hU : IsOpen U) (p : U) :
    actualOpenLocalGenerator U hU p ≠ 0 := by
  intro he
  have hh := actualOpenLocalH2Equiv_generator U hU p
  rw [he, map_zero] at hh
  exact zero_ne_one hh

/-- The next inclusion is again a map of actual pairs; no chosen transition. -/
def openLocalTransition {U V : Set BoundarySpace} (hUV : U ⊆ V) (p : U) (n : ℕ) :
    OpenLocalHomology U p n ⟶ OpenLocalHomology V (⟨p.val,hUV p.property⟩ : V) n :=
  IntegerHomology.relativeHomologyMap (TopCat.ofHom (ContinuousMap.inclusion hUV))
    (by
      intro x hx he
      have hv : (ContinuousMap.inclusion hUV x : V) = ⟨p.val,hUV p.property⟩ :=
        Set.mem_singleton_iff.mp he
      have heval : x.val = p.val := congrArg (fun y : V => y.val) hv
      exact hx (Subtype.ext heval)) n

@[reassoc] theorem openLocalTransition_inclusion {U V : Set BoundarySpace}
    (hUV : U ⊆ V) (p : U) (n : ℕ) :
    openLocalTransition hUV p n ≫ openLocalInclusion V ⟨p.val,hUV p.property⟩ n =
      openLocalInclusion U p n := by
  unfold openLocalTransition openLocalInclusion
  rw [← IntegerHomology.relativeHomologyMap_comp]
  rfl

/-- Nested open neighborhoods transport exactly the same global generator. -/
theorem actualOpenLocalGenerator_natural {U V : Set BoundarySpace}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (p : U) :
    openLocalTransition hUV p 2 (actualOpenLocalGenerator U hU p) =
      actualOpenLocalGenerator V hV ⟨p.val,hUV p.property⟩ := by
  apply (actualOpenLocalHomologyIso V hV ⟨p.val,hUV p.property⟩ 2).toLinearEquiv.injective
  change (actualOpenLocalHomologyIso V hV ⟨p.val,hUV p.property⟩ 2).hom _ =
    (actualOpenLocalHomologyIso V hV ⟨p.val,hUV p.property⟩ 2).hom _
  rw [actualOpenLocalHomologyIso_hom, actualOpenLocalGenerator_inclusion]
  have hh := ConcreteCategory.congr_hom (openLocalTransition_inclusion hUV p 2)
    (actualOpenLocalGenerator U hU p)
  exact hh.trans (actualOpenLocalGenerator_inclusion U hU p)

/-- Recognition input only: no planar chart is present in this statement. -/
theorem actualOpenIntegralLocalHomologyProfile (U : Set BoundarySpace) (hU : IsOpen U)
    (p : U) : Nonempty (OpenLocalHomology U p 2 ≃ₗ[ℤ] ℤ) ∧
      ∀ n : ℕ, n ≠ 2 → IsZero (OpenLocalHomology U p n) :=
  ⟨⟨actualOpenLocalH2Equiv U hU p⟩, actualOpenLocalHomology_isZero U hU p⟩

end RauzyN4.R148ActualOpenLocalHomology
