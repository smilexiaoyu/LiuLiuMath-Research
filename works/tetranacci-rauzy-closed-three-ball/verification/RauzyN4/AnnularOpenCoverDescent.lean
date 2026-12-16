import RauzyN4.AnnularVanKampen
import RauzyN4.AnnularAmalgamEdgeMap

/-!
An actual continuous map of two actual open covers induces the actual
amalgam diagram.  When its whole-space and overlap maps induce
isomorphisms of fundamental groups, and the target overlap inclusions
are injective, both maps of the pieces induce isomorphisms.

This pays the separating-cut algebra and van Kampen naturality without
assuming the desired cut-piece isomorphisms.  The geometric collar
which produces an open cover is a separate construction.
-/

noncomputable section
open Set Classical CategoryTheory
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularVanKampen

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction and codomain restriction of the actual continuous map. -/
def restrictMap (f : C(X, Y)) (U : Set X) (V : Set Y) (h : MapsTo f U V) : C(U, V) :=
  ⟨fun x => ⟨f x, h x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk (fun x => h x.property)⟩

private theorem mapOfEq_rfl (f : C(X, Y)) (x : X) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  apply MonoidHom.ext
  intro p
  exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map f x (f x) rfl p)

variable (f : C(X, Y)) (U V : Set X) (U' V' : Set Y)
  (hfU : MapsTo f U U') (hfV : MapsTo f V V')
  (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)

abbrev imageBasepoint_mem : f x₀ ∈ U' ∩ V' := ⟨hfU hx₀.1, hfV hx₀.2⟩

def overlapMap :
    FundamentalGroup ↥(U ∩ V) (overlapBasepoint U V x₀ hx₀) →*
      FundamentalGroup ↥(U' ∩ V')
        (overlapBasepoint U' V' (f x₀) (imageBasepoint_mem f U V U' V' hfU hfV x₀ hx₀)) :=
  FundamentalGroup.map
    (restrictMap f (U ∩ V) (U' ∩ V') (fun _ hx => ⟨hfU hx.1, hfV hx.2⟩))
    (overlapBasepoint U V x₀ hx₀)

def pieceMap : ∀ i,
    fundamentalGroupFactor U V x₀ hx₀ i →*
      fundamentalGroupFactor U' V' (f x₀)
        (imageBasepoint_mem f U V U' V' hfU hfV x₀ hx₀) i
  | false => FundamentalGroup.map (restrictMap f U U' hfU) (leftBasepoint U x₀ hx₀.1)
  | true => FundamentalGroup.map (restrictMap f V V' hfV) (rightBasepoint V x₀ hx₀.2)

/-- The overlap square is proved from the literal restrictions of
the actual continuous map. -/
theorem pieceMap_overlap_naturality (i : Bool) :
    (pieceMap f U V U' V' hfU hfV x₀ hx₀ i).comp
        (fundamentalGroupAmalgamation U V x₀ hx₀ i) =
      (fundamentalGroupAmalgamation U' V' (f x₀)
        (imageBasepoint_mem f U V U' V' hfU hfV x₀ hx₀) i).comp
          (overlapMap f U V U' V' hfU hfV x₀ hx₀) := by
  cases i with
  | false =>
      apply MonoidHom.ext
      intro p
      simp only [pieceMap, overlapMap, fundamentalGroupAmalgamation,
        fundamentalGroupInterToLeft, GrpCat.hom_ofHom,
        mapOfEq_rfl, MonoidHom.comp_apply]
      change Path.Homotopic.Quotient.map
          (Path.Homotopic.Quotient.map p (interToLeft U V)) (restrictMap f U U' hfU) =
        Path.Homotopic.Quotient.map
          (Path.Homotopic.Quotient.map p (restrictMap f (U ∩ V) (U' ∩ V')
            (fun _ hx => ⟨hfU hx.1, hfV hx.2⟩))) (interToLeft U' V')
      rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
      rfl
  | true =>
      apply MonoidHom.ext
      intro p
      simp only [pieceMap, overlapMap, fundamentalGroupAmalgamation,
        fundamentalGroupInterToRight, GrpCat.hom_ofHom,
        mapOfEq_rfl, MonoidHom.comp_apply]
      change Path.Homotopic.Quotient.map
          (Path.Homotopic.Quotient.map p (interToRight U V)) (restrictMap f V V' hfV) =
        Path.Homotopic.Quotient.map
          (Path.Homotopic.Quotient.map p (restrictMap f (U ∩ V) (U' ∩ V')
            (fun _ hx => ⟨hfU hx.1, hfV hx.2⟩))) (interToRight U' V')
      rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
      rfl

theorem pieceMap_ambient_naturality (i : Bool) :
    (fundamentalGroupFactorToAmbient U' V' (f x₀)
      (imageBasepoint_mem f U V U' V' hfU hfV x₀ hx₀) i).comp
        (pieceMap f U V U' V' hfU hfV x₀ hx₀ i) =
      (FundamentalGroup.map f x₀).comp
        (fundamentalGroupFactorToAmbient U V x₀ hx₀ i) := by
  cases i with
  | false =>
      apply MonoidHom.ext
      intro p
      simp only [pieceMap, fundamentalGroupFactorToAmbient,
        fundamentalGroupLeftToAmbient, GrpCat.hom_ofHom,
        mapOfEq_rfl, MonoidHom.comp_apply]
      change Path.Homotopic.Quotient.map
          (Path.Homotopic.Quotient.map p (restrictMap f U U' hfU)) (subsetToAmbient U') =
        Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map p (subsetToAmbient U)) f
      rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
      rfl
  | true =>
      apply MonoidHom.ext
      intro p
      simp only [pieceMap, fundamentalGroupFactorToAmbient,
        fundamentalGroupRightToAmbient, GrpCat.hom_ofHom,
        mapOfEq_rfl, MonoidHom.comp_apply]
      change Path.Homotopic.Quotient.map
          (Path.Homotopic.Quotient.map p (restrictMap f V V' hfV)) (subsetToAmbient V') =
        Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map p (subsetToAmbient V)) f
      rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
      rfl

/-- The actual comparison of the actual two amalgams. -/
def inducedCoverMap :
    fundamentalGroupAmalgamatedProduct U V x₀ hx₀ →*
      fundamentalGroupAmalgamatedProduct U' V' (f x₀)
        (imageBasepoint_mem f U V U' V' hfU hfV x₀ hx₀) :=
  AnnularAmalgamDescent.inducedMapAlongEdges
    (fundamentalGroupAmalgamation U' V' (f x₀)
      (imageBasepoint_mem f U V U' V' hfU hfV x₀ hx₀))
    (fundamentalGroupAmalgamation U V x₀ hx₀)
    (overlapMap f U V U' V' hfU hfV x₀ hx₀)
    (pieceMap f U V U' V' hfU hfV x₀ hx₀)
    (pieceMap_overlap_naturality f U V U' V' hfU hfV x₀ hx₀)

/-- Naturality with the actual whole-space map is established on
the actual generators of the source pushout. -/
theorem inducedCoverMap_ambient_naturality :
    (amalgamatedProductToFundamentalGroup U' V' (f x₀)
      (imageBasepoint_mem f U V U' V' hfU hfV x₀ hx₀)).hom.comp
        (inducedCoverMap f U V U' V' hfU hfV x₀ hx₀) =
      (FundamentalGroup.map f x₀).comp
        (amalgamatedProductToFundamentalGroup U V x₀ hx₀).hom := by
  apply Monoid.PushoutI.hom_ext_nonempty
  intro i
  apply MonoidHom.ext
  intro p
  simp only [MonoidHom.comp_apply, inducedCoverMap,
    AnnularAmalgamDescent.inducedMapAlongEdges_of,
    amalgamatedProductToFundamentalGroup, GrpCat.hom_ofHom,
    Monoid.PushoutI.lift_of]
  exact DFunLike.congr_fun (pieceMap_ambient_naturality f U V U' V' hfU hfV x₀ hx₀ i) p

/-- A genuine continuous map of connected open covers which is a
fundamental-group isomorphism on the whole space and on the overlap
is a fundamental-group isomorphism on both pieces, provided the
target overlap inclusions are injective. -/
theorem bijective_piece_maps_of_actual_open_covers
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hcover' : U' ∪ V' = univ)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace ↥(U ∩ V)]
    [PathConnectedSpace U'] [PathConnectedSpace V'] [PathConnectedSpace ↥(U' ∩ V')]
    (hleft : Function.Injective
      (fundamentalGroupInterToLeft U' V' (f x₀)
        (imageBasepoint_mem f U V U' V' hfU hfV x₀ hx₀)).hom)
    (hright : Function.Injective
      (fundamentalGroupInterToRight U' V' (f x₀)
        (imageBasepoint_mem f U V U' V' hfU hfV x₀ hx₀)).hom)
    (hoverlap : Function.Bijective (overlapMap f U V U' V' hfU hfV x₀ hx₀))
    (hwhole : Function.Bijective (FundamentalGroup.map f x₀)) :
    ∀ i, Function.Bijective (pieceMap f U V U' V' hfU hfV x₀ hx₀ i) := by
  let eX := fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x₀ hx₀
  let eY := fundamentalGroupEquivAmalgamatedProduct U' V' hU' hV' hcover' (f x₀)
    (imageBasepoint_mem f U V U' V' hfU hfV x₀ hx₀)
  let L := inducedCoverMap f U V U' V' hfU hfV x₀ hx₀
  have hnat : ∀ a, eY (L a) = FundamentalGroup.map f x₀ (eX a) := by
    intro a
    exact DFunLike.congr_fun
      (inducedCoverMap_ambient_naturality f U V U' V' hfU hfV x₀ hx₀) a
  have hL : Function.Bijective L := by
    constructor
    · intro a b hab
      apply eX.injective
      apply hwhole.1
      rw [← hnat a, ← hnat b, hab]
    · intro b
      obtain ⟨y, hy⟩ := hwhole.2 (eY b)
      obtain ⟨a, ha⟩ := eX.surjective y
      refine ⟨a, eY.injective ?_⟩
      rw [hnat, ha, hy]
  exact AnnularAmalgamDescent.bijective_factors_of_bijective_edge_and_pushout_maps
    (fundamentalGroupAmalgamation U' V' (f x₀)
      (imageBasepoint_mem f U V U' V' hfU hfV x₀ hx₀))
    (fundamentalGroupAmalgamation U V x₀ hx₀)
    (overlapMap f U V U' V' hfU hfV x₀ hx₀)
    (pieceMap f U V U' V' hfU hfV x₀ hx₀)
    (pieceMap_overlap_naturality f U V U' V' hfU hfV x₀ hx₀)
    (fun i => by cases i; exact hleft; exact hright) hoverlap hL

end RauzyN4.AnnularVanKampen
