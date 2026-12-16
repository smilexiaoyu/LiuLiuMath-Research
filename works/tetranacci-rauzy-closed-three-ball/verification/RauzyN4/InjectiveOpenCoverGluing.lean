import RauzyN4.OriginalExteriorCoreCertified
import DifferentialGeometry.Topology.VanKampen.AmalgamatedProduct

/-! Actual inclusion injectivity from a connected overlap.

Both overlap maps must be injective.  The conclusions use the literal
subspace inclusions, and no compact-core kernel is identified with a
separate local kernel.  This module requires a connected intersection;
it does not assert a theorem for a disconnected boundary.
-/

noncomputable section
open Set
open scoped ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.InjectiveOpenCoverGluing

set_option autoImplicit false
set_option Elab.async false

universe u

variable {X : Type u} [TopologicalSpace X]

theorem interToLeft_hom_eq_map
    (U V : Set X) (x : X) (hx : x ∈ U ∩ V) :
    (fundamentalGroupInterToLeft U V x hx).hom =
      FundamentalGroup.map (interToLeft U V) (overlapBasepoint U V x hx) := by
  ext g
  exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map _ _ _ rfl g)

theorem interToRight_hom_eq_map
    (U V : Set X) (x : X) (hx : x ∈ U ∩ V) :
    (fundamentalGroupInterToRight U V x hx).hom =
      FundamentalGroup.map (interToRight U V) (overlapBasepoint U V x hx) := by
  ext g
  exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map _ _ _ rfl g)

theorem leftToAmbient_hom_eq_map
    (U : Set X) (x : X) (hx : x ∈ U) :
    (fundamentalGroupLeftToAmbient U x hx).hom =
      FundamentalGroup.map (subsetToAmbient U) (leftBasepoint U x hx) := by
  ext g
  exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map _ _ _ rfl g)

theorem rightToAmbient_hom_eq_map
    (V : Set X) (x : X) (hx : x ∈ V) :
    (fundamentalGroupRightToAmbient V x hx).hom =
      FundamentalGroup.map (subsetToAmbient V) (rightBasepoint V x hx) := by
  ext g
  exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map _ _ _ rfl g)

theorem injective_left_at_overlap
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (x : X) (hx : x ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (hleft : Function.Injective
      (FundamentalGroup.map (interToLeft U V) (overlapBasepoint U V x hx)))
    (hright : Function.Injective
      (FundamentalGroup.map (interToRight U V) (overlapBasepoint U V x hx))) :
    Function.Injective
      (FundamentalGroup.map (subsetToAmbient U) (leftBasepoint U x hx.1)) := by
  have hφ : ∀ i, Function.Injective (fundamentalGroupAmalgamation U V x hx i) := by
    intro i
    cases i with
    | false =>
        change Function.Injective (fundamentalGroupInterToLeft U V x hx).hom
        rw [interToLeft_hom_eq_map]
        exact hleft
    | true =>
        change Function.Injective (fundamentalGroupInterToRight U V x hx).hom
        rw [interToRight_hom_eq_map]
        exact hright
  have hi : Function.Injective (fundamentalGroupAmalgamatedProductLeft U V x hx).hom :=
    Monoid.PushoutI.of_injective hφ false
  have h : Function.Injective
      ((fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x hx).toMonoidHom.comp
        (fundamentalGroupAmalgamatedProductLeft U V x hx).hom) :=
    (fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x hx).injective.comp hi
  rw [fundamentalGroupEquivAmalgamatedProduct_comp_left,
    leftToAmbient_hom_eq_map] at h
  exact h

theorem injective_right_at_overlap
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (x : X) (hx : x ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (hleft : Function.Injective
      (FundamentalGroup.map (interToLeft U V) (overlapBasepoint U V x hx)))
    (hright : Function.Injective
      (FundamentalGroup.map (interToRight U V) (overlapBasepoint U V x hx))) :
    Function.Injective
      (FundamentalGroup.map (subsetToAmbient V) (rightBasepoint V x hx.2)) := by
  have hφ : ∀ i, Function.Injective (fundamentalGroupAmalgamation U V x hx i) := by
    intro i
    cases i with
    | false =>
        change Function.Injective (fundamentalGroupInterToLeft U V x hx).hom
        rw [interToLeft_hom_eq_map]
        exact hleft
    | true =>
        change Function.Injective (fundamentalGroupInterToRight U V x hx).hom
        rw [interToRight_hom_eq_map]
        exact hright
  have hi : Function.Injective (fundamentalGroupAmalgamatedProductRight U V x hx).hom :=
    Monoid.PushoutI.of_injective hφ true
  have h : Function.Injective
      ((fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x hx).toMonoidHom.comp
        (fundamentalGroupAmalgamatedProductRight U V x hx).hom) :=
    (fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x hx).injective.comp hi
  rw [fundamentalGroupEquivAmalgamatedProduct_comp_right,
    rightToAmbient_hom_eq_map] at h
  exact h

/-- Transport injectivity along an actual path in the source. -/
theorem injective_map_at_path_target
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) {a b : A} (p : Path a b)
    (ha : Function.Injective (FundamentalGroup.map f a)) :
    Function.Injective (FundamentalGroup.map f b) := by
  intro g h hgh
  apply (fundamentalGroupChangeBasepoint p).injective
  apply ha
  rw [← fundamentalGroupChangeBasepoint_map, ← fundamentalGroupChangeBasepoint_map, hgh]

theorem injective_left
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (x : X) (hx : x ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (hleft : Function.Injective
      (FundamentalGroup.map (interToLeft U V) (overlapBasepoint U V x hx)))
    (hright : Function.Injective
      (FundamentalGroup.map (interToRight U V) (overlapBasepoint U V x hx)))
    (b : U) : Function.Injective (FundamentalGroup.map (subsetToAmbient U) b) :=
  injective_map_at_path_target (subsetToAmbient U)
    (PathConnectedSpace.somePath (leftBasepoint U x hx.1) b)
    (injective_left_at_overlap U V hU hV hcover x hx hleft hright)

theorem injective_right
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (x : X) (hx : x ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (hleft : Function.Injective
      (FundamentalGroup.map (interToLeft U V) (overlapBasepoint U V x hx)))
    (hright : Function.Injective
      (FundamentalGroup.map (interToRight U V) (overlapBasepoint U V x hx)))
    (b : V) : Function.Injective (FundamentalGroup.map (subsetToAmbient V) b) :=
  injective_map_at_path_target (subsetToAmbient V)
    (PathConnectedSpace.somePath (rightBasepoint V x hx.2) b)
    (injective_right_at_overlap U V hU hV hcover x hx hleft hright)

end RauzyN4.InjectiveOpenCoverGluing
