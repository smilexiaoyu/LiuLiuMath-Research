import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import DifferentialGeometry.Topology.VanKampen.FullGroupoid

/-! Pointwise fundamental-group injectivity and faithful groupoid maps.

No connectedness assumption is used here.  This module records the precise
bridge needed to apply a groupoid gluing theorem to all actual components.
The local-detector lemma is a sufficient-condition bridge only: existence
of a compatible detector is not asserted by that lemma.
-/

noncomputable section
open CategoryTheory Set
open scoped ContinuousMap
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.FaithfulFundamentalGroupoid

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

universe u v w t

/-- On groupoids, injectivity on every endomorphism group detects
injectivity on every hom set.  Components need not be connected to each
other and no representative basepoint is discarded. -/
theorem hom_injective_of_end_injective
    {C : Type u} [Groupoid.{v} C] {D : Type w} [Groupoid.{t} D]
    (F : C ⥤ D) (h : ∀ x : C, Function.Injective (F.mapEnd x))
    (x y : C) : Function.Injective (F.map (X := x) (Y := y)) := by
  intro p q hpq
  have hloop : F.map (p ≫ inv q) = F.map (𝟙 x) := by
    simp [hpq]
  have hzero : p ≫ inv q = 𝟙 x := h x hloop
  have hcancel := congrArg (fun a : x ⟶ x => a ≫ q) hzero
  simpa [Category.assoc] using hcancel

theorem faithful_of_end_injective
    {C : Type u} [Groupoid.{v} C] {D : Type w} [Groupoid.{t} D]
    (F : C ⥤ D) (h : ∀ x : C, Function.Injective (F.mapEnd x)) :
    F.Faithful where
  map_injective := fun {x y} {p q} hpq =>
    hom_injective_of_end_injective F h x y hpq

/-- All original based inclusion maps inject if and only if the actual
fundamental-groupoid functor is faithful. -/
theorem faithful_map_iff
    {A : Type u} [TopologicalSpace A] {B : Type v} [TopologicalSpace B]
    (f : C(A, B)) :
    (FundamentalGroupoid.map f).Faithful ↔
      ∀ a : A, Function.Injective (FundamentalGroup.map f a) := by
  constructor
  · intro hf a
    letI : (FundamentalGroupoid.map f).Faithful := hf
    exact (FundamentalGroupoid.map f).map_injective
  · intro hf
    apply faithful_of_end_injective
    intro a
    exact hf a.as

/-- A compatible local detector whose left functor is faithful detects the
literal left inclusion into the ambient open cover, without connectedness
of either side or of the overlap.  The detector remains an explicit input;
this theorem does not claim to construct one from faithful overlap maps. -/
theorem left_faithful_of_local_detector
    {X : Type u} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    {G : Type w} [Groupoid G] (F : LocalFunctorData U V G)
    (hF : F.left.Faithful) :
    (FundamentalGroupoid.map (subsetToAmbient U)).Faithful := by
  letI : F.left.Faithful := hF
  constructor
  intro x y p q hpq
  have hL := congrArg (fun r => (F.extension hU hV hcover).map r) hpq
  have hp := Functor.hcongr_hom (F.extension_comp_left hU hV hcover) p
  have hq := Functor.hcongr_hom (F.extension_comp_left hU hV hcover) q
  exact F.left.map_injective (eq_of_heq (hp.symm.trans ((heq_of_eq hL).trans hq)))

theorem right_faithful_of_local_detector
    {X : Type u} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    {G : Type w} [Groupoid G] (F : LocalFunctorData U V G)
    (hF : F.right.Faithful) :
    (FundamentalGroupoid.map (subsetToAmbient V)).Faithful := by
  letI : F.right.Faithful := hF
  constructor
  intro x y p q hpq
  have hL := congrArg (fun r => (F.extension hU hV hcover).map r) hpq
  have hp := Functor.hcongr_hom (F.extension_comp_right hU hV hcover) p
  have hq := Functor.hcongr_hom (F.extension_comp_right hU hV hcover) q
  exact F.right.map_injective (eq_of_heq (hp.symm.trans ((heq_of_eq hL).trans hq)))

end RauzyN4.FaithfulFundamentalGroupoid
