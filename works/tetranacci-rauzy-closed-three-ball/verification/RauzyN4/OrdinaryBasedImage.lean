import RauzyN4.MixedTraceCarriedLoops
import RauzyN4.FiniteSourceReplacement

/-! Ordinary images with one fixed anchor and one actual connector.

Reanchoring is performed inside the original source, then mapped into the
ambient space. All conclusions concern ordinary ranges and subgroup closure.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.OrdinaryBasedImage

open MixedTraceCarriedLoops
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

section Algebra

universe u v w
variable {G : Type u} {H : Type v} {K : Type w}
  [Group G] [Group H] [Group K]

theorem range_comp_of_surjective (a : G →* H) (f : H →* K)
    (ha : Function.Surjective a) : (f.comp a).range = f.range := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨a x, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := ha y
    exact ⟨x, rfl⟩

theorem closure_subgroup (P : Subgroup G) : Subgroup.closure (P : Set G) = P :=
  FiniteSourceReplacement.closure_subgroup P

theorem closure_union_congr_right {S T : Set G}
    (h : Subgroup.closure S = Subgroup.closure T) (R : Set G) :
    Subgroup.closure (S ∪ R) = Subgroup.closure (T ∪ R) :=
  FiniteSourceReplacement.closure_union_congr_right h R

theorem closure_image_map (f : G →* H) (S : Set G) :
    Subgroup.closure (f '' S) = (Subgroup.closure S).map f :=
  FiniteSourceReplacement.closure_image_map f S

theorem closure_image_eq_range (f : G →* H) (S : Set G)
    (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure (f '' S) = f.range :=
  AlgebraImageGeneration.closure_image_eq_range f S hS

theorem closure_composed_range_union_singleton_eq_range
    (a : K →* G) (f : G →* H) (x : G)
    (h : Subgroup.closure (Set.range a ∪ {x}) = ⊤) :
    Subgroup.closure (Set.range (f.comp a) ∪ {f x}) = f.range :=
  AlgebraImageGeneration.closure_composed_range_union_singleton_eq_range a f x h

theorem closure_composed_ranges_eq_range
    {J : Type w} [Group J] (a : K →* G) (c : J →* G) (f : G →* H)
    (h : Subgroup.closure (Set.range a ∪ Set.range c) = ⊤) :
    Subgroup.closure (Set.range (f.comp a) ∪ Set.range (f.comp c)) = f.range :=
  AlgebraImageGeneration.closure_composed_ranges_eq_range a c f h

end Algebra

section Topology

variable {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X]

theorem transportedMap_comp_hom (f : C(B, X)) (j : C(A, B))
    (x : A) {b : X} (p : Path b (f (j x))) :
    (transportedMap f (j x) p).comp (FundamentalGroup.map j x) =
      transportedMap (f.comp j) x p := by
  ext γ
  exact transportedMap_comp f j x p γ

theorem transportedMap_reanchor_hom (f : C(A, X)) {x y : A}
    (q : Path x y) {b : X} (p : Path b (f x)) :
    (transportedMap f x p).comp (fundamentalGroupChangeBasepoint q).toMonoidHom =
      transportedMap f y (p.trans (q.map f.continuous)) := by
  ext γ
  exact transportedMap_reanchor f q p γ

/-- The connector on the right is exactly the old connector followed by the
image of a path inside the same original source. -/
theorem range_transport_reanchor (f : C(A, X)) {x y : A}
    (q : Path x y) {b : X} (p : Path b (f x)) :
    (transportedMap f x p).range =
      (transportedMap f y (p.trans (q.map f.continuous))).range := by
  calc
    (transportedMap f x p).range =
        ((transportedMap f x p).comp
          (fundamentalGroupChangeBasepoint q).toMonoidHom).range :=
      (range_comp_of_surjective (fundamentalGroupChangeBasepoint q).toMonoidHom
        (transportedMap f x p) (fundamentalGroupChangeBasepoint q).surjective).symm
    _ = (transportedMap f y (p.trans (q.map f.continuous))).range :=
      congrArg MonoidHom.range (transportedMap_reanchor_hom f q p)

/-- A paid surjective source inclusion gives exact equality of the two
ordinary ambient ranges, with the very same ambient path. -/
theorem range_transport_of_surjective_map (f : C(B, X)) (j : C(A, B))
    (x : A) {b : X} (p : Path b (f (j x)))
    (hj : Function.Surjective (FundamentalGroup.map j x)) :
    (transportedMap (f.comp j) x p).range = (transportedMap f (j x) p).range := by
  calc
    (transportedMap (f.comp j) x p).range =
        ((transportedMap f (j x) p).comp (FundamentalGroup.map j x)).range :=
      congrArg MonoidHom.range (transportedMap_comp_hom f j x p).symm
    _ = (transportedMap f (j x) p).range :=
      range_comp_of_surjective (FundamentalGroup.map j x) (transportedMap f (j x) p) hj

end Topology

end RauzyN4.OrdinaryBasedImage
