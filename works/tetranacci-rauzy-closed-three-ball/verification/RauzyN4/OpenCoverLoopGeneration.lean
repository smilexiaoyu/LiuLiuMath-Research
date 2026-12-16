import RauzyN4.InteriorCompressionCertified
import Mathlib.CategoryTheory.SingleObj

/-! Actual loop generation for a two-piece open cover with disconnected
overlap.  The additional loop uses a path in each of the original two pieces.
No generation or free-product conclusion is assumed. -/

noncomputable section

open Set CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.OpenCoverLoopGeneration

set_option autoImplicit false
set_option Elab.async false

universe u

variable {X : Type u} [TopologicalSpace X]

def basedConjugationFunctor (x₀ : X)
    (q : ∀ x : FundamentalGroupoid X, FundamentalGroupoid.mk x₀ ⟶ x) :
    FundamentalGroupoid X ⥤ SingleObj (FundamentalGroup X x₀) where
  obj _ := SingleObj.star _
  map {x y} p := (show FundamentalGroup X x₀ from q x ≫ p ≫ Groupoid.inv (q y))
  map_id x := by
    change q x ≫ 𝟙 x ≫ Groupoid.inv (q x) = 𝟙 (FundamentalGroupoid.mk x₀)
    simp
  map_comp {x y z} p r := by
    change q x ≫ (p ≫ r) ≫ Groupoid.inv (q z) =
      (q x ≫ p ≫ Groupoid.inv (q y)) ≫
        (q y ≫ r ≫ Groupoid.inv (q z))
    simp [Category.assoc]

def restrictedConjugationFunctor (A : Set X) (x₀ : X)
    (q : ∀ x : FundamentalGroupoid X, FundamentalGroupoid.mk x₀ ⟶ x)
    (H : Subgroup (FundamentalGroup X x₀))
    (hA : ∀ (x y : FundamentalGroupoid A) (p : x ⟶ y),
      q ((FundamentalGroupoid.map (subsetToAmbient A)).obj x) ≫
        (FundamentalGroupoid.map (subsetToAmbient A)).map p ≫
          Groupoid.inv (q ((FundamentalGroupoid.map (subsetToAmbient A)).obj y)) ∈ H) :
    FundamentalGroupoid A ⥤ SingleObj H where
  obj _ := SingleObj.star _
  map {x y} p := ⟨_, hA x y p⟩
  map_id x := by
    apply Subtype.ext
    change q _ ≫ (FundamentalGroupoid.map (subsetToAmbient A)).map (𝟙 x) ≫
      Groupoid.inv (q _) = 𝟙 (FundamentalGroupoid.mk x₀)
    rw [(FundamentalGroupoid.map (subsetToAmbient A)).map_id]
    simp
  map_comp {x y z} p r := by
    apply Subtype.ext
    change q _ ≫ (FundamentalGroupoid.map (subsetToAmbient A)).map (p ≫ r) ≫
        Groupoid.inv (q _) =
      (q _ ≫ (FundamentalGroupoid.map (subsetToAmbient A)).map p ≫
        Groupoid.inv (q _)) ≫
      (q _ ≫ (FundamentalGroupoid.map (subsetToAmbient A)).map r ≫
        Groupoid.inv (q _))
    rw [(FundamentalGroupoid.map (subsetToAmbient A)).map_comp]
    exact (basedConjugationFunctor x₀ q).map_comp
      ((FundamentalGroupoid.map (subsetToAmbient A)).map p)
      ((FundamentalGroupoid.map (subsetToAmbient A)).map r)

/-- If all original local paths, closed using one common system of ambient
connectors, lie in a subgroup, every ambient loop lies in it. -/
theorem subgroup_eq_top_of_open_cover_local_paths
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (x₀ : X)
    (q : ∀ x : FundamentalGroupoid X, FundamentalGroupoid.mk x₀ ⟶ x)
    (H : Subgroup (FundamentalGroup X x₀))
    (hleft : ∀ (x y : FundamentalGroupoid U) (p : x ⟶ y),
      q ((FundamentalGroupoid.map (subsetToAmbient U)).obj x) ≫
        (FundamentalGroupoid.map (subsetToAmbient U)).map p ≫
          Groupoid.inv (q ((FundamentalGroupoid.map (subsetToAmbient U)).obj y)) ∈ H)
    (hright : ∀ (x y : FundamentalGroupoid V) (p : x ⟶ y),
      q ((FundamentalGroupoid.map (subsetToAmbient V)).obj x) ≫
        (FundamentalGroupoid.map (subsetToAmbient V)).map p ≫
          Groupoid.inv (q ((FundamentalGroupoid.map (subsetToAmbient V)).obj y)) ∈ H) :
    H = ⊤ := by
  let Q := basedConjugationFunctor x₀ q
  let F : LocalFunctorData U V (SingleObj H) := {
    left := restrictedConjugationFunctor U x₀ q H hleft
    right := restrictedConjugationFunctor V x₀ q H hright
    compatibility := by
      apply Functor.hext
      · intro x
        rfl
      · intro x y p
        apply heq_of_eq
        apply Subtype.ext
        change q (FundamentalGroupoid.mk x.as.val) ≫
            (FundamentalGroupoid.map (subsetToAmbient U)).map
              ((FundamentalGroupoid.map (interToLeft U V)).map p) ≫
            Groupoid.inv (q (FundamentalGroupoid.mk y.as.val)) =
          q (FundamentalGroupoid.mk x.as.val) ≫
            (FundamentalGroupoid.map (subsetToAmbient V)).map
              ((FundamentalGroupoid.map (interToRight U V)).map p) ≫
            Groupoid.inv (q (FundamentalGroupoid.mk y.as.val))
        exact congrArg (fun p' => q (FundamentalGroupoid.mk x.as.val) ≫ p' ≫
          Groupoid.inv (q (FundamentalGroupoid.mk y.as.val)))
            (eq_of_heq (Functor.hcongr_hom
              (fundamentalGroupoid_coverSquare_commutes U V) p)) }
  let J : SingleObj H ⥤ SingleObj (FundamentalGroup X x₀) := H.subtype.toFunctor
  let F₀ : LocalFunctorData U V (SingleObj (FundamentalGroup X x₀)) := {
    left := FundamentalGroupoid.map (subsetToAmbient U) ⋙ Q
    right := FundamentalGroupoid.map (subsetToAmbient V) ⋙ Q
    compatibility := by
      rw [← Functor.assoc, ← Functor.assoc, fundamentalGroupoid_coverSquare_commutes] }
  have hL : FundamentalGroupoid.map (subsetToAmbient U) ⋙
      (F.extension hU hV hcover ⋙ J) = F₀.left := by
    rw [← Functor.assoc, F.extension_comp_left]
    rfl
  have hR : FundamentalGroupoid.map (subsetToAmbient V) ⋙
      (F.extension hU hV hcover ⋙ J) = F₀.right := by
    rw [← Functor.assoc, F.extension_comp_right]
    rfl
  have heq : F.extension hU hV hcover ⋙ J = Q :=
    (F₀.extension_unique hU hV hcover _ hL hR).trans
      (F₀.extension_unique hU hV hcover Q rfl rfl).symm
  apply top_unique
  intro p _
  let p' : FundamentalGroup X x₀ :=
    Groupoid.inv (q (FundamentalGroupoid.mk x₀)) ≫ p ≫ q (FundamentalGroupoid.mk x₀)
  let k : FundamentalGroup X x₀ →* H :=
    (F.extension hU hV hcover).mapEnd (FundamentalGroupoid.mk x₀)
  have he : ((k p' : H) : FundamentalGroup X x₀) =
      q (FundamentalGroupoid.mk x₀) ≫ p' ≫ Groupoid.inv (q (FundamentalGroupoid.mk x₀)) :=
    eq_of_heq (Functor.hcongr_hom heq p')
  have he' : ((k p' : H) : FundamentalGroup X x₀) = p := by
    rw [he]
    simp [p', Category.assoc]
  exact he' ▸ (k p').property

end RauzyN4.OpenCoverLoopGeneration
