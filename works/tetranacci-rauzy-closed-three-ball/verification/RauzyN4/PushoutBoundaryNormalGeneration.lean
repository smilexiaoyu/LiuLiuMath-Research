import DifferentialGeometry.Topology.VanKampen.Based
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
If one side of a genuine van Kampen square already generates the ambient
fundamental group, the common boundary normally generates the other side.
No injectivity assumption is used.  The geometric producer must provide the
actual square or the actual open cover; an arbitrary source presentation does
not supply these hypotheses.
-/

set_option autoImplicit false

open CategoryTheory Set
open DifferentialGeometry.Topology.VanKampen

universe u

namespace RauzyN4.PushoutBoundaryNormalGeneration

section Algebra

variable {H A T E : Type u} [Group H] [Group A] [Group T] [Group E]

/-- The universal-property formulation of normal generation. -/
theorem hom_eq_one_of_left_surjective
    (f : H →* A) (g : H →* T) (iA : A →* E) (iT : T →* E)
    (h : IsPushout (GrpCat.ofHom f) (GrpCat.ofHom g)
      (GrpCat.ofHom iA) (GrpCat.ofHom iT))
    (hA : Function.Surjective iA)
    {Q : Type u} [Group Q] (φ : T →* Q) (hφ : φ.comp g = 1) :
    φ = 1 := by
  have hc : GrpCat.ofHom f ≫ GrpCat.ofHom (1 : A →* Q) =
      GrpCat.ofHom g ≫ GrpCat.ofHom φ := by
    apply GrpCat.hom_ext
    simpa only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.one_comp] using hφ.symm
  let ψ : GrpCat.of E ⟶ GrpCat.of Q :=
    h.desc (GrpCat.ofHom (1 : A →* Q)) (GrpCat.ofHom φ) hc
  have hL : GrpCat.ofHom iA ≫ ψ = GrpCat.ofHom (1 : A →* Q) :=
    h.inl_desc _ _ hc
  have hR : GrpCat.ofHom iT ≫ ψ = GrpCat.ofHom φ :=
    h.inr_desc _ _ hc
  have hψ : ψ.hom = 1 := by
    apply MonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := hA x
    have ha := DFunLike.congr_fun (congrArg GrpCat.Hom.hom hL) a
    simpa only [GrpCat.hom_comp, GrpCat.hom_ofHom,
      MonoidHom.comp_apply, MonoidHom.one_apply] using ha
  apply MonoidHom.ext
  intro t
  have ht := DFunLike.congr_fun (congrArg GrpCat.Hom.hom hR) t
  have ht' : ψ.hom (iT t) = φ t := ht
  calc
    φ t = ψ.hom (iT t) := ht'.symm
    _ = 1 := by rw [hψ]; rfl

/-- The common-boundary image normally generates the entire other side. -/
theorem normalClosure_range_eq_top_of_left_surjective
    (f : H →* A) (g : H →* T) (iA : A →* E) (iT : T →* E)
    (h : IsPushout (GrpCat.ofHom f) (GrpCat.ofHom g)
      (GrpCat.ofHom iA) (GrpCat.ofHom iT))
    (hA : Function.Surjective iA) :
    Subgroup.normalClosure (Set.range g) = ⊤ := by
  let N : Subgroup T := Subgroup.normalClosure (Set.range g)
  let q : T →* T ⧸ N := QuotientGroup.mk' N
  have hqg : q.comp g = 1 := by
    apply MonoidHom.ext
    intro z
    change (g z : T ⧸ N) = 1
    exact (QuotientGroup.eq_one_iff (g z)).2
      (Subgroup.subset_normalClosure ⟨z, rfl⟩)
  have hq : q = 1 := hom_eq_one_of_left_surjective f g iA iT h hA q hqg
  apply le_antisymm le_top
  intro t _
  apply (QuotientGroup.eq_one_iff t).1
  change q t = 1
  rw [hq]
  rfl

end Algebra

section OpenCover

variable {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))]

include hU hV hcover

/-- Direct consumer of the actual based van Kampen theorem. -/
theorem open_cover_hom_eq_one
    (hUonto : Function.Surjective (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom)
    {Q : Type u} [Group Q]
    (φ : FundamentalGroup V (rightBasepoint V x₀ hx₀.2) →* Q)
    (hφ : φ.comp (fundamentalGroupInterToRight U V x₀ hx₀).hom = 1) :
    φ = 1 := by
  exact hom_eq_one_of_left_surjective
    (fundamentalGroupInterToLeft U V x₀ hx₀).hom
    (fundamentalGroupInterToRight U V x₀ hx₀).hom
    (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom
    (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom
    (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀) hUonto φ hφ

/-- The overlap image normally generates the actual right-side group. -/
theorem open_cover_normalClosure_range_eq_top
    (hUonto : Function.Surjective (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom) :
    Subgroup.normalClosure
      (Set.range (fundamentalGroupInterToRight U V x₀ hx₀).hom) = ⊤ := by
  exact normalClosure_range_eq_top_of_left_surjective
    (fundamentalGroupInterToLeft U V x₀ hx₀).hom
    (fundamentalGroupInterToRight U V x₀ hx₀).hom
    (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom
    (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom
    (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀) hUonto

end OpenCover

end RauzyN4.PushoutBoundaryNormalGeneration
