import DifferentialGeometry.Topology.VanKampen.CoverCycle
import DifferentialGeometry.Topology.VanKampen.FullGroupoid

/-! The actual cycle in a two-set cover obstructs surjectivity of the
left inclusion.  The same extension used in CoverCycle kills every left
loop, while detecting the path across the second side. -/

noncomputable section
open Set Topology CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.CoverCycleEpiObstruction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

universe u v

theorem not_surjective_left_of_cover_cycle
    {X : Type u} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ x₁ : X) (hx₀U : x₀ ∈ U) (hx₁U : x₁ ∈ U)
    (hx₀V : x₀ ∈ V) (hx₁V : x₁ ∈ V)
    (pU : Path (⟨x₀, hx₀U⟩ : U) ⟨x₁, hx₁U⟩)
    (pV : Path (⟨x₀, hx₀V⟩ : V) ⟨x₁, hx₁V⟩)
    {G : Type v} [Group G] (label : V → G)
    (hlabel : ∀ (x y : ↑(U ∩ V)) (_ : Path x y),
      label ⟨x.1, x.2.2⟩ = label ⟨y.1, y.2.2⟩)
    (hne : label ⟨x₁, hx₁V⟩ * (label ⟨x₀, hx₀V⟩)⁻¹ ≠ 1) :
    ¬ Function.Surjective
      (FundamentalGroup.map (subsetToAmbient U) (⟨x₀, hx₀U⟩ : U)) := by
  intro hsurj
  let F := coverCycleLocalFunctorData U V label hlabel
  let E := F.extension hU hV hcover
  let a : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₁ :=
    Path.Homotopic.Quotient.mk (pU.map continuous_subtype_val)
  let b : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₁ :=
    Path.Homotopic.Quotient.mk (pV.map continuous_subtype_val)
  obtain ⟨g, hg⟩ := hsurj (b ≫ inv a)
  have hfunU := F.extension_comp_left hU hV hcover
  have hmapg := congrArg
    (fun H : CategoryTheory.Functor (FundamentalGroupoid U) (SingleObj G) =>
      H.map g) hfunU
  dsimp only [Functor.comp_map] at hmapg
  dsimp only [F, coverCycleLocalFunctorData] at hmapg
  simp only [SingleObj.differenceFunctor_map, inv_one, mul_one] at hmapg
  change E.map (FundamentalGroup.map (subsetToAmbient U) ⟨x₀, hx₀U⟩ g) =
    (1 : G) at hmapg
  rw [hg] at hmapg
  have hmapU := congrArg
    (fun H : CategoryTheory.Functor (FundamentalGroupoid U) (SingleObj G) =>
      H.map (Path.Homotopic.Quotient.mk pU)) hfunU
  have hmapV := congrArg
    (fun H : CategoryTheory.Functor (FundamentalGroupoid V) (SingleObj G) =>
      H.map (Path.Homotopic.Quotient.mk pV))
    (F.extension_comp_right hU hV hcover)
  dsimp only [Functor.comp_map] at hmapU hmapV
  rw [FundamentalGroupoid.map_map, ← Path.Homotopic.Quotient.mk_map] at hmapU hmapV
  dsimp only [F, coverCycleLocalFunctorData] at hmapU hmapV
  simp only [SingleObj.differenceFunctor_map, inv_one, mul_one] at hmapU hmapV
  change E.map a = (1 : G) at hmapU
  change E.map b = label ⟨x₁, hx₁V⟩ * (label ⟨x₀, hx₀V⟩)⁻¹ at hmapV
  have hab : (b ≫ inv a) ≫ a = b := by
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have heq : E.map b = E.map a := by
    calc
      E.map b = E.map ((b ≫ inv a) ≫ a) := congrArg E.map hab.symm
      _ = E.map (b ≫ inv a) ≫ E.map a := E.map_comp _ _
      _ = E.map a := by
        change E.map (b ≫ inv a) = 𝟙 (E.obj (FundamentalGroupoid.mk x₀)) at hmapg
        rw [hmapg, Category.id_comp]
  exact hne (hmapV.symm.trans (heq.trans hmapU))

end RauzyN4.CoverCycleEpiObstruction
