import RauzyN4.OriginalRootPunctureStageCoconeDescent
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! The generated original-geometric stage diagram has the ACTUAL original
punctured-root integer singular H1 as its filtered colimit. The universal map
is induced by the unchanged realization maps. No point-type rank computation,
effective enumeration, root disk, boundary sphere or ball is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.StageSystem
open UniformStage
set_option autoImplicit false
set_option maxHeartbeats 10000000
variable {r : Fin 12} {x : rootContact r}

theorem eventual_zero_iff {A : Stage r x} (a : hitSimplicialH1 r x A.depth) :
    (∃ B : Stage r x, ∃ f : A ⟶ B, f.val a = 0) ↔
      hitNerveToSingularH1 r x A.depth a = 0 := by
  constructor
  · rintro ⟨B,f,hf⟩
    have h := LinearMap.congr_fun (morphism_realization f) a
    change hitNerveToSingularH1 r x B.depth (f.val a) = _ at h
    rw [hf,map_zero] at h
    exact h.symm
  · intro ha
    obtain ⟨D,k,hk,hker⟩ := exists_stage_data_exact_realization_kernel r x A.depth 0
    refine ⟨⟨targetDepth D⟩,ofTransition D k hk,?_⟩
    change a ∈ LinearMap.ker (transitionH1 D k hk)
    rw [hker]
    exact ha

/-- The universal property is proved by descent, not postulated. -/
def realizationIsColimit (r : Fin 12) (x : rootContact r) :
    IsColimit (realizationCocone r x) where
  desc c := ModuleCat.ofHom (coconeDescent c)
  fac c A := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact coconeDescent_on_stage c A a
  uniq c m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨A,a,ha⟩ := representative_exists y
    rw [←ha]
    have h := congrArg (fun f : (diagram r x).obj A ⟶ c.pt => f a) (hm A)
    exact h.trans (coconeDescent_on_stage c A a).symm

/-- The colimit chosen by Mathlib is isomorphic to the actual punctured root
H1. No unknown hypothesis about the root or its local homology is an input. -/
def originalPunctureH1ColimitIso (r : Fin 12) (x : rootContact r) :
    colimit (diagram r x) ≅ integralSingularHomology 1 (Puncture r x) :=
  (colimit.isColimit (diagram r x)).coconePointUniqueUpToIso (realizationIsColimit r x)

theorem originalPunctureH1ColimitIso_ι (r : Fin 12) (x : rootContact r)
    (A : Stage r x) :
    colimit.ι (diagram r x) A ≫ (originalPunctureH1ColimitIso r x).hom =
      ModuleCat.ofHom (hitNerveToSingularH1 r x A.depth) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (diagram r x)) (realizationIsColimit r x) A

def originalPunctureH1ColimitEquiv (r : Fin 12) (x : rootContact r) :
    ↑(colimit (diagram r x) : ModuleCat ℤ) ≃ₗ[ℤ]
      ↑(integralSingularHomology 1 (Puncture r x)) :=
  (originalPunctureH1ColimitIso r x).toLinearEquiv

end RauzyN4.PunctureGeometry.StageSystem
