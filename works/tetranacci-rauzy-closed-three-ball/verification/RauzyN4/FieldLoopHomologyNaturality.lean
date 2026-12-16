import RauzyN4.AnnularHomologicalWalkTransport

/-!
Naturality of the actual field-valued loop homology class.  The path
simplex is sent to the simplex of the actual mapped path, and the
original categorical homology map acts on that same cycle class.
The concrete-cycle argument is the field-coefficient specialization of
CycleClassMaps (DifferentialGeometry contributors, Apache 2.0).
-/

noncomputable section
open Set Topology Classical CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology

namespace RauzyN4.FieldLoopHomologyNaturality

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]

def chainMap (f : C(X, Y)) :
    fieldSingularChains (k := k) (X := X) ⟶ fieldSingularChains (k := k) (X := Y) :=
  ((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).map (TopCat.ofHom f)

def homologyMap (n : ℕ) (f : C(X, Y)) :
    (fieldSingularChains (k := k) (X := X)).homology n ⟶
      (fieldSingularChains (k := k) (X := Y)).homology n :=
  (((singularHomologyFunctor (ModuleCat k) n).obj (ModuleCat.of k k)).map (TopCat.ofHom f))

def cycleMap (n : ℕ) (f : C(X, Y)) :
    fieldSingularCycles (k := k) (X := X) n →ₗ[k]
      fieldSingularCycles (k := k) (X := Y) n :=
  moduleCycleMap ((_root_.HomologicalComplex.shortComplexFunctor' (ModuleCat k)
    (ComplexShape.down ℕ) (n + 2) (n + 1) n).map (chainMap (k := k) f))

def cycleClass (n : ℕ) (z : fieldSingularCycles (k := k) (X := X) n) :
    (fieldSingularChains (k := k) (X := X)).homology (n + 1) :=
  (fieldSingularHomologyCycleEquiv (k := k) (X := X) n).symm (Submodule.Quotient.mk z)

private theorem cycleClass_eq (n : ℕ) (z : fieldSingularCycles (k := k) (X := X) n) :
    cycleClass n z =
      ((fieldSingularChains (k := k) (X := X)).homologyIsoSc' (n + 2) (n + 1) n
        (by simp) (by simp)).inv
        (moduleHomologyClass ((fieldSingularChains (k := k) (X := X)).sc'
          (n + 2) (n + 1) n) z) := by
  apply (fieldSingularHomologyCycleEquiv (k := k) (X := X) n).injective
  rw [cycleClass, LinearEquiv.apply_symm_apply]
  change _ = ((fieldSingularChains (k := k) (X := X)).sc'
      (n + 2) (n + 1) n).moduleCatHomologyIso.hom
    (((fieldSingularChains (k := k) (X := X)).homologyIsoSc' (n + 2) (n + 1) n
      (by simp) (by simp)).hom
      (((fieldSingularChains (k := k) (X := X)).homologyIsoSc' (n + 2) (n + 1) n
        (by simp) (by simp)).inv _))
  rw [Iso.inv_hom_id_apply]
  exact (moduleHomologyClass_quotient
    ((fieldSingularChains (k := k) (X := X)).sc' (n + 2) (n + 1) n) z).symm

theorem cycleClass_map (n : ℕ) (f : C(X, Y))
    (z : fieldSingularCycles (k := k) (X := X) n) :
    homologyMap (k := k) (n + 1) f (cycleClass n z) =
      cycleClass n (cycleMap n f z) := by
  rw [cycleClass_eq, cycleClass_eq]
  let e := _root_.HomologicalComplex.homologyFunctorIso' (ModuleCat k)
    (ComplexShape.down ℕ) (n + 2) (n + 1) n (by simp) (by simp)
  have h := congrArg (fun g => g
    (moduleHomologyClass ((fieldSingularChains (k := k) (X := X)).sc'
      (n + 2) (n + 1) n) z)) (e.inv.naturality (chainMap (k := k) f))
  change ((fieldSingularChains (k := k) (X := Y)).homologyIsoSc' (n + 2) (n + 1) n
    (by simp) (by simp)).inv
      (ShortComplex.homologyMap
        ((_root_.HomologicalComplex.shortComplexFunctor' (ModuleCat k)
          (ComplexShape.down ℕ) (n + 2) (n + 1) n).map (chainMap (k := k) f))
        (moduleHomologyClass ((fieldSingularChains (k := k) (X := X)).sc'
          (n + 2) (n + 1) n) z)) =
    homologyMap (k := k) (n + 1) f
      (((fieldSingularChains (k := k) (X := X)).homologyIsoSc' (n + 2) (n + 1) n
        (by simp) (by simp)).inv
        (moduleHomologyClass ((fieldSingularChains (k := k) (X := X)).sc'
          (n + 2) (n + 1) n) z)) at h
  exact h.symm.trans (congrArg
    ((fieldSingularChains (k := k) (X := Y)).homologyIsoSc' (n + 2) (n + 1) n
      (by simp) (by simp)).inv
    (moduleHomologyClass_map
      ((_root_.HomologicalComplex.shortComplexFunctor' (ModuleCat k)
        (ComplexShape.down ℕ) (n + 2) (n + 1) n).map (chainMap (k := k) f)) z))

theorem chainMap_path (f : C(X, Y)) {x y : X} (p : Path x y) :
    (chainMap (k := k) f).f 1 (fieldPathChain (k := k) p) =
      fieldPathChain (k := k) (p.map f.continuous) := by
  have hs : (TopCat.toSSet.map (TopCat.ofHom f)).app _ (integralPathSimplex p) =
      integralPathSimplex (p.map f.continuous) := by
    change singularSimplexImageGen 1 f (integralPathSimplex p) = _
    apply (integralSingularSimplexEquiv 1 Y).injective
    apply ContinuousMap.ext
    intro q
    simp only [singularSimplexImageGen_apply_val, ContinuousMap.comp_apply,
      integralPathSimplex_apply]
    rfl
  have h := ConcreteCategory.congr_hom
    (_root_.SSet.ι_chainComplexMap_f
      (X := TopCat.toSSet.obj (TopCat.of X))
      (Y := TopCat.toSSet.obj (TopCat.of Y))
      (f := TopCat.toSSet.map (TopCat.ofHom f))
      (R := ModuleCat.of k k) (integralPathSimplex p)) (1 : k)
  change (chainMap (k := k) f).f 1 (fieldPathChain (k := k) p) =
    fieldSimplexChain (k := k) 1
      ((TopCat.toSSet.map (TopCat.ofHom f)).app _ (integralPathSimplex p)) at h
  rw [hs] at h
  exact h

theorem loopClass_map (f : C(X, Y)) {x : X} (p : Path x x) :
    homologyMap (k := k) 1 f (fieldLoopHomologyClass (k := k) p) =
      fieldLoopHomologyClass (k := k) (p.map f.continuous) := by
  have hz : cycleMap (k := k) 0 f (fieldLoopCycle (k := k) p) =
      fieldLoopCycle (k := k) (p.map f.continuous) := by
    apply Subtype.ext
    exact chainMap_path f p
  change homologyMap (k := k) 1 f (cycleClass 0 (fieldLoopCycle (k := k) p)) =
    cycleClass 0 (fieldLoopCycle (k := k) (p.map f.continuous))
  rw [cycleClass_map, hz]

theorem exists_detected_loop_of_homology_injective
    [PathConnectedSpace X]
    [Nontrivial ((fieldSingularChains (k := k) (X := X)).homology 1)]
    (f : C(X, Y)) (hf : Function.Injective (homologyMap (k := k) 1 f)) (x : X) :
    ∃ p : Path x x, fieldLoopHomologyClass (k := k) (p.map f.continuous) ≠ 0 := by
  obtain ⟨p, hp⟩ :=
    AnnularHomologicalWalkTransport.exists_nonzero_loop_of_nontrivial_homology (k := k) x
  refine ⟨p, ?_⟩
  intro hz
  apply hp
  apply hf
  rw [loopClass_map, map_zero]
  exact hz

end RauzyN4.FieldLoopHomologyNaturality
