import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.PathEvaluation
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexMaps
import DifferentialGeometry.Topology.ClosedCover
import DifferentialGeometry.Topology.Homology.CycleClassMaps
import DifferentialGeometry.Topology.Homology.LiftedSphere
import DifferentialGeometry.Topology.Homology.PathCones
import DifferentialGeometry.Topology.Homology.SphereHurewicz
import DifferentialGeometry.Topology.Homology.UniversalCoefficientsOne
import DifferentialGeometry.Topology.Homotopy.BallPrism
import DifferentialGeometry.Topology.Homotopy.CubeCompactification
import DifferentialGeometry.Topology.Homotopy.CubeSphereProjection
import DifferentialGeometry.Topology.Homotopy.LoopTopology
import DifferentialGeometry.Topology.Homotopy.SphereClasses
import DifferentialGeometry.Topology.Homotopy.SphereFamilyDescent
import DifferentialGeometry.Topology.Homotopy.SphereNaturality
import DifferentialGeometry.Topology.Homotopy.SquareBoundary
import DifferentialGeometry.Topology.Simplex.BoundaryRetraction
import DifferentialGeometry.Topology.Simplex.Face
import DifferentialGeometry.Topology.Simplex.NormedBall
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFounded
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Separation.Hausdorff
import RauzyN4.BingSquareFilling

/-!
Research source port, not yet native validated and outside the current B14 scope.
The full retained proofs construct simplex boundary homotopies and fillings,
establish the actual triangle-chain pairing, and derive a nullhomotopy of the
original two-sphere map.  No Hurewicz, face-relation, or nullity certificate is
assumed by the public producers.  Source hashes and explicit pruning are in
SPHERE_NULLITY_CORE_PORT_PROVENANCE.json beside the source tree.
-/

noncomputable section

namespace RauzyN4.BingSphereNullityCore

/- Source: DifferentialGeometry.Topology.Simplex.BoundaryGluing
SHA-256: 13efc0bfcec3dcd57c355c99cdf2ae01cf1171c9f10033225359652065fb7069
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_BoundaryGluing


section scope_BoundaryGluing_1
open DifferentialGeometry DifferentialGeometry.Simplex

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

private theorem p_BoundaryGluing_face_delete_map (i : Fin (n + 2))
    (p : stdSimplex ℝ (Fin (n + 2))) (hi : p.val i = 0) :
    stdSimplex.map i.succAbove (faceDelete i ⟨p, hi⟩) = p :=
  congrArg Subtype.val (faceInsert_faceDelete i ⟨p, hi⟩)

private theorem p_BoundaryGluing_face_values_eq
    (f : Fin (n + 3) → C(stdSimplex ℝ (Fin (n + 2)), X))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p))
    (i j : Fin (n + 3)) (p : stdSimplex ℝ (Fin (n + 3)))
    (hi : p.val i = 0) (hj : p.val j = 0) :
    f i (faceDelete i ⟨p, hi⟩) = f j (faceDelete j ⟨p, hj⟩) := by
  by_cases hji : j = i
  · subst j
    rfl
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hji
  let q := faceDelete i ⟨p, hi⟩
  have hq : q.val j = 0 := hj
  let z := faceDelete j ⟨q, hq⟩
  have hz : stdSimplex.map j.succAbove z = q := p_BoundaryGluing_face_delete_map j q hq
  have hother : faceDelete (i.succAbove j) ⟨p, hj⟩ =
      stdSimplex.map (j.predAbove i).succAbove z := by
    apply (faceHomeomorph (i.succAbove j)).injective
    apply Subtype.ext
    change stdSimplex.map (i.succAbove j).succAbove
      (faceDelete (i.succAbove j) ⟨p, hj⟩) =
        stdSimplex.map (i.succAbove j).succAbove (stdSimplex.map (j.predAbove i).succAbove z)
    rw [p_BoundaryGluing_face_delete_map]
    calc
      p = stdSimplex.map i.succAbove q := (p_BoundaryGluing_face_delete_map i p hi).symm
      _ = stdSimplex.map i.succAbove (stdSimplex.map j.succAbove z) := congrArg _ hz.symm
      _ = _ := by
        rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
        congr 1
        funext k
        exact (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
  rw [hother]
  change f i q = _
  rw [← hz]
  exact h i j z

private def p_BoundaryGluing_boundaryDescFun
    (f : Fin (n + 3) → C(stdSimplex ℝ (Fin (n + 2)), X))
    (p : boundary (Fin (n + 3))) : X :=
  f p.property.choose (faceDelete p.property.choose ⟨p.val, p.property.choose_spec⟩)

private theorem p_BoundaryGluing_boundaryDescFun_face
    (f : Fin (n + 3) → C(stdSimplex ℝ (Fin (n + 2)), X))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p))
    (p : boundary (Fin (n + 3))) (i : Fin (n + 3)) (hi : p.val.val i = 0) :
    p_BoundaryGluing_boundaryDescFun f p = f i (faceDelete i ⟨p.val, hi⟩) :=
  p_BoundaryGluing_face_values_eq f h _ _ _ _ _

private def sx_boundaryDesc
    (f : Fin (n + 3) → C(stdSimplex ℝ (Fin (n + 2)), X))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p)) :
    C(boundary (Fin (n + 3)), X) where
  toFun := p_BoundaryGluing_boundaryDescFun f
  continuous_toFun := by
    let F (i : Fin (n + 3)) : Set (boundary (Fin (n + 3))) :=
      {p | p.val.val i = 0}
    have hcover : ⋃ i, F i = Set.univ := by
      apply Set.eq_univ_of_forall
      intro p
      exact Set.mem_iUnion.mpr p.property
    have hclosed (i : Fin (n + 3)) : IsClosed (F i) :=
      isClosed_eq ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    apply (locallyFinite_of_finite F).continuous hcover hclosed
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (fun p : F i ↦ p_BoundaryGluing_boundaryDescFun f p.val) =
        fun p : F i ↦ f i (faceDelete i ⟨p.val.val, p.property⟩) := by
      funext p
      exact p_BoundaryGluing_boundaryDescFun_face f h p.val i p.property
    change Continuous (fun p : F i ↦ p_BoundaryGluing_boundaryDescFun f p.val)
    rw [he]
    exact (f i).continuous.comp ((faceDelete i).continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))

private theorem sx_boundaryDesc_face
    (f : Fin (n + 3) → C(stdSimplex ℝ (Fin (n + 2)), X))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p))
    (i : Fin (n + 3)) (p : stdSimplex ℝ (Fin (n + 2))) :
    sx_boundaryDesc f h ⟨stdSimplex.map i.succAbove p,
      ⟨i, map_succAbove_apply_pivot i p⟩⟩ = f i p := by
  change p_BoundaryGluing_boundaryDescFun f _ = f i p
  rw [p_BoundaryGluing_boundaryDescFun_face f h _ i (map_succAbove_apply_pivot i p)]
  exact congrArg (f i) (faceDelete_faceInsert i p)


private theorem sx_boundaryDesc_unique
    (f : Fin (n + 3) → C(stdSimplex ℝ (Fin (n + 2)), X))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p))
    (g : C(boundary (Fin (n + 3)), X))
    (hg : ∀ (i : Fin (n + 3)) (p : stdSimplex ℝ (Fin (n + 2))),
      g ⟨stdSimplex.map i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩ = f i p) :
    g = sx_boundaryDesc f h := by
  ext p
  obtain ⟨i, hi⟩ := p.property
  let q := faceDelete i ⟨p.val, hi⟩
  have he : p = ⟨stdSimplex.map i.succAbove q, ⟨i, map_succAbove_apply_pivot i q⟩⟩ :=
    Subtype.ext (p_BoundaryGluing_face_delete_map i p.val hi).symm
  rw [he, hg, sx_boundaryDesc_face]

private def sx_boundarySphereDesc
    (f : Fin (n + 3) → C(stdSimplex ℝ (Fin (n + 2)), X))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p)) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X) :=
  (sx_boundaryDesc f h).comp
    ⟨(stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm).symm,
      (stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm).symm.continuous⟩

private theorem sx_boundarySphereDesc_face
    (f : Fin (n + 3) → C(stdSimplex ℝ (Fin (n + 2)), X))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p))
    (i : Fin (n + 3)) (p : stdSimplex ℝ (Fin (n + 2))) :
    sx_boundarySphereDesc f h
      (stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
        ⟨stdSimplex.map i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩) = f i p := by
  simp only [sx_boundarySphereDesc, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Homeomorph.symm_apply_apply]
  exact sx_boundaryDesc_face f h i p

end scope_BoundaryGluing_1
end source_BoundaryGluing

/- Source: DifferentialGeometry.Topology.Homology.SimplexBoundaryChain
SHA-256: f3e4b16b38a428dc1e1f88aad80bd1f05e0d3a6d30597dea72fdf7bed44607cc
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_SimplexBoundaryChain


open CategoryTheory AlgebraicTopology
open scoped Simplicial

section scope_SimplexBoundaryChain_1
open DifferentialGeometry DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X]

private def top_simplexBoundaryFace (n : ℕ) (i : Fin (n + 3)) :
    C(stdSimplex ℝ (Fin (n + 2)), ULift.{u} (Simplex.boundary (Fin (n + 3)))) :=
  ⟨fun p => ULift.up ⟨stdSimplex.map i.succAbove p,
    ⟨i, Simplex.map_succAbove_apply_pivot i p⟩⟩,
    continuous_uliftUp.comp ((stdSimplex.continuous_map i.succAbove).subtype_mk _)⟩

private def top_simplexBoundaryChain (n : ℕ) :
    (integralSingularChains (ULift.{u} (Simplex.boundary (Fin (n + 3))))).X (n + 1) :=
  ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • integralSimplexChain (n + 1)
    ((integralSingularSimplexEquiv (n + 1) _).symm (top_simplexBoundaryFace n i))

private theorem top_integralSingularChainMap_boundaryDesc_simplexBoundaryChain (n : ℕ)
    (f : Fin (n + 3) → C(stdSimplex ℝ (Fin (n + 2)), X))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p)) :
    (integralSingularChainMap
      ((sx_boundaryDesc f h).comp ⟨ULift.down, continuous_uliftDown⟩)).f (n + 1)
      (top_simplexBoundaryChain.{u} n) =
        ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • integralSimplexChain (n + 1)
          ((integralSingularSimplexEquiv (n + 1) X).symm (f i)) := by
  rw [top_simplexBoundaryChain, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, integralSimplexChain_map]
  congr 2
  apply (integralSingularSimplexEquiv (n + 1) X).injective
  rw [integralSingularSimplexMap_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext p
  exact sx_boundaryDesc_face f h i p

private def top_simplexBoundarySphereMap (n : ℕ) :
    C(ULift.{u} (Simplex.boundary (Fin (n + 3))), liftedHomotopySphere.{u} n) :=
  ⟨fun p => ULift.up (Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm p.down),
    continuous_uliftUp.comp ((Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm).continuous.comp continuous_uliftDown)⟩

private def top_simplexBoundarySphereChain (n : ℕ) :
    (integralSingularChains (liftedHomotopySphere.{u} n)).X (n + 1) :=
  (integralSingularChainMap (top_simplexBoundarySphereMap n)).f (n + 1)
    (top_simplexBoundaryChain n)

private theorem top_integralSingularChainMap_boundarySphereDesc_simplexBoundarySphereChain (n : ℕ)
    (f : Fin (n + 3) → C(stdSimplex ℝ (Fin (n + 2)), X))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p)) :
    (integralSingularChainMap
      ((sx_boundarySphereDesc f h).comp ⟨ULift.down, continuous_uliftDown⟩)).f (n + 1)
      (top_simplexBoundarySphereChain.{u} n) =
        ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • integralSimplexChain (n + 1)
          ((integralSingularSimplexEquiv (n + 1) X).symm (f i)) := by
  let g : C(liftedHomotopySphere.{u} n, X) :=
    (sx_boundarySphereDesc f h).comp ⟨ULift.down, continuous_uliftDown⟩
  have he : g.comp (top_simplexBoundarySphereMap n) =
      (sx_boundaryDesc f h).comp ⟨ULift.down, continuous_uliftDown⟩ := by
    ext p
    change sx_boundaryDesc f h
      ((Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm).symm
        (Simplex.stdSimplexNormedBoundarySphereHomeomorph
          (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm p.down)) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hc := congrArg (fun k => k.f (n + 1))
    (integralSingularChainMap_comp (top_simplexBoundarySphereMap n) g)
  change (integralSingularChainMap (g.comp (top_simplexBoundarySphereMap n))).f (n + 1) =
    (integralSingularChainMap (top_simplexBoundarySphereMap n)).f (n + 1) ≫
      (integralSingularChainMap g).f (n + 1) at hc
  change (integralSingularChainMap g).f (n + 1)
    ((integralSingularChainMap (top_simplexBoundarySphereMap n)).f (n + 1)
      (top_simplexBoundaryChain n)) = _
  rw [← ModuleCat.comp_apply, ← hc, he]
  exact top_integralSingularChainMap_boundaryDesc_simplexBoundaryChain n f h

end scope_SimplexBoundaryChain_1

section scope_SimplexBoundaryChain_2
open DifferentialGeometry DifferentialGeometry.Topology

universe u

private def p_SimplexBoundaryChain_simplexBoundaryAmbientInclusion (n : ℕ) :
    C(ULift.{u} (Simplex.boundary (Fin (n + 3))),
      ULift.{u} (stdSimplex ℝ (Fin (n + 3)))) :=
  ⟨fun p => ULift.up p.down.val,
    continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)⟩

private theorem p_SimplexBoundaryChain_simplexBoundaryAmbientInclusion_injective (n : ℕ) :
    Function.Injective (p_SimplexBoundaryChain_simplexBoundaryAmbientInclusion.{u} n) := by
  intro p q h
  exact ULift.ext _ _ (Subtype.ext (ULift.up_inj.mp h))

private theorem p_SimplexBoundaryChain_simplexBoundaryChain_inclusion (n : ℕ) :
    (integralSingularChainMap (p_SimplexBoundaryChain_simplexBoundaryAmbientInclusion n)).f (n + 1)
      (top_simplexBoundaryChain.{u} n) =
        (integralSingularChains (ULift.{u} (stdSimplex ℝ (Fin (n + 3))))).d (n + 2) (n + 1)
          (integralSimplexChain (n + 2)
            ((integralSingularSimplexEquiv (n + 2) _).symm
              ⟨ULift.up, continuous_uliftUp⟩)) := by
  rw [top_simplexBoundaryChain, map_sum, integralSimplexChain_boundary]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, integralSimplexChain_map]
  congr 2

private theorem top_simplexBoundaryChain_boundary (n : ℕ) :
    (integralSingularChains (ULift.{u} (Simplex.boundary (Fin (n + 3))))).d (n + 1) n
      (top_simplexBoundaryChain n) = 0 := by
  let j := p_SimplexBoundaryChain_simplexBoundaryAmbientInclusion.{u} n
  have : Mono (TopCat.ofHom j) :=
    (TopCat.mono_iff_injective _).mpr (p_SimplexBoundaryChain_simplexBoundaryAmbientInclusion_injective n)
  have : Mono (integralSingularChainMap j) := inferInstanceAs (Mono
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integralSingularCoefficients).map
      (TopCat.ofHom j)))
  apply ((ModuleCat.mono_iff_injective ((integralSingularChainMap j).f n)).mp inferInstance)
  have hc := congrArg (fun k => k (top_simplexBoundaryChain.{u} n))
    ((integralSingularChainMap j).comm (n + 1) n)
  change (integralSingularChains _).d (n + 1) n
    ((integralSingularChainMap j).f (n + 1) (top_simplexBoundaryChain.{u} n)) =
      (integralSingularChainMap j).f n ((integralSingularChains _).d (n + 1) n
        (top_simplexBoundaryChain.{u} n)) at hc
  rw [← hc, map_zero]
  change (integralSingularChains _).d (n + 1) n
    ((integralSingularChainMap (p_SimplexBoundaryChain_simplexBoundaryAmbientInclusion n)).f (n + 1)
      (top_simplexBoundaryChain.{u} n)) = 0
  rw [p_SimplexBoundaryChain_simplexBoundaryChain_inclusion]
  exact congrArg (fun k => k (integralSimplexChain (n + 2)
    ((integralSingularSimplexEquiv (n + 2) _).symm ⟨ULift.up, continuous_uliftUp⟩)))
      ((integralSingularChains (ULift.{u} (stdSimplex ℝ (Fin (n + 3))))).d_comp_d
        (n + 2) (n + 1) n)

private theorem top_simplexBoundarySphereChain_boundary (n : ℕ) :
    (integralSingularChains (liftedHomotopySphere.{u} n)).d (n + 1) n
      (top_simplexBoundarySphereChain n) = 0 := by
  have hc := congrArg (fun k => k (top_simplexBoundaryChain.{u} n))
    ((integralSingularChainMap (top_simplexBoundarySphereMap n)).comm (n + 1) n)
  change (integralSingularChains _).d (n + 1) n
    ((integralSingularChainMap (top_simplexBoundarySphereMap n)).f (n + 1)
      (top_simplexBoundaryChain.{u} n)) =
      (integralSingularChainMap (top_simplexBoundarySphereMap n)).f n
        ((integralSingularChains _).d (n + 1) n (top_simplexBoundaryChain.{u} n)) at hc
  change (integralSingularChains _).d (n + 1) n
    ((integralSingularChainMap (top_simplexBoundarySphereMap n)).f (n + 1)
      (top_simplexBoundaryChain.{u} n)) = 0
  rw [hc, top_simplexBoundaryChain_boundary, map_zero]

end scope_SimplexBoundaryChain_2

section scope_SimplexBoundaryChain_3
open DifferentialGeometry DifferentialGeometry.Topology

universe u

private def top_simplexBoundarySphereClass (n : ℕ) :
    integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n) :=
  integralSingularCycleClass n (liftedHomotopySphere.{u} n)
    ⟨top_simplexBoundarySphereChain n, top_simplexBoundarySphereChain_boundary n⟩

end scope_SimplexBoundaryChain_3
end source_SimplexBoundaryChain

/- Source: DifferentialGeometry.Topology.Homology.TwoCycleRealization
SHA-256: 69d1bfa5b3b80da40679bba7e95c091bbc8f815ee3b603b5b70cb074ffea30ea
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TwoCycleRealization


open CategoryTheory AlgebraicTopology ContinuousMap Module
open scoped Simplicial Topology

section scope_TwoCycleRealization_1
open DifferentialGeometry DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private def top_integralSingularConeFaces (x : X) (σ : integralSingularSimplex 2 X) :
    Fin 4 → integralSingularSimplex 2 X :=
  Fin.cons σ fun i => integralSingularConeTriangle x
    ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)

private theorem top_integralSingularConeFaces_compatible (x : X) (σ : integralSingularSimplex 2 X)
    (i : Fin 4) (j : Fin 3) :
    (TopCat.toSSet.obj (TopCat.of X)).δ j (top_integralSingularConeFaces x σ i) =
      (TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
        (top_integralSingularConeFaces x σ (i.succAbove j)) := by
  have h0 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
      ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ 0
        ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) :=
    congrArg (fun f => f σ) ((TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ (show (0 : Fin 2) ≤ 0 by decide))
  have h1 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
      ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ 1
        ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) :=
    congrArg (fun f => f σ) ((TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ (show (0 : Fin 2) ≤ 1 by decide))
  have h2 : (TopCat.toSSet.obj (TopCat.of X)).δ 1
      ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ 1
        ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) :=
    congrArg (fun f => f σ) ((TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ (show (1 : Fin 2) ≤ 1 by decide))
  fin_cases i <;> fin_cases j
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 0 σ = (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))
    simp only [integralSingularConeTriangle_face_zero]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 1 σ = (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
    simp only [integralSingularConeTriangle_face_zero]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 2 σ = (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
    simp only [integralSingularConeTriangle_face_zero]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 0 σ
    simp only [integralSingularConeTriangle_face_zero]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
    simp only [integralSingularConeTriangle_face_one]
    rw [h0]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
    simp only [integralSingularConeTriangle_face_one,
      integralSingularConeTriangle_face_two]
    rw [h1]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 1 σ
    simp only [integralSingularConeTriangle_face_zero]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))
    simp only [integralSingularConeTriangle_face_one]
    rw [h0]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
    simp only [integralSingularConeTriangle_face_two]
    rw [h2]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 2 σ
    simp only [integralSingularConeTriangle_face_zero]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))
    simp only [integralSingularConeTriangle_face_one,
      integralSingularConeTriangle_face_two]
    rw [h1]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
    simp only [integralSingularConeTriangle_face_two]
    rw [h2]

private def p_TwoCycleRealization_integralSingularConeBoundaryMap (x : X) (σ : integralSingularSimplex 2 X) :
    C(DifferentialGeometry.Simplex.boundary (Fin 4), X) :=
  sx_boundaryDesc
    (fun i => integralSingularSimplexEquiv 2 X (top_integralSingularConeFaces x σ i)) fun i j p => by
      have h := congrArg (fun s => integralSingularSimplexEquiv 1 X s p)
        (top_integralSingularConeFaces_compatible x σ i j)
      change (TopCat.of X).toSSetObjEquiv _
        ((TopCat.toSSet.obj (TopCat.of X)).δ j (top_integralSingularConeFaces x σ i)) p =
        (TopCat.of X).toSSetObjEquiv _
          ((TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
            (top_integralSingularConeFaces x σ (i.succAbove j))) p at h
      rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply] at h
      exact h

private def top_integralSingularConeSphereMap (x : X) (σ : integralSingularSimplex 2 X) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X) :=
  (p_TwoCycleRealization_integralSingularConeBoundaryMap x σ).comp
    ⟨(DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm,
      (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm.continuous⟩
end scope_TwoCycleRealization_1
end source_TwoCycleRealization

/- Source: DifferentialGeometry.Topology.Homology.ConeSpherePairing
SHA-256: e2a9a8703262b0f6e0bfbc197705b28eb17925771066468727bd0bfba06e5563
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_ConeSpherePairing


open CategoryTheory AlgebraicTopology ContinuousMap
open scoped Simplicial

section scope_ConeSpherePairing_1
open DifferentialGeometry DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private def top_integralSingularConeSphereClass (x : X) (σ : integralSingularSimplex 2 X) :
    HomotopyGroup (Fin 2) X x :=
  (homotopyGroupFreeSphereEquiv 1 x).symm
    (ZerothHomotopy.mk (top_integralSingularConeSphereMap x σ))
end scope_ConeSpherePairing_1
end source_ConeSpherePairing

/- Source: DifferentialGeometry.Topology.Simplex.TriangleSphere
SHA-256: c903ba1fbbc05b9897a5ebbf0a45b93886c1bb48400b7edfe21ecb4c37e7b668
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TriangleSphere


open ContinuousMap

section scope_TriangleSphere_1
open DifferentialGeometry DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X]

private def sx_triangleSphereFaces (g : C(stdSimplex ℝ (Fin 3), X)) (x : X) :
    Fin 4 → C(stdSimplex ℝ (Fin 3), X) :=
  Fin.cons g (fun _ => ContinuousMap.const _ x)

private theorem sx_triangleSphereFaces_compatible (g : C(stdSimplex ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x)
    (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
    sx_triangleSphereFaces g x i (stdSimplex.map j.succAbove p) =
      sx_triangleSphereFaces g x (i.succAbove j)
        (stdSimplex.map (j.predAbove i).succAbove p) := by
  have h (k : Fin 3) : g (stdSimplex.map k.succAbove p) = x :=
    hg _ ⟨k, map_succAbove_apply_pivot k p⟩
  fin_cases i <;> fin_cases j <;> first
    | exact h _
    | exact (h _).symm
    | rfl

private def sx_triangleSphereMap (g : C(stdSimplex ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X) :=
  sx_boundarySphereDesc (sx_triangleSphereFaces g x) (sx_triangleSphereFaces_compatible g x hg)

end scope_TriangleSphere_1
end source_TriangleSphere

/- Source: DifferentialGeometry.Topology.Simplex.CubeParametrization
SHA-256: a9bf75107513525a5ee2c1ecb270e5410016fb2d300bf7b75e17ac68b0737c0d
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_CubeParametrization


open scoped unitInterval

section scope_CubeParametrization_1
open DifferentialGeometry DifferentialGeometry.Simplex

private def sx_triangleJoin : C(unitInterval × unitInterval, stdSimplex ℝ (Fin 3)) where
  toFun x := ⟨![1 - (x.1 : ℝ), (x.1 : ℝ) * (1 - (x.2 : ℝ)), (x.1 : ℝ) * (x.2 : ℝ)], by
    constructor
    · intro i
      have ha0 := x.1.2.1
      have ha1 := x.1.2.2
      have hb0 := x.2.2.1
      have hb1 := x.2.2.2
      fin_cases i <;> dsimp <;> positivity
    · simp [Fin.sum_univ_succ]
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

@[simp] private theorem sx_triangleJoin_zero (v : unitInterval) :
    sx_triangleJoin (0, v) = stdSimplex.vertex (0 : Fin 3) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [sx_triangleJoin]

@[simp] private theorem sx_triangleJoin_one (v : unitInterval) :
    sx_triangleJoin (1, v) = stdSimplex.map (0 : Fin 3).succAbove
      (stdSimplexHomeomorphUnitInterval.symm v) := by
  apply Subtype.ext
  funext i
  by_cases hi : i = 0
  · subst i
    rw [map_succAbove_apply_pivot]
    simp [sx_triangleJoin]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [map_succAbove_apply_image]
    fin_cases j <;> simp [sx_triangleJoin, stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc]

@[simp] private theorem sx_triangleJoin_second_zero (s : unitInterval) :
    sx_triangleJoin (s, 0) = stdSimplex.map (2 : Fin 3).succAbove
      (stdSimplexHomeomorphUnitInterval.symm s) := by
  apply Subtype.ext
  funext i
  by_cases hi : i = 2
  · subst i
    rw [map_succAbove_apply_pivot]
    simp [sx_triangleJoin]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [map_succAbove_apply_image]
    fin_cases j <;> simp [sx_triangleJoin, stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc,
      Fin.succAbove]

@[simp] private theorem sx_triangleJoin_second_one (s : unitInterval) :
    sx_triangleJoin (s, 1) = stdSimplex.map (1 : Fin 3).succAbove
      (stdSimplexHomeomorphUnitInterval.symm s) := by
  apply Subtype.ext
  funext i
  by_cases hi : i = 1
  · subst i
    rw [map_succAbove_apply_pivot]
    simp [sx_triangleJoin]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [map_succAbove_apply_image]
    fin_cases j <;> simp [sx_triangleJoin, stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc,
      Fin.succAbove]

private def sx_triangleJoinReverse : C(unitInterval × unitInterval, stdSimplex ℝ (Fin 3)) where
  toFun x := ⟨![(1 - (x.1 : ℝ)) * (1 - (x.2 : ℝ)),
      (1 - (x.1 : ℝ)) * (x.2 : ℝ), (x.1 : ℝ)], by
    constructor
    · intro i
      have ha0 := x.1.2.1
      have ha1 := x.1.2.2
      have hb0 := x.2.2.1
      have hb1 := x.2.2.2
      fin_cases i <;> dsimp <;> positivity
    · simp [Fin.sum_univ_succ]
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

private def sx_tetrahedronJoin : C(unitInterval × unitInterval × unitInterval, stdSimplex ℝ (Fin 4)) where
  toFun x := ⟨![(1 - (x.1 : ℝ)) * (1 - (x.2.1 : ℝ)),
      (1 - (x.1 : ℝ)) * (x.2.1 : ℝ), (x.1 : ℝ) * (1 - (x.2.2 : ℝ)),
      (x.1 : ℝ) * (x.2.2 : ℝ)], by
    constructor
    · intro i
      have ha0 := x.1.2.1
      have ha1 := x.1.2.2
      have hb0 := x.2.1.2.1
      have hb1 := x.2.1.2.2
      have hc0 := x.2.2.2.1
      have hc1 := x.2.2.2.2
      fin_cases i <;> dsimp <;> positivity
    · simp [Fin.sum_univ_succ]
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

@[simp] private theorem sx_tetrahedronJoin_zero (t u : unitInterval) :
    (sx_tetrahedronJoin (0, t, u)).val = ![1 - (t : ℝ), (t : ℝ), 0, 0] := by
  funext i
  fin_cases i <;> simp [sx_tetrahedronJoin]

@[simp] private theorem sx_tetrahedronJoin_one (t u : unitInterval) :
    (sx_tetrahedronJoin (1, t, u)).val = ![0, 0, 1 - (u : ℝ), (u : ℝ)] := by
  funext i
  fin_cases i <;> simp [sx_tetrahedronJoin]

@[simp] private theorem sx_tetrahedronJoin_middle_zero (s u : unitInterval) :
    sx_tetrahedronJoin (s, 0, u) = stdSimplex.map (1 : Fin 4).succAbove (sx_triangleJoin (s, u)) := by
  apply Subtype.ext
  funext i
  by_cases hi : i = 1
  · subst i
    rw [map_succAbove_apply_pivot]
    simp [sx_tetrahedronJoin]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [map_succAbove_apply_image]
    fin_cases j <;> simp [sx_tetrahedronJoin, sx_triangleJoin, Fin.succAbove]

@[simp] private theorem sx_tetrahedronJoin_middle_one (s u : unitInterval) :
    sx_tetrahedronJoin (s, 1, u) = stdSimplex.map (0 : Fin 4).succAbove (sx_triangleJoin (s, u)) := by
  apply Subtype.ext
  funext i
  by_cases hi : i = 0
  · subst i
    rw [map_succAbove_apply_pivot]
    simp [sx_tetrahedronJoin]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [map_succAbove_apply_image]
    fin_cases j <;> simp [sx_tetrahedronJoin, sx_triangleJoin, Fin.succAbove]

@[simp] private theorem sx_tetrahedronJoin_last_zero (s t : unitInterval) :
    sx_tetrahedronJoin (s, t, 0) = stdSimplex.map (3 : Fin 4).succAbove
      (sx_triangleJoinReverse (s, t)) := by
  apply Subtype.ext
  funext i
  by_cases hi : i = 3
  · subst i
    rw [map_succAbove_apply_pivot]
    simp [sx_tetrahedronJoin]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [map_succAbove_apply_image]
    fin_cases j <;> simp [sx_tetrahedronJoin, sx_triangleJoinReverse, Fin.succAbove]

@[simp] private theorem sx_tetrahedronJoin_last_one (s t : unitInterval) :
    sx_tetrahedronJoin (s, t, 1) = stdSimplex.map (2 : Fin 4).succAbove
      (sx_triangleJoinReverse (s, t)) := by
  apply Subtype.ext
  funext i
  by_cases hi : i = 2
  · subst i
    rw [map_succAbove_apply_pivot]
    simp [sx_tetrahedronJoin]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [map_succAbove_apply_image]
    fin_cases j <;> simp [sx_tetrahedronJoin, sx_triangleJoinReverse, Fin.succAbove]

end scope_CubeParametrization_1
end source_CubeParametrization

/- Source: DifferentialGeometry.Topology.Simplex.TriangleGenLoop
SHA-256: d47d5fb3002314ea6794f5260e1c3c85b5c5070be54d6696ef14368b6bca4609
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TriangleGenLoop


open Set ContinuousMap
open scoped unitInterval

section scope_TriangleGenLoop_1
open DifferentialGeometry DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X]

private def sx_triangleGenLoop (g : C(stdSimplex ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    GenLoop (Fin 2) X x :=
  ⟨⟨fun v => g (sx_triangleJoin (v 0, v 1)),
    g.continuous.comp (sx_triangleJoin.continuous.comp
      ((continuous_apply 0).prodMk (continuous_apply 1)))⟩, by
    rintro v ⟨i, hi⟩
    change g (sx_triangleJoin (v 0, v 1)) = x
    fin_cases i
    · rcases hi with hi | hi
      · rw [show v 0 = 0 from hi, sx_triangleJoin_zero]
        exact hg _ ⟨1, by simp⟩
      · rw [show v 0 = 1 from hi, sx_triangleJoin_one]
        exact hg _ ⟨0, map_succAbove_apply_pivot _ _⟩
    · rcases hi with hi | hi
      · rw [show v 1 = 0 from hi, sx_triangleJoin_second_zero]
        exact hg _ ⟨2, map_succAbove_apply_pivot _ _⟩
      · rw [show v 1 = 1 from hi, sx_triangleJoin_second_one]
        exact hg _ ⟨1, map_succAbove_apply_pivot _ _⟩⟩

@[simp] private theorem sx_triangleGenLoop_apply (g : C(stdSimplex ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) (v : Fin 2 → unitInterval) :
    sx_triangleGenLoop g x hg v = g (sx_triangleJoin (v 0, v 1)) := rfl

end scope_TriangleGenLoop_1
end source_TriangleGenLoop

/- Source: DifferentialGeometry.Topology.Simplex.TriangleCubeSphere
SHA-256: 985c17cd21539cc5b18413bad66f8cf09d31752c3644cec933302007810074e7
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TriangleCubeSphere


open scoped unitInterval

section scope_TriangleCubeSphere_1
open DifferentialGeometry DifferentialGeometry.Simplex

private theorem sx_triangleJoin_surjective : Function.Surjective sx_triangleJoin := by
  intro p
  have hp0 := p.property.1 0
  have hp1 := p.property.1 1
  have hp2 := p.property.1 2
  have hsum : p.val 0 + p.val 1 + p.val 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using p.property.2
  by_cases hzero : p.val 1 + p.val 2 = 0
  · refine ⟨(0, 0), ?_⟩
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [sx_triangleJoin] <;> linarith
  · have hpos : 0 < p.val 1 + p.val 2 := lt_of_le_of_ne (add_nonneg hp1 hp2) (Ne.symm hzero)
    let s : unitInterval := ⟨p.val 1 + p.val 2, add_nonneg hp1 hp2, by linarith⟩
    let t : unitInterval := ⟨p.val 2 / (p.val 1 + p.val 2), div_nonneg hp2 hpos.le,
      (div_le_one hpos).2 (by linarith)⟩
    refine ⟨(s, t), ?_⟩
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [sx_triangleJoin, s]
      linarith
    · change (p.val 1 + p.val 2) * (1 - p.val 2 / (p.val 1 + p.val 2)) = p.val 1
      field_simp
      ring
    · change (p.val 1 + p.val 2) * (p.val 2 / (p.val 1 + p.val 2)) = p.val 2
      field_simp

private theorem sx_triangleJoin_eq_iff (p q : unitInterval × unitInterval) :
    sx_triangleJoin p = sx_triangleJoin q ↔ p = q ∨ p.1 = 0 ∧ q.1 = 0 := by
  constructor
  · intro h
    have hfirst : (p.1 : ℝ) = q.1 := by
      have hh := congrArg (fun z : stdSimplex ℝ (Fin 3) => z.val 0) h
      simp only [sx_triangleJoin, ContinuousMap.coe_mk, Matrix.cons_val_zero] at hh
      linarith
    have hs : p.1 = q.1 := Subtype.ext hfirst
    by_cases hp : p.1 = 0
    · exact Or.inr ⟨hp, hs ▸ hp⟩
    · left
      refine Prod.ext hs ?_
      apply Subtype.ext
      have hmul := congrArg (fun z : stdSimplex ℝ (Fin 3) => z.val 2) h
      simp only [sx_triangleJoin, ContinuousMap.coe_mk, Matrix.cons_val_two, hfirst] at hmul
      exact (mul_left_cancel₀ (show (q.1 : ℝ) ≠ 0 from fun hh => hp (hs.trans (Subtype.ext hh)))) hmul
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · rcases p with ⟨s, t⟩
      rcases q with ⟨u, v⟩
      simp only at hp hq
      subst s
      subst u
      simp

private theorem sx_isQuotientMap_triangleJoin : _root_.Topology.IsQuotientMap sx_triangleJoin :=
  .of_surjective_continuous sx_triangleJoin_surjective sx_triangleJoin.continuous

private theorem sx_triangleJoin_mem_boundary_iff (p : unitInterval × unitInterval) :
    sx_triangleJoin p ∈ boundary (Fin 3) ↔ ![p.1, p.2] ∈ Cube.boundary (Fin 2) := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · refine ⟨0, Or.inr ?_⟩
      change p.1 = 1
      apply Subtype.ext
      change 1 - (p.1 : ℝ) = 0 at hi
      change (p.1 : ℝ) = 1
      linarith
    · change (p.1 : ℝ) * (1 - (p.2 : ℝ)) = 0 at hi
      rcases mul_eq_zero.mp hi with hs | ht
      · exact ⟨0, Or.inl (Subtype.ext hs)⟩
      · refine ⟨1, Or.inr ?_⟩
        change p.2 = 1
        apply Subtype.ext
        change (p.2 : ℝ) = 1
        linarith
    · change (p.1 : ℝ) * (p.2 : ℝ) = 0 at hi
      rcases mul_eq_zero.mp hi with hs | ht
      · exact ⟨0, Or.inl (Subtype.ext hs)⟩
      · exact ⟨1, Or.inl (Subtype.ext ht)⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · change p.1 = 0 ∨ p.1 = 1 at hi
      rcases hi with hs | hs
      · exact ⟨2, by simp [sx_triangleJoin, hs]⟩
      · exact ⟨0, by simp [sx_triangleJoin, hs]⟩
    · change p.2 = 0 ∨ p.2 = 1 at hi
      rcases hi with ht | ht
      · exact ⟨2, by simp [sx_triangleJoin, ht]⟩
      · exact ⟨1, by simp [sx_triangleJoin, ht]⟩

private def p_TriangleCubeSphere_squareSphereProjection :
    C(unitInterval × unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun p := Topology.cubeSphereProjection 1 ![p.1, p.2]
  continuous_toFun := by
    apply Continuous.comp (Topology.cubeSphereProjection 1).continuous
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

private theorem p_TriangleCubeSphere_squareSphereProjection_factors :
    Function.FactorsThrough p_TriangleCubeSphere_squareSphereProjection sx_triangleJoin := by
  intro p q h
  rcases (sx_triangleJoin_eq_iff p q).mp h with heq | ⟨hp, hq⟩
  · rw [heq]
  · change Topology.cubeSphereProjection 1 ![p.1, p.2] =
        Topology.cubeSphereProjection 1 ![q.1, q.2]
    rw [Topology.cubeSphereProjection_boundary 1 _ ⟨0, Or.inl hp⟩,
      Topology.cubeSphereProjection_boundary 1 _ ⟨0, Or.inl hq⟩]

private def sx_triangleCubeSphereMap :
    C(stdSimplex ℝ (Fin 3), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  sx_isQuotientMap_triangleJoin.lift p_TriangleCubeSphere_squareSphereProjection p_TriangleCubeSphere_squareSphereProjection_factors

@[simp] private theorem sx_triangleCubeSphereMap_triangleJoin (p : unitInterval × unitInterval) :
    sx_triangleCubeSphereMap (sx_triangleJoin p) = Topology.cubeSphereProjection 1 ![p.1, p.2] := by
  exact congrArg (fun f : C(unitInterval × unitInterval,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => f p)
    (sx_isQuotientMap_triangleJoin.lift_comp p_TriangleCubeSphere_squareSphereProjection p_TriangleCubeSphere_squareSphereProjection_factors)

private theorem sx_triangleCubeSphereMap_boundary (p : stdSimplex ℝ (Fin 3))
    (hp : p ∈ boundary (Fin 3)) : sx_triangleCubeSphereMap p = Topology.cubeSphereBasepoint 1 := by
  obtain ⟨q, rfl⟩ := sx_triangleJoin_surjective p
  rw [sx_triangleCubeSphereMap_triangleJoin]
  exact Topology.cubeSphereProjection_boundary 1 _ ((sx_triangleJoin_mem_boundary_iff q).mp hp)

end scope_TriangleCubeSphere_1
end source_TriangleCubeSphere

/- Source: DifferentialGeometry.Topology.Homotopy.SpherePrecomposition
SHA-256: cc95fb32b5666d310903988c821184d073bd28d5bfe1cc3f18b73af38e74eb43
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_SpherePrecomposition


open ContinuousMap

section scope_SpherePrecomposition_1
open DifferentialGeometry DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

private def top_freeSpherePrecompose (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    ZerothHomotopy C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X) →
      ZerothHomotopy C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X) :=
  ZerothHomotopy.lift (fun g => ZerothHomotopy.mk (g.comp f))
    (fun {_ _} p => ZerothHomotopy.sound (p.map (continuous_precomp f)))

@[simp] private theorem top_freeSpherePrecompose_mk (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))
    (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X)) :
    top_freeSpherePrecompose n f (ZerothHomotopy.mk g) = ZerothHomotopy.mk (g.comp f) := rfl

private theorem top_freeSpherePrecompose_eq_of_homotopic (n : ℕ)
    {f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
    (h : f.Homotopic g) : top_freeSpherePrecompose (X := X) n f = top_freeSpherePrecompose n g := by
  funext a
  induction a using ZerothHomotopy.rec with
  | mk a =>
    apply Quotient.sound
    apply (homotopic_iff_joined _ _).mp
    exact (ContinuousMap.Homotopic.refl a).comp h

private def top_homotopyGroupSpherePrecompose [SimplyConnectedSpace X] (n : ℕ) (x : X)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    HomotopyGroup (Fin (n + 1)) X x → HomotopyGroup (Fin (n + 1)) X x :=
  fun a => (homotopyGroupFreeSphereEquiv n x).symm
    (top_freeSpherePrecompose n f (homotopyGroupToFreeSphere n x a))

private theorem top_homotopyGroupSpherePrecompose_eq_of_homotopic [SimplyConnectedSpace X] (n : ℕ) (x : X)
    {f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)} (h : f.Homotopic g) :
    top_homotopyGroupSpherePrecompose n x f = top_homotopyGroupSpherePrecompose n x g := by
  unfold top_homotopyGroupSpherePrecompose
  rw [top_freeSpherePrecompose_eq_of_homotopic n h]

private theorem top_homotopyGroupSpherePrecompose_one [SimplyConnectedSpace X] (n : ℕ) (x : X)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    top_homotopyGroupSpherePrecompose n x f 1 = 1 := by
  apply (homotopyGroupFreeSphereEquiv n x).injective
  change homotopyGroupFreeSphereEquiv n x ((homotopyGroupFreeSphereEquiv n x).symm _) = _
  rw [Equiv.apply_symm_apply]
  change top_freeSpherePrecompose n f (homotopyGroupToFreeSphere n x 1) =
    homotopyGroupToFreeSphere n x 1
  rw [homotopyGroupToFreeSphere_one, top_freeSpherePrecompose_mk]
  rfl

private theorem top_homotopyGroupSpherePrecompose_id [SimplyConnectedSpace X] (n : ℕ) (x : X) :
    top_homotopyGroupSpherePrecompose n x (ContinuousMap.id _) = id := by
  funext a
  change (homotopyGroupFreeSphereEquiv n x).symm
    (top_freeSpherePrecompose n (ContinuousMap.id _) (homotopyGroupFreeSphereEquiv n x a)) = a
  have h : top_freeSpherePrecompose (X := X) n (ContinuousMap.id _) = id := by
    funext c
    induction c using ZerothHomotopy.rec with
    | mk c => rfl
  rw [h]
  exact (homotopyGroupFreeSphereEquiv n x).symm_apply_apply a

end scope_SpherePrecomposition_1
section scope_SpherePrecomposition_2
open DifferentialGeometry DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

private theorem top_freeSpherePrecompose_comp (n : ℕ)
    (f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    top_freeSpherePrecompose (X := X) n (g.comp f) =
      top_freeSpherePrecompose n f ∘ top_freeSpherePrecompose n g := by
  funext a
  induction a using ZerothHomotopy.rec with
  | mk a => rfl

private theorem top_homotopyGroupSpherePrecompose_comp [SimplyConnectedSpace X] (n : ℕ) (x : X)
    (f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    top_homotopyGroupSpherePrecompose n x (g.comp f) =
      top_homotopyGroupSpherePrecompose n x f ∘ top_homotopyGroupSpherePrecompose n x g := by
  funext a
  unfold top_homotopyGroupSpherePrecompose
  change (homotopyGroupFreeSphereEquiv n x).symm _ =
    (homotopyGroupFreeSphereEquiv n x).symm
      (top_freeSpherePrecompose n f ((homotopyGroupFreeSphereEquiv n x)
        ((homotopyGroupFreeSphereEquiv n x).symm _)))
  rw [Equiv.apply_symm_apply, top_freeSpherePrecompose_comp]
  rfl

private theorem top_homotopyGroupSpherePrecompose_homotopyEquiv [SimplyConnectedSpace X]
    (n : ℕ) (x : X)
    (e : ContinuousMap.HomotopyEquiv
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    Function.Bijective (top_homotopyGroupSpherePrecompose n x e.toFun) := by
  let T := top_homotopyGroupSpherePrecompose n x e.toFun
  let S := top_homotopyGroupSpherePrecompose n x e.invFun
  have hleft : T ∘ S = id := by
    dsimp [T, S]
    rw [← top_homotopyGroupSpherePrecompose_comp,
      top_homotopyGroupSpherePrecompose_eq_of_homotopic n x e.left_inv,
      top_homotopyGroupSpherePrecompose_id]
  have hright : S ∘ T = id := by
    dsimp [T, S]
    rw [← top_homotopyGroupSpherePrecompose_comp,
      top_homotopyGroupSpherePrecompose_eq_of_homotopic n x e.right_inv,
      top_homotopyGroupSpherePrecompose_id]
  exact ⟨(show Function.LeftInverse S T from congrFun hright).injective,
    (show Function.RightInverse S T from congrFun hleft).surjective⟩

end scope_SpherePrecomposition_2
end source_SpherePrecomposition

/- Source: DifferentialGeometry.Topology.Simplex.VertexContraction
SHA-256: 06e70b9076545184085305e42332237263d006371e5ef343167798cb8858f9a2
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_VertexContraction


section scope_VertexContraction_1
open DifferentialGeometry DifferentialGeometry.Simplex

variable {I J : Type*} [Fintype I] [Fintype J]

private def sx_vertexContraction [DecidableEq I] (i : I) :
    C(unitInterval × stdSimplex ℝ I, stdSimplex ℝ I) := by
  exact ⟨fun z => ⟨(1 - (z.1 : ℝ)) • z.2.val + (z.1 : ℝ) • (stdSimplex.vertex (S := ℝ) i).val,
    convex_stdSimplex ℝ I z.2.property (stdSimplex.vertex (S := ℝ) i).property
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)⟩, by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)⟩

private theorem sx_vertexContraction_apply [DecidableEq I] (i : I) (t : unitInterval) (q : stdSimplex ℝ I) (j : I) :
    (sx_vertexContraction i (t, q)).val j =
      (1 - (t : ℝ)) * q.val j + (t : ℝ) * if i = j then 1 else 0 := by
  simp [sx_vertexContraction, Pi.single_apply, eq_comm]

@[simp] private theorem sx_vertexContraction_zero [DecidableEq I] (i : I) (q : stdSimplex ℝ I) :
    sx_vertexContraction i (0, q) = q := by
  apply Subtype.ext
  simp [sx_vertexContraction]

@[simp] private theorem sx_vertexContraction_one [DecidableEq I] (i : I) (q : stdSimplex ℝ I) :
    sx_vertexContraction i (1, q) = stdSimplex.vertex (S := ℝ) i := by
  apply Subtype.ext
  simp [sx_vertexContraction]

@[simp] private theorem sx_vertexContraction_vertex [DecidableEq I] (i : I) (t : unitInterval) :
    sx_vertexContraction i (t, stdSimplex.vertex (S := ℝ) i) = stdSimplex.vertex (S := ℝ) i := by
  apply Subtype.ext
  funext j
  by_cases h : i = j <;> simp [sx_vertexContraction, h]

private theorem sx_vertexContraction_map [DecidableEq I] [DecidableEq J] (f : I → J) (i : I) (t : unitInterval)
    (q : stdSimplex ℝ I) :
    sx_vertexContraction (f i) (t, stdSimplex.map f q) =
      stdSimplex.map f (sx_vertexContraction i (t, q)) := by
  apply Subtype.ext
  change (1 - (t : ℝ)) • FunOnFinite.linearMap ℝ ℝ f q.val +
      (t : ℝ) • (stdSimplex.vertex (S := ℝ) (f i)).val =
      FunOnFinite.linearMap ℝ ℝ f
        ((1 - (t : ℝ)) • q.val + (t : ℝ) • (stdSimplex.vertex (S := ℝ) i).val)
  rw [map_add, map_smul, map_smul]
  have h := congrArg Subtype.val (stdSimplex.map_vertex (S := ℝ) f i)
  exact congrArg (fun v => (1 - (t : ℝ)) • FunOnFinite.linearMap ℝ ℝ f q.val +
    (t : ℝ) • v) h.symm

end scope_VertexContraction_1
end source_VertexContraction

/- Source: DifferentialGeometry.Topology.Homotopy.BallHomotopyExtension
SHA-256: 5af0b92724f49af665b6a3de2543f90f97cacf0a096d3cc38654bdf4c33e4758
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_BallHomotopyExtension


open Set Metric

section scope_BallHomotopyExtension_1
open DifferentialGeometry DifferentialGeometry.Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

private theorem top_exists_continuous_ball_homotopy_extension
    (f : C(closedBall (0 : E) 1, X))
    (H : C(unitInterval × sphere (0 : E) 1, X))
    (hH : ∀ x : sphere (0 : E) 1, H (0, x) = f ⟨x.val, sphere_subset_closedBall x.property⟩) :
    ∃ F : C(unitInterval × closedBall (0 : E) 1, X),
      (∀ x, F (0, x) = f x) ∧
      ∀ t (x : sphere (0 : E) 1), F (t, ⟨x.val, sphere_subset_closedBall x.property⟩) = H (t, x) := by
  let P := unitInterval × closedBall (0 : E) 1
  let S : Bool → Set P := fun b => if b then {z | 1 - z.1.val / 2 ≤ ‖(z.2 : E)‖}
    else {z | ‖(z.2 : E)‖ ≤ 1 - z.1.val / 2}
  let φ : ∀ b, C(S b, X) := fun b => by
    cases b
    · exact ⟨fun z => f (ballPrismRetract z.val).2,
        f.continuous.comp ((continuous_ballPrismRetract (E := E)).snd.comp continuous_subtype_val)⟩
    · exact ⟨fun z => H ((ballPrismRetract z.val).1,
        ⟨((ballPrismRetract z.val).2 : E), ballPrismRetract_position_sphere z.val z.property⟩), by
        apply H.continuous.comp
        exact (((continuous_ballPrismRetract (E := E)).fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk
            (continuous_subtype_val.comp
              ((continuous_ballPrismRetract (E := E)).snd.comp continuous_subtype_val)) _))⟩
  have hφ : ∀ (i j : Bool) (z : P) (hi : z ∈ S i) (hj : z ∈ S j),
      φ i ⟨z, hi⟩ = φ j ⟨z, hj⟩ := by
    intro i j z hi hj
    cases i <;> cases j
    · rfl
    · change f (ballPrismRetract z).2 = H ((ballPrismRetract z).1, _)
      rw [ballPrismRetract_time_zero z hi]
      exact (hH ⟨((ballPrismRetract z).2 : E), ballPrismRetract_position_sphere z hj⟩).symm
    · change H ((ballPrismRetract z).1, _) = f (ballPrismRetract z).2
      rw [ballPrismRetract_time_zero z hj]
      exact hH ⟨((ballPrismRetract z).2 : E), ballPrismRetract_position_sphere z hi⟩
    · rfl
  have hcov : ⋃ b, S b = univ := by
    apply eq_univ_of_forall
    intro z
    rcases le_total ‖(z.2 : E)‖ (1 - z.1.val / 2) with h | h
    · exact mem_iUnion.mpr ⟨false, h⟩
    · exact mem_iUnion.mpr ⟨true, h⟩
  have hclosed : ∀ b, IsClosed (S b) := by
    intro b
    cases b <;> apply isClosed_le
    · exact continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
    · exact continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
    · exact continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
    · exact continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
  let F := ContinuousMap.liftClosedCover S φ hφ hcov hclosed (locallyFinite_of_finite _)
  refine ⟨F, ?_, ?_⟩
  · intro x
    have hx : (0, x) ∈ S false := by
      change ‖(x : E)‖ ≤ 1 - (0 : ℝ) / 2
      simpa only [zero_div, sub_zero, mem_closedBall, dist_zero_right] using x.property
    have hf := ContinuousMap.liftClosedCover_coe (S := S) (φ := φ)
      (hφ := hφ) (hcov := hcov) (hclosed := hclosed)
      (hfinite := locallyFinite_of_finite _) (i := false) ⟨(0, x), hx⟩
    change F (0, x) = f (ballPrismRetract (0, x)).2 at hf
    simpa only [ballPrismRetract_bottom] using hf
  · intro t x
    have hx : (t, (⟨x.val, sphere_subset_closedBall x.property⟩ : closedBall (0 : E) 1)) ∈ S true := by
      change 1 - t.val / 2 ≤ ‖x.val‖
      rw [mem_sphere_zero_iff_norm.mp x.property]
      linarith [t.property.1]
    have hf := ContinuousMap.liftClosedCover_coe (S := S) (φ := φ)
      (hφ := hφ) (hcov := hcov) (hclosed := hclosed)
      (hfinite := locallyFinite_of_finite _) (i := true) ⟨_, hx⟩
    change F (t, _) = H ((ballPrismRetract (t, _)).1, _) at hf
    have hr := ballPrismRetract_side t
      (⟨x.val, sphere_subset_closedBall x.property⟩ : closedBall (0 : E) 1) x.property
    apply hf.trans
    apply congrArg H
    apply Prod.ext
    · exact congrArg (fun z : unitInterval × closedBall (0 : E) 1 => z.1) hr
    · apply Subtype.ext
      exact congrArg (fun z : unitInterval × closedBall (0 : E) 1 => (z.2 : E)) hr

end scope_BallHomotopyExtension_1
end source_BallHomotopyExtension

/- Source: DifferentialGeometry.Topology.Simplex.HomotopyExtension
SHA-256: 2e0eb53a7417fb712b7a866ae35f6741bf263b33f15eb0969005b260ff7a2898
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_HomotopyExtension


section scope_HomotopyExtension_1
open DifferentialGeometry DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X]

private theorem sx_exists_continuous_homotopy_extension (n : ℕ)
    (f : C(stdSimplex ℝ (Fin (n + 1)), X))
    (H : C(unitInterval × boundary (Fin (n + 1)), X))
    (hH : ∀ x : boundary (Fin (n + 1)), H (0, x) = f x.val) :
    ∃ F : C(unitInterval × stdSimplex ℝ (Fin (n + 1)), X),
      (∀ x, F (0, x) = f x) ∧
      ∀ t (x : boundary (Fin (n + 1))), F (t, x.val) = H (t, x) := by
  let e := stdSimplexNormedBoundarySphereHomeomorph
    (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ))
  let b := stdSimplexNormedBallHomeomorph
    (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ))
  let g : C(Metric.closedBall (0 : Fin n → ℝ) 1, X) :=
    f.comp ⟨b.symm, b.symm.continuous⟩
  let K : C(unitInterval × Metric.sphere (0 : Fin n → ℝ) 1, X) :=
    H.comp ⟨fun z => (z.1, e.symm z.2),
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩
  have hK : ∀ x : Metric.sphere (0 : Fin n → ℝ) 1,
      K (0, x) = g ⟨x.val, Metric.sphere_subset_closedBall x.property⟩ := by
    intro x
    exact hH (e.symm x)
  obtain ⟨G, hG, hside⟩ := top_exists_continuous_ball_homotopy_extension g K hK
  refine ⟨G.comp ⟨fun z => (z.1, b z.2),
    continuous_fst.prodMk (b.continuous.comp continuous_snd)⟩, ?_, ?_⟩
  · intro x
    change G (0, b x) = f x
    rw [hG]
    exact congrArg f (b.symm_apply_apply x)
  · intro t x
    have h := hside t (e x)
    change G (t, b x.val) = H (t, e.symm (e x)) at h
    change G (t, b x.val) = H (t, x)
    rw [e.symm_apply_apply] at h
    exact h

private theorem sx_exists_continuous_homotopy_extension_of_faces (n : ℕ)
    (f : C(stdSimplex ℝ (Fin (n + 3)), X))
    (H : Fin (n + 3) → C(unitInterval × stdSimplex ℝ (Fin (n + 2)), X))
    (hH : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (t : unitInterval) (p : stdSimplex ℝ (Fin (n + 1))),
      H i (t, stdSimplex.map j.succAbove p) =
        H (i.succAbove j) (t, stdSimplex.map (j.predAbove i).succAbove p))
    (h₀ : ∀ (i : Fin (n + 3)) (p : stdSimplex ℝ (Fin (n + 2))),
      H i (0, p) = f (stdSimplex.map i.succAbove p)) :
    ∃ F : C(unitInterval × stdSimplex ℝ (Fin (n + 3)), X),
      (∀ x, F (0, x) = f x) ∧
      ∀ (i : Fin (n + 3)) (t : unitInterval) (p : stdSimplex ℝ (Fin (n + 2))),
        F (t, stdSimplex.map i.succAbove p) = H i (t, p) := by
  let K (i : Fin (n + 3)) : C(stdSimplex ℝ (Fin (n + 2)), C(unitInterval, X)) :=
    ((H i).comp ContinuousMap.prodSwap).curry
  have hK : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      K i (stdSimplex.map j.succAbove p) =
        K (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p) := by
    intro i j p
    ext t
    exact hH i j t p
  let G : C(unitInterval × boundary (Fin (n + 3)), X) :=
    (sx_boundaryDesc K hK).uncurry.comp ContinuousMap.prodSwap
  have hface (i : Fin (n + 3)) (t : unitInterval)
      (p : stdSimplex ℝ (Fin (n + 2))) :
      G (t, ⟨stdSimplex.map i.succAbove p,
        ⟨i, map_succAbove_apply_pivot i p⟩⟩) = H i (t, p) := by
    change sx_boundaryDesc K hK ⟨stdSimplex.map i.succAbove p,
      ⟨i, map_succAbove_apply_pivot i p⟩⟩ t = H i (t, p)
    rw [sx_boundaryDesc_face]
    rfl
  have hG : ∀ x : boundary (Fin (n + 3)), G (0, x) = f x.val := by
    intro x
    obtain ⟨i, hi⟩ := x.property
    let p := faceDelete i ⟨x.val, hi⟩
    have hp : stdSimplex.map i.succAbove p = x.val :=
      congrArg Subtype.val (faceInsert_faceDelete i ⟨x.val, hi⟩)
    have hx : (⟨stdSimplex.map i.succAbove p,
        ⟨i, map_succAbove_apply_pivot i p⟩⟩ : boundary (Fin (n + 3))) = x :=
      Subtype.ext hp
    rw [← hx, hface, h₀]
  obtain ⟨F, hF, hside⟩ := sx_exists_continuous_homotopy_extension (n + 2) f G hG
  refine ⟨F, hF, ?_⟩
  intro i t p
  exact (hside t ⟨stdSimplex.map i.succAbove p,
    ⟨i, map_succAbove_apply_pivot i p⟩⟩).trans (hface i t p)

end scope_HomotopyExtension_1
end source_HomotopyExtension

/- Source: DifferentialGeometry.Topology.Simplex.TriangleSphereCollapse
SHA-256: 512eb2762e6c63af4356ce0918935981495b555335ca074e133af1056a978e9d
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TriangleSphereCollapse


open ContinuousMap

section scope_TriangleSphereCollapse_1
open DifferentialGeometry DifferentialGeometry.Simplex

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem sx_triangleSphereMap_natural (g : C(stdSimplex ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) (f : C(X, Y)) :
    sx_triangleSphereMap (f.comp g) (f x) (fun p hp => congrArg f (hg p hp)) =
      f.comp (sx_triangleSphereMap g x hg) := by
  ext z
  obtain ⟨p, rfl⟩ := (stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin 3) ℝ).symm).surjective z
  obtain ⟨i, hi⟩ := p.property
  let q := faceDelete i ⟨p.val, hi⟩
  have he : p = ⟨stdSimplex.map i.succAbove q,
      ⟨i, map_succAbove_apply_pivot i q⟩⟩ := by
    apply Subtype.ext
    exact (congrArg Subtype.val (faceInsert_faceDelete i ⟨p.val, hi⟩)).symm
  rw [he]
  change sx_boundarySphereDesc _ _ _ = f (sx_boundarySphereDesc _ _ _)
  rw [sx_boundarySphereDesc_face, sx_boundarySphereDesc_face]
  fin_cases i <;> rfl


private theorem sx_genLoopSphereHomeomorph_triangleGenLoop_comp (g : C(stdSimplex ℝ (Fin 3), X))
    (x : X) (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    (Topology.genLoopSphereHomeomorph 1 x (sx_triangleGenLoop g x hg)).val.comp
      sx_triangleCubeSphereMap = g := by
  ext p
  obtain ⟨q, rfl⟩ := sx_triangleJoin_surjective p
  rw [ContinuousMap.comp_apply, sx_triangleCubeSphereMap_triangleJoin,
    Topology.genLoopSphereHomeomorph_projection]
  rfl

private def sx_triangleSphereCollapse :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  sx_triangleSphereMap sx_triangleCubeSphereMap (Topology.cubeSphereBasepoint 1)
    sx_triangleCubeSphereMap_boundary

private theorem sx_triangleSphereMap_eq_comp_triangleSphereCollapse
    (g : C(stdSimplex ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    sx_triangleSphereMap g x hg =
      (Topology.genLoopSphereHomeomorph 1 x (sx_triangleGenLoop g x hg)).val.comp
        sx_triangleSphereCollapse := by
  let f := (Topology.genLoopSphereHomeomorph 1 x (sx_triangleGenLoop g x hg)).val
  have hfg : f.comp sx_triangleCubeSphereMap = g :=
    sx_genLoopSphereHomeomorph_triangleGenLoop_comp g x hg
  have hfx : f (Topology.cubeSphereBasepoint 1) = x :=
    (Topology.genLoopSphereHomeomorph 1 x (sx_triangleGenLoop g x hg)).property
  have h := sx_triangleSphereMap_natural sx_triangleCubeSphereMap (Topology.cubeSphereBasepoint 1)
    sx_triangleCubeSphereMap_boundary f
  simpa only [hfg, hfx, sx_triangleSphereCollapse] using h

end scope_TriangleSphereCollapse_1

section scope_TriangleSphereCollapse_2
open DifferentialGeometry DifferentialGeometry.Simplex

private def p_TriangleSphereCollapse_inactiveDisk : Set (boundary (Fin 4)) :=
  {p | ∃ j : Fin 4, j ≠ 0 ∧ p.val.val j = 0}

private theorem p_TriangleSphereCollapse_vertexContraction_mem_inactiveDisk (t : unitInterval) (q : p_TriangleSphereCollapse_inactiveDisk) :
    ∃ j : Fin 4, j ≠ 0 ∧ (sx_vertexContraction (0 : Fin 4) (t, q.1.1)).val j = 0 := by
  obtain ⟨j, hj, hz⟩ := q.2
  refine ⟨j, hj, ?_⟩
  rw [sx_vertexContraction_apply]
  simp [hz, Ne.symm hj]

private def p_TriangleSphereCollapse_inactiveDiskContraction :
    C(unitInterval × p_TriangleSphereCollapse_inactiveDisk, p_TriangleSphereCollapse_inactiveDisk) where
  toFun z :=
    ⟨⟨sx_vertexContraction (0 : Fin 4) (z.1, z.2.1.1), by
      obtain ⟨j, hj, hz⟩ := p_TriangleSphereCollapse_vertexContraction_mem_inactiveDisk z.1 z.2
      exact ⟨j, hz⟩⟩, p_TriangleSphereCollapse_vertexContraction_mem_inactiveDisk z.1 z.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (sx_vertexContraction (I := Fin 4) (0 : Fin 4)).continuous.comp
      (continuous_fst.prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))

private theorem p_TriangleSphereCollapse_inactiveDiskContraction_apply (t : unitInterval) (q : p_TriangleSphereCollapse_inactiveDisk) :
    (p_TriangleSphereCollapse_inactiveDiskContraction (t, q)).val.val = sx_vertexContraction (0 : Fin 4) (t, q.1.1) :=
  rfl

private def p_TriangleSphereCollapse_inactiveVertex0 : p_TriangleSphereCollapse_inactiveDisk :=
  ⟨⟨stdSimplex.vertex (S := ℝ) (0 : Fin 4), by
    exact ⟨1, by simp⟩⟩, by
    exact ⟨1, by decide, by simp⟩⟩

private theorem p_TriangleSphereCollapse_inactiveDiskContraction_zero (q : p_TriangleSphereCollapse_inactiveDisk) :
    p_TriangleSphereCollapse_inactiveDiskContraction (0, q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  exact sx_vertexContraction_zero (0 : Fin 4) q.1.1

private theorem p_TriangleSphereCollapse_inactiveDiskContraction_one (q : p_TriangleSphereCollapse_inactiveDisk) :
    p_TriangleSphereCollapse_inactiveDiskContraction (1, q) = p_TriangleSphereCollapse_inactiveVertex0 := by
  apply Subtype.ext
  apply Subtype.ext
  exact sx_vertexContraction_one (0 : Fin 4) q.1.1

private theorem p_TriangleSphereCollapse_inactiveDiskContraction_vertex (t : unitInterval) :
    p_TriangleSphereCollapse_inactiveDiskContraction (t, p_TriangleSphereCollapse_inactiveVertex0) = p_TriangleSphereCollapse_inactiveVertex0 := by
  apply Subtype.ext
  apply Subtype.ext
  exact sx_vertexContraction_vertex (0 : Fin 4) t

private def p_TriangleSphereCollapse_boundaryTriangleToInactive :
    C(boundary (Fin 3), p_TriangleSphereCollapse_inactiveDisk) where
  toFun q :=
    ⟨⟨stdSimplex.map (0 : Fin 4).succAbove q.1,
      ⟨0, map_succAbove_apply_pivot (0 : Fin 4) q.1⟩⟩, by
      obtain ⟨j, hz⟩ := q.2
      refine ⟨(0 : Fin 4).succAbove j, Fin.succAbove_ne _ _, ?_⟩
      rw [map_succAbove_apply_image]
      exact hz⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (stdSimplex.continuous_map (0 : Fin 4).succAbove).comp continuous_subtype_val

private def p_TriangleSphereCollapse_inactiveDiskBoundaryInclusion :
    C(p_TriangleSphereCollapse_inactiveDisk, boundary (Fin 4)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def p_TriangleSphereCollapse_boundaryTriangleContraction :
    C(unitInterval × boundary (Fin 3), boundary (Fin 4)) :=
  p_TriangleSphereCollapse_inactiveDiskBoundaryInclusion.comp
    (p_TriangleSphereCollapse_inactiveDiskContraction.comp
      (ContinuousMap.prodMap (ContinuousMap.id unitInterval) p_TriangleSphereCollapse_boundaryTriangleToInactive))

private theorem p_TriangleSphereCollapse_boundaryTriangleContraction_apply (t : unitInterval) (q : boundary (Fin 3)) :
    (p_TriangleSphereCollapse_boundaryTriangleContraction (t, q)).val =
      sx_vertexContraction (0 : Fin 4) (t, stdSimplex.map (0 : Fin 4).succAbove q.val) :=
  rfl

private theorem p_TriangleSphereCollapse_boundaryTriangleContraction_mem_inactiveDisk
    (t : unitInterval) (q : boundary (Fin 3)) :
    p_TriangleSphereCollapse_boundaryTriangleContraction (t, q) ∈ p_TriangleSphereCollapse_inactiveDisk :=
  (p_TriangleSphereCollapse_inactiveDiskContraction (t, p_TriangleSphereCollapse_boundaryTriangleToInactive q)).property

private theorem p_TriangleSphereCollapse_boundaryTriangleContraction_zero (q : boundary (Fin 3)) :
    p_TriangleSphereCollapse_boundaryTriangleContraction (0, q) =
      ⟨stdSimplex.map (0 : Fin 4).succAbove q.1,
        ⟨0, map_succAbove_apply_pivot (0 : Fin 4) q.1⟩⟩ := by
  apply Subtype.ext
  exact sx_vertexContraction_zero (0 : Fin 4) _

private theorem p_TriangleSphereCollapse_boundaryTriangleContraction_one (q : boundary (Fin 3)) :
    p_TriangleSphereCollapse_boundaryTriangleContraction (1, q) = p_TriangleSphereCollapse_inactiveVertex0.val := by
  apply Subtype.ext
  exact sx_vertexContraction_one (0 : Fin 4) _

private def p_TriangleSphereCollapse_tetrahedronFaceInclusion (i : Fin 4) :
    C(stdSimplex ℝ (Fin 3), boundary (Fin 4)) where
  toFun p := ⟨stdSimplex.map i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩
  continuous_toFun := (stdSimplex.continuous_map i.succAbove).subtype_mk _

private def p_TriangleSphereCollapse_inactiveFaceInclusion (i : Fin 4) (hi : i ≠ 0) :
    C(stdSimplex ℝ (Fin 3), p_TriangleSphereCollapse_inactiveDisk) where
  toFun p := ⟨p_TriangleSphereCollapse_tetrahedronFaceInclusion i p, ⟨i, hi, map_succAbove_apply_pivot i p⟩⟩
  continuous_toFun := (p_TriangleSphereCollapse_tetrahedronFaceInclusion i).continuous.subtype_mk _

private def p_TriangleSphereCollapse_inactiveFaceContraction (i : Fin 4) (hi : i ≠ 0) :
    C(unitInterval × stdSimplex ℝ (Fin 3), boundary (Fin 4)) :=
  p_TriangleSphereCollapse_inactiveDiskBoundaryInclusion.comp
    (p_TriangleSphereCollapse_inactiveDiskContraction.comp
      (ContinuousMap.prodMap (ContinuousMap.id unitInterval) (p_TriangleSphereCollapse_inactiveFaceInclusion i hi)))

private theorem p_TriangleSphereCollapse_exists_boundaryHomotopy_contraction_inactiveDisk :
    ∃ K : C(unitInterval × boundary (Fin 4), boundary (Fin 4)),
      (∀ p, K (0, p) = p) ∧
      (∀ (t : unitInterval) (p : boundary (Fin 4)), p ∈ p_TriangleSphereCollapse_inactiveDisk →
        (K (t, p)).val = sx_vertexContraction (0 : Fin 4) (t, p.val)) := by
  classical
  obtain ⟨F, hF, hside⟩ := sx_exists_continuous_homotopy_extension 2
    (p_TriangleSphereCollapse_tetrahedronFaceInclusion 0) p_TriangleSphereCollapse_boundaryTriangleContraction p_TriangleSphereCollapse_boundaryTriangleContraction_zero
  let L (i : Fin 4) : C(unitInterval × stdSimplex ℝ (Fin 3), boundary (Fin 4)) :=
    if hi : i = 0 then F else p_TriangleSphereCollapse_inactiveFaceContraction i hi
  have hL (i : Fin 4) (j : Fin 3) (t : unitInterval)
      (p : stdSimplex ℝ (Fin 2)) :
      (L i (t, stdSimplex.map j.succAbove p)).val =
        sx_vertexContraction (0 : Fin 4)
          (t, stdSimplex.map i.succAbove (stdSimplex.map j.succAbove p)) := by
    by_cases hi : i = 0
    · subst i
      simp only [L, dif_pos rfl]
      exact congrArg Subtype.val (hside t
        ⟨stdSimplex.map j.succAbove p, ⟨j, map_succAbove_apply_pivot j p⟩⟩)
    · simp only [L, dif_neg hi]
      rfl
  have hfaces (i : Fin 4) (j : Fin 3) (t : unitInterval)
      (p : stdSimplex ℝ (Fin 2)) :
      L i (t, stdSimplex.map j.succAbove p) =
        L (i.succAbove j) (t, stdSimplex.map (j.predAbove i).succAbove p) := by
    apply Subtype.ext
    rw [hL, hL]
    congr 2
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    congr 1
    funext k
    exact (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
  let G (i : Fin 4) : C(stdSimplex ℝ (Fin 3), C(unitInterval, boundary (Fin 4))) :=
    ((L i).comp ContinuousMap.prodSwap).curry
  have hG (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
      G i (stdSimplex.map j.succAbove p) =
        G (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p) := by
    apply ContinuousMap.ext
    intro t
    exact hfaces i j t p
  let K : C(unitInterval × boundary (Fin 4), boundary (Fin 4)) :=
    (sx_boundaryDesc G hG).uncurry.comp ContinuousMap.prodSwap
  have hK (i : Fin 4) (t : unitInterval) (p : stdSimplex ℝ (Fin 3)) :
      K (t, p_TriangleSphereCollapse_tetrahedronFaceInclusion i p) = L i (t, p) := by
    change sx_boundaryDesc G hG ⟨stdSimplex.map i.succAbove p,
      ⟨i, map_succAbove_apply_pivot i p⟩⟩ t = L i (t, p)
    rw [sx_boundaryDesc_face]
    rfl
  refine ⟨K, ?_, ?_⟩
  · intro p
    obtain ⟨i, hi⟩ := p.property
    let q := faceDelete i ⟨p.val, hi⟩
    have hq : p_TriangleSphereCollapse_tetrahedronFaceInclusion i q = p := by
      apply Subtype.ext
      change stdSimplex.map i.succAbove q = p.val
      exact congrArg (fun r : face i => r.val) (faceInsert_faceDelete i ⟨p.val, hi⟩)
    rw [← hq, hK]
    by_cases hi0 : i = 0
    · subst i
      exact hF q
    · simp only [L, dif_neg hi0]
      apply Subtype.ext
      exact sx_vertexContraction_zero (0 : Fin 4) _
  · intro t p hp
    obtain ⟨i, hi0, hi⟩ := hp
    let q := faceDelete i ⟨p.val, hi⟩
    have hq : p_TriangleSphereCollapse_tetrahedronFaceInclusion i q = p := by
      apply Subtype.ext
      change stdSimplex.map i.succAbove q = p.val
      exact congrArg (fun r : face i => r.val) (faceInsert_faceDelete i ⟨p.val, hi⟩)
    rw [← hq, hK]
    simp only [L, dif_neg hi0]
    rfl

private theorem p_TriangleSphereCollapse_exists_boundaryHomotopy_preserves_inactiveDisk :
    ∃ K : C(unitInterval × boundary (Fin 4), boundary (Fin 4)),
      (∀ p, K (0, p) = p) ∧
      (∀ p ∈ p_TriangleSphereCollapse_inactiveDisk, K (1, p) = p_TriangleSphereCollapse_inactiveVertex0.val) ∧
      ∀ (t : unitInterval) p, p ∈ p_TriangleSphereCollapse_inactiveDisk → K (t, p) ∈ p_TriangleSphereCollapse_inactiveDisk := by
  obtain ⟨K, hK0, hKA⟩ := p_TriangleSphereCollapse_exists_boundaryHomotopy_contraction_inactiveDisk
  refine ⟨K, hK0, ?_, ?_⟩
  · intro p hp
    apply Subtype.ext
    exact (hKA 1 p hp).trans (sx_vertexContraction_one (0 : Fin 4) p.val)
  · intro t p hp
    obtain ⟨j, hj, hz⟩ := p_TriangleSphereCollapse_vertexContraction_mem_inactiveDisk t ⟨p, hp⟩
    refine ⟨j, hj, ?_⟩
    rw [hKA t p hp]
    exact hz


private abbrev p_TriangleSphereCollapse_B := boundary (Fin 4)
private abbrev p_TriangleSphereCollapse_S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def p_TriangleSphereCollapse_vertexZero : p_TriangleSphereCollapse_B := ⟨stdSimplex.vertex (S := ℝ) 0, ⟨1, by simp⟩⟩

private def p_TriangleSphereCollapse_inactive : Set p_TriangleSphereCollapse_B := {p : p_TriangleSphereCollapse_B | ∃ j : Fin 4, j ≠ 0 ∧ p.val.val j = 0}

private def p_TriangleSphereCollapse_faceB (i : Fin 4) : C(stdSimplex ℝ (Fin 3), p_TriangleSphereCollapse_B) where
  toFun p := ⟨stdSimplex.map i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩
  continuous_toFun := (stdSimplex.continuous_map i.succAbove).subtype_mk _

private theorem p_TriangleSphereCollapse_face_zero_boundary (p : stdSimplex ℝ (Fin 3))
    (hp : p ∈ boundary (Fin 3)) : p_TriangleSphereCollapse_faceB 0 p ∈ p_TriangleSphereCollapse_inactive := by
  obtain ⟨j, hj⟩ := hp
  exact ⟨(0 : Fin 4).succAbove j, Fin.succAbove_ne _ _, by
    simpa only [p_TriangleSphereCollapse_faceB, ContinuousMap.coe_mk, map_succAbove_apply_image] using hj⟩

private theorem p_TriangleSphereCollapse_face_inactive (i : Fin 4) (hi : i ≠ 0) (p : stdSimplex ℝ (Fin 3)) :
    p_TriangleSphereCollapse_faceB i p ∈ p_TriangleSphereCollapse_inactive := ⟨i, hi, map_succAbove_apply_pivot i p⟩

private def p_TriangleSphereCollapse_collapseBoundary : C(p_TriangleSphereCollapse_B, p_TriangleSphereCollapse_S) :=
  sx_boundaryDesc (sx_triangleSphereFaces sx_triangleCubeSphereMap (Topology.cubeSphereBasepoint 1))
    (sx_triangleSphereFaces_compatible sx_triangleCubeSphereMap (Topology.cubeSphereBasepoint 1)
      sx_triangleCubeSphereMap_boundary)

private theorem p_TriangleSphereCollapse_collapseBoundary_face (i : Fin 4) (p : stdSimplex ℝ (Fin 3)) :
    p_TriangleSphereCollapse_collapseBoundary (p_TriangleSphereCollapse_faceB i p) =
      sx_triangleSphereFaces sx_triangleCubeSphereMap (Topology.cubeSphereBasepoint 1) i p :=
  sx_boundaryDesc_face _ _ i p

private theorem p_TriangleSphereCollapse_collapseBoundary_inactive (p : p_TriangleSphereCollapse_B) (hp : p ∈ p_TriangleSphereCollapse_inactive) :
    p_TriangleSphereCollapse_collapseBoundary p = Topology.cubeSphereBasepoint 1 := by
  obtain ⟨i, hi, hpi⟩ := hp
  let q := faceDelete i ⟨p.val, hpi⟩
  have he : p = p_TriangleSphereCollapse_faceB i q :=
    Subtype.ext (congrArg Subtype.val (faceInsert_faceDelete i ⟨p.val, hpi⟩)).symm
  rw [he, p_TriangleSphereCollapse_collapseBoundary_face]
  fin_cases i <;> first | contradiction | rfl

private theorem p_TriangleSphereCollapse_collapseBoundary_zero (p : stdSimplex ℝ (Fin 3)) :
    p_TriangleSphereCollapse_collapseBoundary (p_TriangleSphereCollapse_faceB 0 p) = sx_triangleCubeSphereMap p :=
  p_TriangleSphereCollapse_collapseBoundary_face 0 p

private theorem p_TriangleSphereCollapse_exists_collapseBoundary_homotopyEquiv
    (K : C(unitInterval × p_TriangleSphereCollapse_B, p_TriangleSphereCollapse_B))
    (hzero : ∀ p, K (0, p) = p)
    (hone : ∀ p ∈ p_TriangleSphereCollapse_inactive, K (1, p) = p_TriangleSphereCollapse_vertexZero)
    (hpres : ∀ t p, p ∈ p_TriangleSphereCollapse_inactive → K (t, p) ∈ p_TriangleSphereCollapse_inactive) :
    ∃ e : HomotopyEquiv p_TriangleSphereCollapse_B p_TriangleSphereCollapse_S, e.toFun = p_TriangleSphereCollapse_collapseBoundary := by
  let g : C(stdSimplex ℝ (Fin 3), p_TriangleSphereCollapse_B) :=
    K.comp ⟨fun p => (1, p_TriangleSphereCollapse_faceB 0 p), continuous_const.prodMk (p_TriangleSphereCollapse_faceB 0).continuous⟩
  have hg : ∀ p ∈ boundary (Fin 3), g p = p_TriangleSphereCollapse_vertexZero :=
    fun p hp => hone (p_TriangleSphereCollapse_faceB 0 p) (p_TriangleSphereCollapse_face_zero_boundary p hp)
  let R : C(p_TriangleSphereCollapse_S, p_TriangleSphereCollapse_B) :=
    (Topology.genLoopSphereHomeomorph 1 p_TriangleSphereCollapse_vertexZero (sx_triangleGenLoop g p_TriangleSphereCollapse_vertexZero hg)).val
  have hRg : R.comp sx_triangleCubeSphereMap = g :=
    sx_genLoopSphereHomeomorph_triangleGenLoop_comp g p_TriangleSphereCollapse_vertexZero hg
  have hRb : R (Topology.cubeSphereBasepoint 1) = p_TriangleSphereCollapse_vertexZero :=
    (Topology.genLoopSphereHomeomorph 1 p_TriangleSphereCollapse_vertexZero (sx_triangleGenLoop g p_TriangleSphereCollapse_vertexZero hg)).property
  have hRK (p : p_TriangleSphereCollapse_B) : R (p_TriangleSphereCollapse_collapseBoundary p) = K (1, p) := by
    obtain ⟨i, hi⟩ := p.property
    let q := faceDelete i ⟨p.val, hi⟩
    have he : p = p_TriangleSphereCollapse_faceB i q :=
      Subtype.ext (congrArg Subtype.val (faceInsert_faceDelete i ⟨p.val, hi⟩)).symm
    rw [he]
    by_cases h : i = 0
    · subst i
      rw [p_TriangleSphereCollapse_collapseBoundary_zero]
      exact congrArg (fun F : C(stdSimplex ℝ (Fin 3), p_TriangleSphereCollapse_B) => F q) hRg
    · rw [p_TriangleSphereCollapse_collapseBoundary_inactive _ (p_TriangleSphereCollapse_face_inactive i h q), hRb]
      exact (hone _ (p_TriangleSphereCollapse_face_inactive i h q)).symm
  have hleft : (R.comp p_TriangleSphereCollapse_collapseBoundary).Homotopic (ContinuousMap.id p_TriangleSphereCollapse_B) := by
    refine ⟨(show (ContinuousMap.id p_TriangleSphereCollapse_B).Homotopy (R.comp p_TriangleSphereCollapse_collapseBoundary) from ?_).symm⟩
    exact ⟨K, hzero, fun p => (hRK p).symm⟩
  let F : C(unitInterval × (Fin 2 → unitInterval), p_TriangleSphereCollapse_S) :=
    p_TriangleSphereCollapse_collapseBoundary.comp (K.comp ⟨fun z =>
      (z.1, p_TriangleSphereCollapse_faceB 0 (sx_triangleJoin (z.2 0, z.2 1))),
      continuous_fst.prodMk ((p_TriangleSphereCollapse_faceB 0).continuous.comp
        (sx_triangleJoin.continuous.comp
          (((continuous_apply 0).comp continuous_snd).prodMk
            ((continuous_apply 1).comp continuous_snd))))⟩)
  have hF : ∀ t v, v ∈ Cube.boundary (Fin 2) →
      F (t, v) = Topology.cubeSphereBasepoint 1 := by
    intro t v hv
    apply p_TriangleSphereCollapse_collapseBoundary_inactive
    apply hpres
    apply p_TriangleSphereCollapse_face_zero_boundary
    apply (sx_triangleJoin_mem_boundary_iff (v 0, v 1)).mpr
    have he : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    rwa [he]
  let Z : C(unitInterval, p_TriangleSphereCollapse_S) := ContinuousMap.const _ (Topology.cubeSphereBasepoint 1)
  have hright : (p_TriangleSphereCollapse_collapseBoundary.comp R).Homotopic (ContinuousMap.id p_TriangleSphereCollapse_S) := by
    refine ⟨(show (ContinuousMap.id p_TriangleSphereCollapse_S).Homotopy (p_TriangleSphereCollapse_collapseBoundary.comp R) from ?_).symm⟩
    refine {
      toFun := Topology.sphereFamilyDescendValue 1 F Z
      continuous_toFun := Topology.continuous_sphereFamilyDescendValue 1 F Z hF
      map_zero_left := ?_
      map_one_left := ?_ }
    · intro z
      obtain ⟨v, rfl⟩ := Topology.cubeSphereProjection_surjective 1 z
      rw [Topology.sphereFamilyDescendValue_projection 1 F Z hF]
      change p_TriangleSphereCollapse_collapseBoundary (K (0, p_TriangleSphereCollapse_faceB 0 (sx_triangleJoin (v 0, v 1)))) = _
      rw [hzero, p_TriangleSphereCollapse_collapseBoundary_zero, sx_triangleCubeSphereMap_triangleJoin]
      have he : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
      exact congrArg (Topology.cubeSphereProjection 1) he
    · intro z
      obtain ⟨v, rfl⟩ := Topology.cubeSphereProjection_surjective 1 z
      rw [Topology.sphereFamilyDescendValue_projection 1 F Z hF]
      change p_TriangleSphereCollapse_collapseBoundary (K (1, p_TriangleSphereCollapse_faceB 0 (sx_triangleJoin (v 0, v 1)))) = _
      rw [← hRK, p_TriangleSphereCollapse_collapseBoundary_zero, sx_triangleCubeSphereMap_triangleJoin]
      have he : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
      exact congrArg (fun w => p_TriangleSphereCollapse_collapseBoundary (R (Topology.cubeSphereProjection 1 w))) he
  exact ⟨⟨p_TriangleSphereCollapse_collapseBoundary, R, hleft, hright⟩, rfl⟩


private theorem p_TriangleSphereCollapse_exists_triangleSphereCollapse_homotopyEquiv_of_contraction
    (K : C(unitInterval × p_TriangleSphereCollapse_B, p_TriangleSphereCollapse_B))
    (hzero : ∀ p, K (0, p) = p)
    (hone : ∀ p ∈ p_TriangleSphereCollapse_inactive, K (1, p) = p_TriangleSphereCollapse_vertexZero)
    (hpres : ∀ t p, p ∈ p_TriangleSphereCollapse_inactive → K (t, p) ∈ p_TriangleSphereCollapse_inactive) :
    ∃ e : HomotopyEquiv p_TriangleSphereCollapse_S p_TriangleSphereCollapse_S, e.toFun = sx_triangleSphereCollapse := by
  obtain ⟨e, he⟩ := p_TriangleSphereCollapse_exists_collapseBoundary_homotopyEquiv K hzero hone hpres
  let b := stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
  refine ⟨b.symm.toHomotopyEquiv.trans e, ?_⟩
  change e.toFun.comp (⟨b.symm, b.symm.continuous⟩ : C(p_TriangleSphereCollapse_S, p_TriangleSphereCollapse_B)) = sx_triangleSphereCollapse
  rw [he]
  rfl


private theorem sx_triangleSphereCollapse_homotopyEquiv :
    ∃ e : ContinuousMap.HomotopyEquiv
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      e.toFun = sx_triangleSphereCollapse := by
  obtain ⟨K, hK0, hKA, hKpres⟩ := p_TriangleSphereCollapse_exists_boundaryHomotopy_preserves_inactiveDisk
  exact p_TriangleSphereCollapse_exists_triangleSphereCollapse_homotopyEquiv_of_contraction K hK0 hKA hKpres

end scope_TriangleSphereCollapse_2

section scope_TriangleSphereCollapse_3
open DifferentialGeometry DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]

private theorem sx_triangleSphereMap_class_eq_precompose
    (g : C(stdSimplex ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    (Topology.homotopyGroupFreeSphereEquiv 1 x).symm
      (ZerothHomotopy.mk (sx_triangleSphereMap g x hg)) =
      top_homotopyGroupSpherePrecompose 1 x sx_triangleSphereCollapse
        (⟦sx_triangleGenLoop g x hg⟧ : HomotopyGroup (Fin 2) X x) := by
  unfold top_homotopyGroupSpherePrecompose
  rw [Topology.homotopyGroupToFreeSphere_mk, top_freeSpherePrecompose_mk,
    sx_triangleSphereMap_eq_comp_triangleSphereCollapse]

end scope_TriangleSphereCollapse_3

section scope_TriangleSphereCollapse_4
open DifferentialGeometry DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]

private theorem sx_homotopyGroupSpherePrecompose_triangleSphereCollapse_bijective (x : X) :
    Function.Bijective (top_homotopyGroupSpherePrecompose 1 x sx_triangleSphereCollapse) := by
  obtain ⟨e, he⟩ := sx_triangleSphereCollapse_homotopyEquiv
  rw [← he]
  exact top_homotopyGroupSpherePrecompose_homotopyEquiv 1 x e

end scope_TriangleSphereCollapse_4
end source_TriangleSphereCollapse

/- Source: DifferentialGeometry.Topology.Homology.TriangleSpherePairing
SHA-256: 71100ff57655a8c047c57600dd70dde6f5fb7c6ad508a2dd696183b17c0f66f1
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TriangleSpherePairing


open ContinuousMap

section scope_TriangleSpherePairing_1
open DifferentialGeometry DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private def top_integralSingularTriangleSphereClass (x : X) (σ : integralSingularSimplex 2 X) :
    HomotopyGroup (Fin 2) X x :=
  Function.invFun
    (top_homotopyGroupSpherePrecompose 1 x sx_triangleSphereCollapse)
    (top_integralSingularConeSphereClass x σ)

private theorem top_homotopyGroupSpherePrecompose_integralSingularTriangleSphereClass
    (x : X) (σ : integralSingularSimplex 2 X) :
    top_homotopyGroupSpherePrecompose 1 x sx_triangleSphereCollapse
      (top_integralSingularTriangleSphereClass x σ) =
        top_integralSingularConeSphereClass x σ :=
  Function.rightInverse_invFun
    (sx_homotopyGroupSpherePrecompose_triangleSphereCollapse_bijective x).surjective _

private theorem top_integralSingularTriangleSphereClass_eq_triangleGenLoop
    (x : X) (σ : integralSingularSimplex 2 X)
    (g : C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x)
    (h : (top_integralSingularConeSphereMap x σ).Homotopic
      (sx_triangleSphereMap g x hg)) :
    top_integralSingularTriangleSphereClass x σ =
      (⟦sx_triangleGenLoop g x hg⟧ : HomotopyGroup (Fin 2) X x) := by
  apply (sx_homotopyGroupSpherePrecompose_triangleSphereCollapse_bijective x).injective
  rw [top_homotopyGroupSpherePrecompose_integralSingularTriangleSphereClass,
    ← sx_triangleSphereMap_class_eq_precompose]
  apply congrArg (homotopyGroupFreeSphereEquiv 1 x).symm
  exact Quotient.sound ((homotopic_iff_joined _ _).mp h)

end scope_TriangleSpherePairing_1
end source_TriangleSpherePairing

/- Source: DifferentialGeometry.Topology.Homology.ConeEdgeHomotopy
SHA-256: 0cc021d7eae7bca1ebc37f197592f1f16a2225050302125bb476f1e1e2bc646e
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_ConeEdgeHomotopy

open CategoryTheory AlgebraicTopology ContinuousMap
open scoped Simplicial Topology unitInterval
section scope_ConeEdgeHomotopy_1
open DifferentialGeometry DifferentialGeometry.Topology
universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private def top_integralSingularConeEdgeHomotopy (a : X) (sigma : integralSingularSimplex 1 X) :
    C(unitInterval × unitInterval, X) :=
  (integralSingularSimplexEquiv 2 X (integralSingularConeTriangle a sigma)).comp
    (sx_triangleJoin.comp ⟨fun z => (unitInterval.symm z.1, z.2), by fun_prop⟩)

private theorem top_integralSingularConeEdgeHomotopy_zero (a : X) (sigma : integralSingularSimplex 1 X)
    (v : unitInterval) :
    top_integralSingularConeEdgeHomotopy a sigma (0, v) =
      integralSimplexPath sigma v := by
  simp only [top_integralSingularConeEdgeHomotopy, ContinuousMap.comp_apply, ContinuousMap.coe_mk, unitInterval.symm_zero]
  change integralSingularSimplexEquiv 2 X (integralSingularConeTriangle a sigma)
      (sx_triangleJoin (1, v)) = _
  rw [sx_triangleJoin_one]
  change (TopCat.of X).toSSetObjEquiv _ (integralSingularConeTriangle a sigma)
      (stdSimplex.map (0 : Fin 3).succAbove (stdSimplexHomeomorphUnitInterval.symm v)) = _
  rw [← TopCat.toSSetObjEquiv_δ_apply]
  change integralSingularSimplexEquiv 1 X
      ((TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTriangle a sigma)) _ = _
  rw [integralSingularConeTriangle_face_zero]
  have h := integralPathSimplex_apply (integralSimplexPath sigma)
    (stdSimplexHomeomorphUnitInterval.symm v)
  rw [integralPathSimplex_simplexPath sigma, Homeomorph.apply_symm_apply] at h
  exact h

private theorem top_integralSingularConeEdgeHomotopy_left (a : X) (sigma : integralSingularSimplex 1 X)
    (t : unitInterval) :
    top_integralSingularConeEdgeHomotopy a sigma (t, 0) =
      PathConnectedSpace.somePath a
        (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma))
        (unitInterval.symm t) := by
  simp only [top_integralSingularConeEdgeHomotopy, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [sx_triangleJoin_second_zero]
  change (TopCat.of X).toSSetObjEquiv _ (integralSingularConeTriangle a sigma)
      (stdSimplex.map (2 : Fin 3).succAbove
        (stdSimplexHomeomorphUnitInterval.symm (unitInterval.symm t))) = _
  rw [← TopCat.toSSetObjEquiv_δ_apply]
  change integralSingularSimplexEquiv 1 X
      ((TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTriangle a sigma)) _ = _
  rw [integralSingularConeTriangle_face_two, integralPathSimplex_apply,
    Homeomorph.apply_symm_apply]

private theorem top_integralSingularConeEdgeHomotopy_right (a : X) (sigma : integralSingularSimplex 1 X)
    (t : unitInterval) :
    top_integralSingularConeEdgeHomotopy a sigma (t, 1) =
      PathConnectedSpace.somePath a
        (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma))
        (unitInterval.symm t) := by
  simp only [top_integralSingularConeEdgeHomotopy, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [sx_triangleJoin_second_one]
  change (TopCat.of X).toSSetObjEquiv _ (integralSingularConeTriangle a sigma)
      (stdSimplex.map (1 : Fin 3).succAbove
        (stdSimplexHomeomorphUnitInterval.symm (unitInterval.symm t))) = _
  rw [← TopCat.toSSetObjEquiv_δ_apply]
  change integralSingularSimplexEquiv 1 X
      ((TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTriangle a sigma)) _ = _
  rw [integralSingularConeTriangle_face_one, integralPathSimplex_apply,
    Homeomorph.apply_symm_apply]

private theorem top_integralSingularConeEdgeHomotopy_one (a : X) (sigma : integralSingularSimplex 1 X)
    (v : unitInterval) :
    top_integralSingularConeEdgeHomotopy a sigma (1, v) = a := by
  have h : top_integralSingularConeEdgeHomotopy a sigma (1, v) =
      top_integralSingularConeEdgeHomotopy a sigma (1, 0) := by
    simp only [top_integralSingularConeEdgeHomotopy, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      unitInterval.symm_one, sx_triangleJoin_zero]
  rw [h, top_integralSingularConeEdgeHomotopy_left, unitInterval.symm_one, Path.source]

end scope_ConeEdgeHomotopy_1

section scope_ConeEdgeHomotopy_2
open DifferentialGeometry DifferentialGeometry.Topology
open CategoryTheory AlgebraicTopology
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private theorem top_integralSingularConeEdgeHomotopy_boundary
    (x : X) (sigma : integralSingularSimplex 1 X)
    (p : stdSimplex ℝ (Fin 2)) (hp : p ∈ Simplex.boundary (Fin 2))
    (t : unitInterval) :
    top_integralSingularConeEdgeHomotopy x sigma (t, stdSimplexHomeomorphUnitInterval p) =
      PathConnectedSpace.somePath x (integralSingularSimplexEquiv 1 X sigma p)
        (unitInterval.symm t) := by
  have heval (v : unitInterval) : integralSimplexPath sigma v =
      integralSingularSimplexEquiv 1 X sigma (stdSimplexHomeomorphUnitInterval.symm v) := by
    have h := integralPathSimplex_apply (integralSimplexPath sigma)
      (stdSimplexHomeomorphUnitInterval.symm v)
    rw [integralPathSimplex_simplexPath, Homeomorph.apply_symm_apply] at h
    exact h.symm
  obtain ⟨i, hi⟩ := hp
  have hsum : p.val 0 + p.val 1 = 1 := by
    simpa only [Fin.sum_univ_two] using p.property.2
  fin_cases i
  · have he : stdSimplexHomeomorphUnitInterval p = 1 := by
      apply Subtype.ext
      change p.val 1 = 1
      have hz : p.val 0 = 0 := by simpa using hi
      linarith
    have heq : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma) =
        integralSingularSimplexEquiv 1 X sigma p := by
      have h := top_integralSingularConeEdgeHomotopy_zero x sigma 1
      rw [top_integralSingularConeEdgeHomotopy_right, unitInterval.symm_zero, Path.target] at h
      rw [h, heval]
      exact congrArg _ (stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr he.symm)
    rw [he, top_integralSingularConeEdgeHomotopy_right, heq]
  · have he : stdSimplexHomeomorphUnitInterval p = 0 := by
      apply Subtype.ext
      change p.val 1 = 0
      simpa using hi
    have heq : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma) =
        integralSingularSimplexEquiv 1 X sigma p := by
      have h := top_integralSingularConeEdgeHomotopy_zero x sigma 0
      rw [top_integralSingularConeEdgeHomotopy_left, unitInterval.symm_zero, Path.target] at h
      rw [h, heval]
      exact congrArg _ (stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr he.symm)
    rw [he, top_integralSingularConeEdgeHomotopy_left, heq]

end scope_ConeEdgeHomotopy_2
end source_ConeEdgeHomotopy

/- Source: DifferentialGeometry.Topology.Simplex.FaceCompatibility
SHA-256: 7960a0533280497f136c37897e6c231223844d957a1d925b249de71cde9151e9
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_FaceCompatibility

section scope_FaceCompatibility_1
open stdSimplex

variable {S : Type*} [Semiring S] [PartialOrder S] [IsOrderedRing S] {n : ℕ}

private theorem std_map_succAbove_map_succAbove (i : Fin (n + 2)) (j : Fin (n + 1))
    (p : stdSimplex S (Fin n)) :
    map i.succAbove (map j.succAbove p) =
      map (i.succAbove j).succAbove (map (j.predAbove i).succAbove p) := by
  rw [map_comp_apply, map_comp_apply]
  congr 1
  funext k
  exact (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm

end scope_FaceCompatibility_1

section scope_FaceCompatibility_2
open DifferentialGeometry DifferentialGeometry.Simplex

variable {n : ℕ}

private theorem sx_faceInsert_faceInsert_val (i : Fin (n + 3)) (j : Fin (n + 2))
    (p : stdSimplex ℝ (Fin (n + 1))) :
    (faceInsert i (faceInsert j p).val).val =
      (faceInsert (i.succAbove j) (faceInsert (j.predAbove i) p).val).val :=
  std_map_succAbove_map_succAbove i j p

private theorem sx_boundary_face_point_eq (i : Fin (n + 3)) (j : Fin (n + 2))
    (p : stdSimplex ℝ (Fin (n + 1))) :
    (⟨stdSimplex.map i.succAbove (stdSimplex.map j.succAbove p),
      ⟨i, map_succAbove_apply_pivot i _⟩⟩ : boundary (Fin (n + 3))) =
    ⟨stdSimplex.map (i.succAbove j).succAbove
      (stdSimplex.map (j.predAbove i).succAbove p),
      ⟨i.succAbove j, map_succAbove_apply_pivot (i.succAbove j) _⟩⟩ :=
  Subtype.ext (std_map_succAbove_map_succAbove i j p)

private theorem sx_face_restriction_compatibility {X : Type*}
    (f : Fin (n + 3) → stdSimplex ℝ (Fin (n + 2)) → X)
    (g : boundary (Fin (n + 3)) → X)
    (hf : ∀ (i : Fin (n + 3)) (q : stdSimplex ℝ (Fin (n + 2))),
      f i q = g ⟨stdSimplex.map i.succAbove q, ⟨i, map_succAbove_apply_pivot i q⟩⟩)
    (i : Fin (n + 3)) (j : Fin (n + 2)) (p : stdSimplex ℝ (Fin (n + 1))) :
    f i (stdSimplex.map j.succAbove p) =
      f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p) := by
  rw [hf, hf, sx_boundary_face_point_eq]

end scope_FaceCompatibility_2
end source_FaceCompatibility

/- Source: DifferentialGeometry.Topology.Simplex.TetrahedronOneSkeleton
SHA-256: 72e6e2b914481e127fe857e001d4b4924fd6cb58a6d3c1c3d5b6b6bc0f3e658d
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TetrahedronOneSkeleton


section scope_TetrahedronOneSkeleton_1
open DifferentialGeometry DifferentialGeometry.Simplex

open Set

private def sx_tetrahedronOneSkeleton : Set (stdSimplex ℝ (Fin 4)) :=
  {p | ∃ i j : Fin 4, i ≠ j ∧ p.val i = 0 ∧ p.val j = 0}

private theorem sx_map_succAbove_mem_tetrahedronOneSkeleton (i : Fin 4) (p : boundary (Fin 3)) :
    stdSimplex.map i.succAbove p.val ∈ sx_tetrahedronOneSkeleton := by
  obtain ⟨j, hj⟩ := p.property
  refine ⟨i, i.succAbove j, (Fin.succAbove_ne i j).symm,
    map_succAbove_apply_pivot i p.val, ?_⟩
  rw [map_succAbove_apply_image]
  exact hj

private def sx_faceBoundaryIntoTetrahedronOneSkeleton (i : Fin 4) : C(boundary (Fin 3), sx_tetrahedronOneSkeleton) :=
  ⟨fun p => ⟨stdSimplex.map i.succAbove p.val, sx_map_succAbove_mem_tetrahedronOneSkeleton i p⟩,
    ((stdSimplex.continuous_map i.succAbove).comp continuous_subtype_val).subtype_mk _⟩

@[simp] private theorem sx_faceBoundaryIntoTetrahedronOneSkeleton_val (i : Fin 4) (p : boundary (Fin 3)) :
    (sx_faceBoundaryIntoTetrahedronOneSkeleton i p).val = stdSimplex.map i.succAbove p.val := rfl

private theorem sx_faceBoundaryIntoTetrahedronOneSkeleton_edge (i : Fin 4) (j : Fin 3)
    (p : stdSimplex ℝ (Fin 2)) :
    sx_faceBoundaryIntoTetrahedronOneSkeleton i
        ⟨stdSimplex.map j.succAbove p, ⟨j, map_succAbove_apply_pivot j p⟩⟩ =
      sx_faceBoundaryIntoTetrahedronOneSkeleton (i.succAbove j)
        ⟨stdSimplex.map (j.predAbove i).succAbove p,
          ⟨j.predAbove i, map_succAbove_apply_pivot (j.predAbove i) p⟩⟩ :=
  Subtype.ext (std_map_succAbove_map_succAbove i j p)

private theorem sx_tetrahedronOneSkeleton_restriction_compatibility {X : Type*}
    (f : Fin 4 → stdSimplex ℝ (Fin 3) → X) (g : sx_tetrahedronOneSkeleton → X)
    (hf : ∀ (i : Fin 4) (q : boundary (Fin 3)),
      f i q.val = g (sx_faceBoundaryIntoTetrahedronOneSkeleton i q))
    (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
    f i (stdSimplex.map j.succAbove p) =
      f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p) := by
  have hl := hf i ⟨stdSimplex.map j.succAbove p, ⟨j, map_succAbove_apply_pivot j p⟩⟩
  have hr := hf (i.succAbove j)
    ⟨stdSimplex.map (j.predAbove i).succAbove p,
      ⟨j.predAbove i, map_succAbove_apply_pivot (j.predAbove i) p⟩⟩
  exact hl.trans ((congrArg g (sx_faceBoundaryIntoTetrahedronOneSkeleton_edge i j p)).trans hr.symm)

private theorem sx_exists_faceBoundaryIntoTetrahedronOneSkeleton_eq (p : sx_tetrahedronOneSkeleton) :
    ∃ (i : Fin 4) (q : boundary (Fin 3)), sx_faceBoundaryIntoTetrahedronOneSkeleton i q = p := by
  obtain ⟨i, j, hij, hi, hj⟩ := p.property
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let q := faceDelete i ⟨p.val, hi⟩
  have hq : q ∈ boundary (Fin 3) := ⟨j, hj⟩
  refine ⟨i, ⟨q, hq⟩, ?_⟩
  apply Subtype.ext
  change stdSimplex.map i.succAbove q = p.val
  exact congrArg (fun z : face i => z.val) (faceInsert_faceDelete i ⟨p.val, hi⟩)

private theorem sx_tetrahedronOneSkeleton_subset_boundary : sx_tetrahedronOneSkeleton ⊆ boundary (Fin 4) := by
  rintro p ⟨i, j, hij, hi, hj⟩
  exact ⟨i, hi⟩

end scope_TetrahedronOneSkeleton_1
end source_TetrahedronOneSkeleton

/- Source: DifferentialGeometry.Topology.Simplex.TetrahedronOneSkeletonGluing
SHA-256: ebb122eb613983d365072310925a5eb6d0b00b26e1116126b92f410b7aa4be98
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TetrahedronOneSkeletonGluing


section scope_TetrahedronOneSkeletonGluing_1
open DifferentialGeometry DifferentialGeometry.Simplex

private def sx_edgeIntoTetrahedronOneSkeleton (i : Fin 4) (j : Fin 3) :
    C(stdSimplex ℝ (Fin 2), sx_tetrahedronOneSkeleton) :=
  (sx_faceBoundaryIntoTetrahedronOneSkeleton i).comp
    ⟨fun p => ⟨stdSimplex.map j.succAbove p, ⟨j, map_succAbove_apply_pivot j p⟩⟩,
      (stdSimplex.continuous_map j.succAbove).subtype_mk _⟩

@[simp] private theorem sx_edgeIntoTetrahedronOneSkeleton_val (i : Fin 4) (j : Fin 3)
    (p : stdSimplex ℝ (Fin 2)) :
    (sx_edgeIntoTetrahedronOneSkeleton i j p).val =
      stdSimplex.map i.succAbove (stdSimplex.map j.succAbove p) := rfl

private theorem sx_exists_edgeIntoTetrahedronOneSkeleton_eq (p : sx_tetrahedronOneSkeleton) :
    ∃ (i : Fin 4) (j : Fin 3) (q : stdSimplex ℝ (Fin 2)),
      sx_edgeIntoTetrahedronOneSkeleton i j q = p := by
  obtain ⟨i, q, rfl⟩ := sx_exists_faceBoundaryIntoTetrahedronOneSkeleton_eq p
  obtain ⟨j, hj⟩ := q.property
  let r := faceDelete j ⟨q.val, hj⟩
  refine ⟨i, j, r, ?_⟩
  apply congrArg (sx_faceBoundaryIntoTetrahedronOneSkeleton i)
  apply Subtype.ext
  exact congrArg (fun z : face j => z.val) (faceInsert_faceDelete j ⟨q.val, hj⟩)

private def p_TetrahedronOneSkeletonGluing_tetrahedronEdgeQuotientMap :
    C((Fin 4 × Fin 3) × stdSimplex ℝ (Fin 2), sx_tetrahedronOneSkeleton) :=
  ⟨fun z => sx_edgeIntoTetrahedronOneSkeleton z.1.1 z.1.2 z.2,
    continuous_prod_of_discrete_left.mpr fun i =>
      (sx_edgeIntoTetrahedronOneSkeleton i.1 i.2).continuous⟩

private theorem p_TetrahedronOneSkeletonGluing_tetrahedronEdgeQuotientMap_surjective :
    Function.Surjective p_TetrahedronOneSkeletonGluing_tetrahedronEdgeQuotientMap := by
  intro p
  obtain ⟨i, j, q, hq⟩ := sx_exists_edgeIntoTetrahedronOneSkeleton_eq p
  exact ⟨((i, j), q), hq⟩

private theorem p_TetrahedronOneSkeletonGluing_tetrahedronEdgeQuotientMap_isQuotientMap :
    Topology.IsQuotientMap p_TetrahedronOneSkeletonGluing_tetrahedronEdgeQuotientMap :=
  Topology.IsQuotientMap.of_surjective_continuous p_TetrahedronOneSkeletonGluing_tetrahedronEdgeQuotientMap_surjective
    p_TetrahedronOneSkeletonGluing_tetrahedronEdgeQuotientMap.continuous

variable {X : Type*} [TopologicalSpace X]

private def sx_tetrahedronOneSkeletonDesc
    (f : Fin 4 → Fin 3 → C(stdSimplex ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2)),
      sx_edgeIntoTetrahedronOneSkeleton i j p = sx_edgeIntoTetrahedronOneSkeleton k l q →
        f i j p = f k l q) : C(sx_tetrahedronOneSkeleton, X) := by
  let F : C((Fin 4 × Fin 3) × stdSimplex ℝ (Fin 2), X) :=
    ⟨fun z => f z.1.1 z.1.2 z.2,
      continuous_prod_of_discrete_left.mpr fun i => (f i.1 i.2).continuous⟩
  have hF : Function.FactorsThrough F p_TetrahedronOneSkeletonGluing_tetrahedronEdgeQuotientMap := by
    intro a b hab
    exact h a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2 hab
  exact p_TetrahedronOneSkeletonGluing_tetrahedronEdgeQuotientMap_isQuotientMap.lift F hF

@[simp] private theorem sx_tetrahedronOneSkeletonDesc_edge
    (f : Fin 4 → Fin 3 → C(stdSimplex ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2)),
      sx_edgeIntoTetrahedronOneSkeleton i j p = sx_edgeIntoTetrahedronOneSkeleton k l q →
        f i j p = f k l q)
    (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
    sx_tetrahedronOneSkeletonDesc f h (sx_edgeIntoTetrahedronOneSkeleton i j p) = f i j p := by
  let F : C((Fin 4 × Fin 3) × stdSimplex ℝ (Fin 2), X) :=
    ⟨fun z => f z.1.1 z.1.2 z.2,
      continuous_prod_of_discrete_left.mpr fun i => (f i.1 i.2).continuous⟩
  have hF : Function.FactorsThrough F p_TetrahedronOneSkeletonGluing_tetrahedronEdgeQuotientMap := by
    intro a b hab
    exact h a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2 hab
  have he := p_TetrahedronOneSkeletonGluing_tetrahedronEdgeQuotientMap_isQuotientMap.lift_comp F hF
  exact congrArg (fun k => k ((i, j), p)) he

private theorem sx_tetrahedronOneSkeletonDesc_unique
    (f : Fin 4 → Fin 3 → C(stdSimplex ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2)),
      sx_edgeIntoTetrahedronOneSkeleton i j p = sx_edgeIntoTetrahedronOneSkeleton k l q →
        f i j p = f k l q)
    (g : C(sx_tetrahedronOneSkeleton, X))
    (hg : ∀ (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)),
      g (sx_edgeIntoTetrahedronOneSkeleton i j p) = f i j p) :
    g = sx_tetrahedronOneSkeletonDesc f h := by
  ext p
  obtain ⟨i, j, q, rfl⟩ := sx_exists_edgeIntoTetrahedronOneSkeleton_eq p
  rw [hg, sx_tetrahedronOneSkeletonDesc_edge]

private def p_TetrahedronOneSkeletonGluing_tetrahedronEdgePathMap
    (f : Fin 4 → Fin 3 → C(unitInterval × stdSimplex ℝ (Fin 2), X)) :
    Fin 4 → Fin 3 → C(stdSimplex ℝ (Fin 2), C(unitInterval, X)) := fun i j =>
  ((f i j).comp ⟨fun z => (z.2, z.1), continuous_snd.prodMk continuous_fst⟩).curry

private def sx_tetrahedronOneSkeletonHomotopyDesc
    (f : Fin 4 → Fin 3 → C(unitInterval × stdSimplex ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2)) (t : unitInterval),
      sx_edgeIntoTetrahedronOneSkeleton i j p = sx_edgeIntoTetrahedronOneSkeleton k l q →
        f i j (t, p) = f k l (t, q)) :
    C(unitInterval × sx_tetrahedronOneSkeleton, X) := by
  let F := p_TetrahedronOneSkeletonGluing_tetrahedronEdgePathMap f
  have hF : ∀ (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2)),
      sx_edgeIntoTetrahedronOneSkeleton i j p = sx_edgeIntoTetrahedronOneSkeleton k l q →
        F i j p = F k l q := by
    intro i k j l p q hpq
    apply ContinuousMap.ext
    intro t
    exact h i k j l p q t hpq
  exact (sx_tetrahedronOneSkeletonDesc F hF).uncurry.comp
    ⟨fun z => (z.2, z.1), continuous_snd.prodMk continuous_fst⟩

@[simp] private theorem sx_tetrahedronOneSkeletonHomotopyDesc_edge
    (f : Fin 4 → Fin 3 → C(unitInterval × stdSimplex ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2)) (t : unitInterval),
      sx_edgeIntoTetrahedronOneSkeleton i j p = sx_edgeIntoTetrahedronOneSkeleton k l q →
        f i j (t, p) = f k l (t, q))
    (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)) (t : unitInterval) :
    sx_tetrahedronOneSkeletonHomotopyDesc f h (t, sx_edgeIntoTetrahedronOneSkeleton i j p) =
      f i j (t, p) := by
  let F := p_TetrahedronOneSkeletonGluing_tetrahedronEdgePathMap f
  have hF : ∀ (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2)),
      sx_edgeIntoTetrahedronOneSkeleton i j p = sx_edgeIntoTetrahedronOneSkeleton k l q →
        F i j p = F k l q := by
    intro i k j l p q hpq
    apply ContinuousMap.ext
    intro t
    exact h i k j l p q t hpq
  change sx_tetrahedronOneSkeletonDesc F hF (sx_edgeIntoTetrahedronOneSkeleton i j p) t = _
  rw [sx_tetrahedronOneSkeletonDesc_edge F hF]
  rfl

private theorem sx_tetrahedronOneSkeletonHomotopyDesc_eq
    (f : Fin 4 → Fin 3 → C(unitInterval × stdSimplex ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2)) (t : unitInterval),
      sx_edgeIntoTetrahedronOneSkeleton i j p = sx_edgeIntoTetrahedronOneSkeleton k l q →
        f i j (t, p) = f k l (t, q))
    (t : unitInterval) (g : sx_tetrahedronOneSkeleton → X)
    (hg : ∀ (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)),
      f i j (t, p) = g (sx_edgeIntoTetrahedronOneSkeleton i j p))
    (p : sx_tetrahedronOneSkeleton) :
    sx_tetrahedronOneSkeletonHomotopyDesc f h (t, p) = g p := by
  obtain ⟨i, j, q, rfl⟩ := sx_exists_edgeIntoTetrahedronOneSkeleton_eq p
  rw [sx_tetrahedronOneSkeletonHomotopyDesc_edge, hg]

end scope_TetrahedronOneSkeletonGluing_1
end source_TetrahedronOneSkeletonGluing

/- Source: DifferentialGeometry.Topology.Simplex.MapInjectivity
SHA-256: 22cc790bbbfb95fa4dd88541a7eb12c0aa8a2bac683c4c7dfd5a1d431884cef9
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_MapInjectivity
section scope_MapInjectivity_1
open stdSimplex

variable {S : Type*} [Semiring S] [PartialOrder S] [IsOrderedRing S]

private lemma std_map_apply_of_injective {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y} (hf : Function.Injective f)
    (p : stdSimplex S X) (x : X) :
    (stdSimplex.map f p) (f x) = p x := by
  classical
  change FunOnFinite.linearMap S S f p (f x) = p x
  rw [FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_eq_single x]
  · intro b hb hbx
    exact (hbx (hf (Finset.mem_filter.mp hb).2)).elim
  · simp

private lemma std_map_apply_eq_zero_of_not_mem_range {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (p : stdSimplex S X) {y : Y} (hy : y ∉ Set.range f) :
    (stdSimplex.map f p) y = 0 := by
  classical
  change FunOnFinite.linearMap S S f p y = 0
  rw [FunOnFinite.linearMap_apply_apply]
  have h : ∀ x, f x ≠ y := fun x hxy => hy ⟨x, hxy⟩
  simp [h]

private lemma std_range_subset_of_map_eq_of_nonzero {X Y : Type*} [Fintype X] [Fintype Y]
    {f g : X → Y} (hf : Function.Injective f)
    {p q : stdSimplex S X} (hp : ∀ x, p x ≠ 0)
    (h : stdSimplex.map f p = stdSimplex.map g q) : Set.range f ⊆ Set.range g := by
  rintro y ⟨x, rfl⟩
  by_contra hx
  apply hp x
  rw [← std_map_apply_of_injective hf p x, h]
  exact std_map_apply_eq_zero_of_not_mem_range g q hx

private lemma std_map_injective {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (stdSimplex.map (S := S) f) := by
  intro p q h
  ext x
  have hx := DFunLike.congr_fun h (f x)
  simpa only [std_map_apply_of_injective hf] using hx

private lemma std_eq_and_eq_of_map_eq_of_strictMono
    {X Y : Type*} [Fintype X] [Fintype Y] [LinearOrder X] [Preorder Y]
    {f g : X → Y}
    (hf : StrictMono f) (hg : StrictMono g)
    {p q : stdSimplex S X} (hp : ∀ x, p x ≠ 0)
    (h : stdSimplex.map f p = stdSimplex.map g q) : f = g ∧ p = q := by
  classical
  have hsub := std_range_subset_of_map_eq_of_nonzero hf.injective hp h
  have hcardf := Fintype.card_congr (Equiv.ofInjective f hf.injective)
  have hcardg := Fintype.card_congr (Equiv.ofInjective g hg.injective)
  have heq : Set.range f = Set.range g :=
    Set.eq_of_subset_of_card_le hsub (by omega)
  have hfg := hf.range_inj hg |>.mp heq
  refine ⟨hfg, ?_⟩
  subst g
  exact std_map_injective hf.injective h

end scope_MapInjectivity_1
end source_MapInjectivity

/- Source: DifferentialGeometry.Topology.Simplex.TetrahedronEdgeIntersection
SHA-256: 52e4d52329845197328adbbda5d472959be86714f231a187a8665d1350deba33
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TetrahedronEdgeIntersection

section scope_TetrahedronEdgeIntersection_1
open DifferentialGeometry DifferentialGeometry.Simplex
open Set

private theorem sx_edgeIntoTetrahedronOneSkeleton_injective (i : Fin 4) (j : Fin 3) :
    Function.Injective (sx_edgeIntoTetrahedronOneSkeleton i j) := by
  intro p q h
  apply (faceHomeomorph j).injective
  apply Subtype.ext
  apply (faceHomeomorph i).injective
  apply Subtype.ext
  change stdSimplex.map i.succAbove (stdSimplex.map j.succAbove p) =
    stdSimplex.map i.succAbove (stdSimplex.map j.succAbove q)
  exact congrArg (fun r : sx_tetrahedronOneSkeleton => r.val) h

private theorem sx_edgeIntoTetrahedronOneSkeleton_eq_of_not_mem_boundary
    (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2))
    (hp : p ∉ boundary (Fin 2))
    (h : sx_edgeIntoTetrahedronOneSkeleton i j p = sx_edgeIntoTetrahedronOneSkeleton k l q) :
    sx_edgeIntoTetrahedronOneSkeleton i j = sx_edgeIntoTetrahedronOneSkeleton k l ∧ p = q := by
  have hmap : stdSimplex.map (i.succAbove ∘ j.succAbove) p =
      stdSimplex.map (k.succAbove ∘ l.succAbove) q := by
    rw [← stdSimplex.map_comp_apply, ← stdSimplex.map_comp_apply]
    exact congrArg (fun r : sx_tetrahedronOneSkeleton => r.val) h
  obtain ⟨hf, hpq⟩ := std_eq_and_eq_of_map_eq_of_strictMono
    ((Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove j))
    ((Fin.strictMono_succAbove k).comp (Fin.strictMono_succAbove l))
    (fun a ha => hp ⟨a, ha⟩) hmap
  refine ⟨?_, hpq⟩
  apply ContinuousMap.ext
  intro r
  apply Subtype.ext
  change stdSimplex.map i.succAbove (stdSimplex.map j.succAbove r) =
    stdSimplex.map k.succAbove (stdSimplex.map l.succAbove r)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, hf]

private theorem sx_edgeIntoTetrahedronOneSkeleton_intersection
    (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2))
    (h : sx_edgeIntoTetrahedronOneSkeleton i j p = sx_edgeIntoTetrahedronOneSkeleton k l q) :
    (sx_edgeIntoTetrahedronOneSkeleton i j = sx_edgeIntoTetrahedronOneSkeleton k l ∧ p = q) ∨
      (p ∈ boundary (Fin 2) ∧ q ∈ boundary (Fin 2)) := by
  by_cases hp : p ∈ boundary (Fin 2)
  · by_cases hq : q ∈ boundary (Fin 2)
    · exact Or.inr ⟨hp, hq⟩
    · obtain ⟨he, hpq⟩ := sx_edgeIntoTetrahedronOneSkeleton_eq_of_not_mem_boundary k i l j q p hq h.symm
      exact Or.inl ⟨he.symm, hpq.symm⟩
  · exact Or.inl (sx_edgeIntoTetrahedronOneSkeleton_eq_of_not_mem_boundary i k j l p q hp h)

end scope_TetrahedronEdgeIntersection_1
end source_TetrahedronEdgeIntersection

/- Source: DifferentialGeometry.Topology.Simplex.TetrahedronHomotopyExtension
SHA-256: 2a9ece66d518efb175e959cc0b39655f22c042aff95564da736ca53bead992ab
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TetrahedronHomotopyExtension

section scope_TetrahedronHomotopyExtension_1
open DifferentialGeometry DifferentialGeometry.Simplex
variable {X : Type*} [TopologicalSpace X]

private theorem sx_exists_continuous_homotopy_extension_tetrahedronOneSkeleton
    (f : C(stdSimplex ℝ (Fin 4), X))
    (H : C(unitInterval × sx_tetrahedronOneSkeleton, X))
    (hH : ∀ p : sx_tetrahedronOneSkeleton, H (0, p) = f p.val) :
    ∃ F : C(unitInterval × stdSimplex ℝ (Fin 4), X),
      (∀ p, F (0, p) = f p) ∧
      ∀ t (p : sx_tetrahedronOneSkeleton), F (t, p.val) = H (t, p) := by
  classical
  have hface (i : Fin 4) :
      ∃ G : C(unitInterval × stdSimplex ℝ (Fin 3), X),
        (∀ p, G (0, p) = f (stdSimplex.map i.succAbove p)) ∧
        ∀ t (q : boundary (Fin 3)),
          G (t, q.val) = H (t, sx_faceBoundaryIntoTetrahedronOneSkeleton i q) := by
    let fi : C(stdSimplex ℝ (Fin 3), X) :=
      f.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩
    let Hi : C(unitInterval × boundary (Fin 3), X) :=
      H.comp ⟨fun z => (z.1, sx_faceBoundaryIntoTetrahedronOneSkeleton i z.2),
        continuous_fst.prodMk ((sx_faceBoundaryIntoTetrahedronOneSkeleton i).continuous.comp continuous_snd)⟩
    have hHi : ∀ q : boundary (Fin 3), Hi (0, q) = fi q.val := by
      intro q
      exact hH (sx_faceBoundaryIntoTetrahedronOneSkeleton i q)
    exact sx_exists_continuous_homotopy_extension 2 fi Hi hHi
  choose G hG0 hGb using hface
  have hcomp : ∀ (i : Fin 4) (j : Fin 3)
      (p : stdSimplex ℝ (Fin 2)) (t : unitInterval),
      G i (t, stdSimplex.map j.succAbove p) =
        G (i.succAbove j) (t, stdSimplex.map (j.predAbove i).succAbove p) := by
    intro i j p t
    exact sx_tetrahedronOneSkeleton_restriction_compatibility
      (fun i q => G i (t, q)) (fun q => H (t, q)) (fun i q => hGb i t q) i j p
  obtain ⟨F, hF0, hFb⟩ := sx_exists_continuous_homotopy_extension_of_faces 1 f G (fun i j t p => hcomp i j p t) hG0
  refine ⟨F, hF0, ?_⟩
  intro t p
  obtain ⟨i, q, rfl⟩ := sx_exists_faceBoundaryIntoTetrahedronOneSkeleton_eq p
  exact (hFb i t q.val).trans (hGb i t q)

end scope_TetrahedronHomotopyExtension_1
end source_TetrahedronHomotopyExtension

/- Source: DifferentialGeometry.Topology.Homology.TetrahedronConeHomotopy
SHA-256: bca651e1550af6f9ad7787e1a88821c51c6c486257a8bfe1a07ec4726a140aeb
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TetrahedronConeHomotopy

section scope_TetrahedronConeHomotopy_1
open DifferentialGeometry DifferentialGeometry.Topology
open CategoryTheory AlgebraicTopology
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private def p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex (tau : integralSingularSimplex 3 X) (i : Fin 4) (j : Fin 3) :
    integralSingularSimplex 1 X :=
  (TopCat.toSSet.obj (TopCat.of X)).δ j ((TopCat.toSSet.obj (TopCat.of X)).δ i tau)

omit [SimplyConnectedSpace X] in
private theorem p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex_apply (tau : integralSingularSimplex 3 X)
    (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
    integralSingularSimplexEquiv 1 X (p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex tau i j) p =
      integralSingularSimplexEquiv 3 X tau
        (stdSimplex.map i.succAbove (stdSimplex.map j.succAbove p)) := by
  change (TopCat.of X).toSSetObjEquiv _
    ((TopCat.toSSet.obj (TopCat.of X)).δ j ((TopCat.toSSet.obj (TopCat.of X)).δ i tau)) p = _
  rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply]
  rfl

private def p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy (x : X) (tau : integralSingularSimplex 3 X)
    (i : Fin 4) (j : Fin 3) : C(unitInterval × stdSimplex ℝ (Fin 2), X) :=
  (top_integralSingularConeEdgeHomotopy x (p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex tau i j)).comp
    ⟨fun z => (z.1, stdSimplexHomeomorphUnitInterval z.2),
      continuous_fst.prodMk (stdSimplexHomeomorphUnitInterval.continuous.comp continuous_snd)⟩

private theorem p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy_zero (x : X) (tau : integralSingularSimplex 3 X)
    (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
    p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy x tau i j (0,p) =
      integralSingularSimplexEquiv 3 X tau
        (stdSimplex.map i.succAbove (stdSimplex.map j.succAbove p)) := by
  change top_integralSingularConeEdgeHomotopy x (p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex tau i j)
    (0, stdSimplexHomeomorphUnitInterval p) = _
  rw [top_integralSingularConeEdgeHomotopy_zero]
  have h := integralPathSimplex_apply (integralSimplexPath (p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex tau i j)) p
  rw [integralPathSimplex_simplexPath] at h
  rw [← h, p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex_apply]


private theorem p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy_one (x : X) (tau : integralSingularSimplex 3 X)
    (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
    p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy x tau i j (1,p) = x :=
  top_integralSingularConeEdgeHomotopy_one x (p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex tau i j) _

private theorem p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy_eq_of_mem_boundary
    (x : X) (tau : integralSingularSimplex 3 X)
    (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2))
    (hp : p ∈ Simplex.boundary (Fin 2)) (hq : q ∈ Simplex.boundary (Fin 2))
    (hpq : sx_edgeIntoTetrahedronOneSkeleton i j p =
      sx_edgeIntoTetrahedronOneSkeleton k l q) (t : unitInterval) :
    p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy x tau i j (t,p) =
      p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy x tau k l (t,q) := by
  change top_integralSingularConeEdgeHomotopy x (p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex tau i j)
      (t, stdSimplexHomeomorphUnitInterval p) =
    top_integralSingularConeEdgeHomotopy x (p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex tau k l)
      (t, stdSimplexHomeomorphUnitInterval q)
  rw [top_integralSingularConeEdgeHomotopy_boundary x _ p hp,
    top_integralSingularConeEdgeHomotopy_boundary x _ q hq,
    p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex_apply, p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex_apply]
  have he : stdSimplex.map i.succAbove (stdSimplex.map j.succAbove p) =
      stdSimplex.map k.succAbove (stdSimplex.map l.succAbove q) :=
    congrArg Subtype.val hpq
  rw [he]

omit [SimplyConnectedSpace X] in
private theorem p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex_eq_of_map_eq
    (tau : integralSingularSimplex 3 X) (i k : Fin 4) (j l : Fin 3)
    (he : (fun p : stdSimplex ℝ (Fin 2) => stdSimplex.map i.succAbove
        (stdSimplex.map j.succAbove p)) =
      fun p : stdSimplex ℝ (Fin 2) => stdSimplex.map k.succAbove
        (stdSimplex.map l.succAbove p)) :
    p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex tau i j = p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex tau k l := by
  apply (integralSingularSimplexEquiv 1 X).injective
  apply ContinuousMap.ext
  intro p
  rw [p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex_apply, p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex_apply, congrFun he p]


private theorem p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy_overlap
    (x : X) (tau : integralSingularSimplex 3 X)
    (i k : Fin 4) (j l : Fin 3) (p q : stdSimplex ℝ (Fin 2)) (t : unitInterval)
    (hpq : sx_edgeIntoTetrahedronOneSkeleton i j p =
      sx_edgeIntoTetrahedronOneSkeleton k l q) :
    p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy x tau i j (t,p) =
      p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy x tau k l (t,q) := by
  obtain ⟨he, rfl⟩ | ⟨hp, hq⟩ :=
    sx_edgeIntoTetrahedronOneSkeleton_intersection i k j l p q hpq
  · have hmap : (fun p : stdSimplex ℝ (Fin 2) => stdSimplex.map i.succAbove
        (stdSimplex.map j.succAbove p)) =
        fun p : stdSimplex ℝ (Fin 2) => stdSimplex.map k.succAbove
          (stdSimplex.map l.succAbove p) := by
      funext p
      exact congrArg Subtype.val (ContinuousMap.congr_fun he p)
    have hs := p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex_eq_of_map_eq tau i k j l hmap
    change top_integralSingularConeEdgeHomotopy x (p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex tau i j)
        (t, stdSimplexHomeomorphUnitInterval p) =
      top_integralSingularConeEdgeHomotopy x (p_TetrahedronConeHomotopy_tetrahedronEdgeSimplex tau k l)
        (t, stdSimplexHomeomorphUnitInterval p)
    rw [hs]
  · exact p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy_eq_of_mem_boundary x tau i k j l p q hp hq hpq t

private theorem top_exists_tetrahedron_cone_edge_homotopy
    (x : X) (tau : integralSingularSimplex 3 X) :
    ∃ F : C(unitInterval × stdSimplex ℝ (Fin 4), X),
      (∀ p, F (0,p) = integralSingularSimplexEquiv 3 X tau p) ∧
      (∀ (i : Fin 4) (j : Fin 3) (t : unitInterval) (p : stdSimplex ℝ (Fin 2)),
        F (t, stdSimplex.map i.succAbove (stdSimplex.map j.succAbove p)) =
          top_integralSingularConeEdgeHomotopy x
            ((TopCat.toSSet.obj (TopCat.of X)).δ j ((TopCat.toSSet.obj (TopCat.of X)).δ i tau))
            (t, stdSimplexHomeomorphUnitInterval p)) ∧
      ∀ p : sx_tetrahedronOneSkeleton, F (1,p.val) = x := by
  let H := sx_tetrahedronOneSkeletonHomotopyDesc (p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy x tau)
    (p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy_overlap x tau)
  have hH : ∀ p : sx_tetrahedronOneSkeleton,
      H (0,p) = integralSingularSimplexEquiv 3 X tau p.val := by
    intro p
    exact sx_tetrahedronOneSkeletonHomotopyDesc_eq _ _ 0
      (fun p => integralSingularSimplexEquiv 3 X tau p.val)
      (p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy_zero x tau) p
  obtain ⟨F, hF0, hFs⟩ := sx_exists_continuous_homotopy_extension_tetrahedronOneSkeleton
    (integralSingularSimplexEquiv 3 X tau) H hH
  refine ⟨F, hF0, ?_, ?_⟩
  · intro i j t p
    exact (hFs t (sx_edgeIntoTetrahedronOneSkeleton i j p)).trans
      (sx_tetrahedronOneSkeletonHomotopyDesc_edge _ _ i j p t)
  · intro p
    exact (hFs 1 p).trans
      (sx_tetrahedronOneSkeletonHomotopyDesc_eq _ _ 1 (fun _ => x)
        (p_TetrahedronConeHomotopy_tetrahedronEdgeConeHomotopy_one x tau) p)

end scope_TetrahedronConeHomotopy_1
end source_TetrahedronConeHomotopy

/- Source: DifferentialGeometry.Topology.Simplex.TriangleContraction
SHA-256: e99226e5816913afaade667f3ea8424e00ef89590fea84137d21672e1737d43d
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TriangleContraction


section scope_TriangleContraction_1
open DifferentialGeometry DifferentialGeometry.Simplex

private theorem sx_vertexContraction_zero_face_zero (t : unitInterval)
    (p : stdSimplex ℝ (Fin 2)) :
    sx_vertexContraction (0 : Fin 3) (t, stdSimplex.map (0 : Fin 3).succAbove p) =
      sx_triangleJoin (unitInterval.symm t, stdSimplexHomeomorphUnitInterval p) := by
  apply Subtype.ext
  funext i
  rw [sx_vertexContraction_apply]
  fin_cases i
  · have h := map_succAbove_apply_pivot (0 : Fin 3) p
    change (1 - (t : ℝ)) * (stdSimplex.map (0 : Fin 3).succAbove p).val 0 +
      (t : ℝ) * 1 = 1 - (1 - (t : ℝ))
    rw [h]
    ring
  · have h := map_succAbove_apply_image (0 : Fin 3) p (0 : Fin 2)
    change (stdSimplex.map (0 : Fin 3).succAbove p).val 1 = p.val 0 at h
    change (1 - (t : ℝ)) * (stdSimplex.map (0 : Fin 3).succAbove p).val 1 +
      (t : ℝ) * 0 = (1 - (t : ℝ)) * (1 - p.val 1)
    rw [h]
    have hp := stdSimplex.add_eq_one p
    change p.val 0 + p.val 1 = 1 at hp
    have hp0 : p.val 0 = 1 - p.val 1 := by linarith
    rw [hp0]
    ring
  · have h := map_succAbove_apply_image (0 : Fin 3) p (1 : Fin 2)
    change (stdSimplex.map (0 : Fin 3).succAbove p).val 2 = p.val 1 at h
    change (1 - (t : ℝ)) * (stdSimplex.map (0 : Fin 3).succAbove p).val 2 +
      (t : ℝ) * 0 = (1 - (t : ℝ)) * p.val 1
    rw [h]
    ring

private theorem sx_vertexContraction_zero_face_one (t : unitInterval)
    (p : stdSimplex ℝ (Fin 2)) :
    sx_vertexContraction (0 : Fin 3) (t, stdSimplex.map (1 : Fin 3).succAbove p) =
      stdSimplex.map (1 : Fin 3).succAbove (sx_vertexContraction (0 : Fin 2) (t, p)) := by
  simpa using sx_vertexContraction_map (1 : Fin 3).succAbove (0 : Fin 2) t p

private theorem sx_vertexContraction_zero_face_two (t : unitInterval)
    (p : stdSimplex ℝ (Fin 2)) :
    sx_vertexContraction (0 : Fin 3) (t, stdSimplex.map (2 : Fin 3).succAbove p) =
      stdSimplex.map (2 : Fin 3).succAbove (sx_vertexContraction (0 : Fin 2) (t, p)) := by
  simpa using sx_vertexContraction_map (2 : Fin 3).succAbove (0 : Fin 2) t p

end scope_TriangleContraction_1
end source_TriangleContraction

/- Source: DifferentialGeometry.Topology.Simplex.BoundaryHomotopy
SHA-256: 82bc3ad2cf9db838c95a7c4f28fcd96d373dc8993583e9e11493811a6b5754b2
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_BoundaryHomotopy


section scope_BoundaryHomotopy_1
open DifferentialGeometry DifferentialGeometry.Simplex

open ContinuousMap

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  {f g : Fin (n + 3) → C(stdSimplex ℝ (Fin (n + 2)), X)}

private def p_BoundaryHomotopy_boundaryHomotopyMap
    (H : ∀ i, (f i).Homotopy (g i))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (t : unitInterval) (p : stdSimplex ℝ (Fin (n + 1))),
      H i (t, stdSimplex.map j.succAbove p) =
        H (i.succAbove j) (t, stdSimplex.map (j.predAbove i).succAbove p)) :
    C(unitInterval × boundary (Fin (n + 3)), X) :=
  let F i := ((H i).toContinuousMap.comp ContinuousMap.prodSwap).curry
  let hF : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      F i (stdSimplex.map j.succAbove p) =
        F (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p) := by
    intro i j p
    ext t
    exact h i j t p
  (sx_boundaryDesc F hF).uncurry.comp ContinuousMap.prodSwap

private theorem p_BoundaryHomotopy_boundaryHomotopyMap_face
    (H : ∀ i, (f i).Homotopy (g i))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (t : unitInterval) (p : stdSimplex ℝ (Fin (n + 1))),
      H i (t, stdSimplex.map j.succAbove p) =
        H (i.succAbove j) (t, stdSimplex.map (j.predAbove i).succAbove p))
    (i : Fin (n + 3)) (t : unitInterval) (p : stdSimplex ℝ (Fin (n + 2))) :
    p_BoundaryHomotopy_boundaryHomotopyMap H h
      (t, ⟨stdSimplex.map i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩) =
      H i (t, p) := by
  dsimp only [p_BoundaryHomotopy_boundaryHomotopyMap]
  simp only [ContinuousMap.comp_apply, ContinuousMap.prodSwap_apply,
    ContinuousMap.uncurry_apply, Function.uncurry_apply_pair, sx_boundaryDesc_face,
    ContinuousMap.curry_apply]
  rfl

private def sx_boundaryHomotopy
    (hf : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p))
    (hg : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      g i (stdSimplex.map j.succAbove p) =
        g (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p))
    (H : ∀ i, (f i).Homotopy (g i))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (t : unitInterval) (p : stdSimplex ℝ (Fin (n + 1))),
      H i (t, stdSimplex.map j.succAbove p) =
        H (i.succAbove j) (t, stdSimplex.map (j.predAbove i).succAbove p)) :
    (sx_boundaryDesc f hf).Homotopy (sx_boundaryDesc g hg) where
  toContinuousMap := p_BoundaryHomotopy_boundaryHomotopyMap H h
  map_zero_left p := by
    obtain ⟨i, hi⟩ := p.property
    let q := faceDelete i ⟨p.val, hi⟩
    have he : p = ⟨stdSimplex.map i.succAbove q,
        ⟨i, map_succAbove_apply_pivot i q⟩⟩ :=
      Subtype.ext (congrArg Subtype.val (faceInsert_faceDelete i ⟨p.val, hi⟩)).symm
    rw [he]
    change (p_BoundaryHomotopy_boundaryHomotopyMap H h (0, ⟨stdSimplex.map i.succAbove q,
      ⟨i, map_succAbove_apply_pivot i q⟩⟩)) = _
    rw [p_BoundaryHomotopy_boundaryHomotopyMap_face, sx_boundaryDesc_face]
    exact (H i).apply_zero q
  map_one_left p := by
    obtain ⟨i, hi⟩ := p.property
    let q := faceDelete i ⟨p.val, hi⟩
    have he : p = ⟨stdSimplex.map i.succAbove q,
        ⟨i, map_succAbove_apply_pivot i q⟩⟩ :=
      Subtype.ext (congrArg Subtype.val (faceInsert_faceDelete i ⟨p.val, hi⟩)).symm
    rw [he]
    change (p_BoundaryHomotopy_boundaryHomotopyMap H h (1, ⟨stdSimplex.map i.succAbove q,
      ⟨i, map_succAbove_apply_pivot i q⟩⟩)) = _
    rw [p_BoundaryHomotopy_boundaryHomotopyMap_face, sx_boundaryDesc_face]
    exact (H i).apply_one q

private theorem sx_boundaryHomotopy_face
    (hf : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p))
    (hg : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : stdSimplex ℝ (Fin (n + 1))),
      g i (stdSimplex.map j.succAbove p) =
        g (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p))
    (H : ∀ i, (f i).Homotopy (g i))
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (t : unitInterval) (p : stdSimplex ℝ (Fin (n + 1))),
      H i (t, stdSimplex.map j.succAbove p) =
        H (i.succAbove j) (t, stdSimplex.map (j.predAbove i).succAbove p))
    (i : Fin (n + 3)) (t : unitInterval) (p : stdSimplex ℝ (Fin (n + 2))) :
    sx_boundaryHomotopy hf hg H h
      (t, ⟨stdSimplex.map i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩) =
      H i (t, p) :=
  p_BoundaryHomotopy_boundaryHomotopyMap_face H h i t p

end scope_BoundaryHomotopy_1
end source_BoundaryHomotopy

/- Source: DifferentialGeometry.Topology.Homology.ConeSphereHomotopy
SHA-256: 08fbf8ddc95f158c512fd1b074b95dba1348edabc2e492eae3bc58be670c7c2d
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_ConeSphereHomotopy


open ContinuousMap

section scope_ConeSphereHomotopy_1
open DifferentialGeometry DifferentialGeometry.Topology

open CategoryTheory AlgebraicTopology
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private def p_ConeSphereHomotopy_coneFaceHomotopy (x : X) (sigma : integralSingularSimplex 1 X) :
    (integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)).Homotopy
      (ContinuousMap.const _ x) where
  toContinuousMap := (integralSingularSimplexEquiv 2 X
    (integralSingularConeTriangle x sigma)).comp (sx_vertexContraction (0 : Fin 3))
  map_zero_left p := by simp
  map_one_left p := by
    change integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
      (sx_vertexContraction (0 : Fin 3) (1, p)) = x
    rw [sx_vertexContraction_one]
    have h := top_integralSingularConeEdgeHomotopy_one x sigma 0
    simpa only [top_integralSingularConeEdgeHomotopy, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, unitInterval.symm_one, sx_triangleJoin_zero] using h

private theorem p_ConeSphereHomotopy_coneFaceHomotopy_face_zero (x : X) (sigma : integralSingularSimplex 1 X)
    (t : unitInterval) (p : stdSimplex ℝ (Fin 2)) :
    p_ConeSphereHomotopy_coneFaceHomotopy x sigma (t, stdSimplex.map (0 : Fin 3).succAbove p) =
      top_integralSingularConeEdgeHomotopy x sigma (t, stdSimplexHomeomorphUnitInterval p) := by
  change integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
    (sx_vertexContraction (0 : Fin 3) (t, stdSimplex.map (0 : Fin 3).succAbove p)) = _
  rw [sx_vertexContraction_zero_face_zero]
  rfl

private theorem p_ConeSphereHomotopy_coneFaceHomotopy_face_one (x : X) (sigma : integralSingularSimplex 1 X)
    (t : unitInterval) (p : stdSimplex ℝ (Fin 2)) :
    p_ConeSphereHomotopy_coneFaceHomotopy x sigma (t, stdSimplex.map (1 : Fin 3).succAbove p) =
      integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
        (stdSimplex.map (1 : Fin 3).succAbove
          (sx_vertexContraction (0 : Fin 2) (t, p))) := by
  change integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
    (sx_vertexContraction (0 : Fin 3) (t, stdSimplex.map (1 : Fin 3).succAbove p)) = _
  rw [sx_vertexContraction_zero_face_one]

private theorem p_ConeSphereHomotopy_coneFaceHomotopy_face_two (x : X) (sigma : integralSingularSimplex 1 X)
    (t : unitInterval) (p : stdSimplex ℝ (Fin 2)) :
    p_ConeSphereHomotopy_coneFaceHomotopy x sigma (t, stdSimplex.map (2 : Fin 3).succAbove p) =
      integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
        (stdSimplex.map (2 : Fin 3).succAbove
          (sx_vertexContraction (0 : Fin 2) (t, p))) := by
  change integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
    (sx_vertexContraction (0 : Fin 3) (t, stdSimplex.map (2 : Fin 3).succAbove p)) = _
  rw [sx_vertexContraction_zero_face_two]

private theorem top_integralSingularConeSphereMap_homotopic_triangleSphereMap
    (x : X) (sigma : integralSingularSimplex 2 X)
    (g : C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x)
    (F : (integralSingularSimplexEquiv 2 X sigma).Homotopy g)
    (hF : ∀ (t : unitInterval) (i : Fin 3) (p : stdSimplex ℝ (Fin 2)),
      F (t, stdSimplex.map i.succAbove p) =
        top_integralSingularConeEdgeHomotopy x
          ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)
          (t, stdSimplexHomeomorphUnitInterval p)) :
    (top_integralSingularConeSphereMap x sigma).Homotopic
      (sx_triangleSphereMap g x hg) := by
  let f : Fin 4 → C(stdSimplex ℝ (Fin 3), X) := fun i =>
    integralSingularSimplexEquiv 2 X (top_integralSingularConeFaces x sigma i)
  have hf : ∀ (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)),
      f i (stdSimplex.map j.succAbove p) =
        f (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p) := by
    intro i j p
    have h := congrArg (fun a => integralSingularSimplexEquiv 1 X a p)
      (top_integralSingularConeFaces_compatible x sigma i j)
    change (TopCat.of X).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of X)).δ j (top_integralSingularConeFaces x sigma i)) p =
      (TopCat.of X).toSSetObjEquiv _
        ((TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
          (top_integralSingularConeFaces x sigma (i.succAbove j))) p at h
    rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply] at h
    exact h
  let H : ∀ i : Fin 4, (f i).Homotopy (sx_triangleSphereFaces g x i) :=
    Fin.cases F (fun i => p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma))
  have hH : ∀ (i : Fin 4) (j : Fin 3) (t : unitInterval)
      (p : stdSimplex ℝ (Fin 2)), H i (t, stdSimplex.map j.succAbove p) =
        H (i.succAbove j) (t, stdSimplex.map (j.predAbove i).succAbove p) := by
    intro i j t p
    fin_cases i <;> fin_cases j
    · change F (t, stdSimplex.map (0 : Fin 3).succAbove p) =
        p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
          (t, stdSimplex.map (0 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_zero]
      exact hF t 0 p
    · change F (t, stdSimplex.map (1 : Fin 3).succAbove p) =
        p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
          (t, stdSimplex.map (0 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_zero]
      exact hF t 1 p
    · change F (t, stdSimplex.map (2 : Fin 3).succAbove p) =
        p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
          (t, stdSimplex.map (0 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_zero]
      exact hF t 2 p
    · change p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
        (t, stdSimplex.map (0 : Fin 3).succAbove p) =
          F (t, stdSimplex.map (0 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_zero]
      exact (hF t 0 p).symm
    · change p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
        (t, stdSimplex.map (1 : Fin 3).succAbove p) =
          p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
            (t, stdSimplex.map (1 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_one, p_ConeSphereHomotopy_coneFaceHomotopy_face_one]
      exact hf 1 1 (sx_vertexContraction (0 : Fin 2) (t, p))
    · change p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
        (t, stdSimplex.map (2 : Fin 3).succAbove p) =
          p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
            (t, stdSimplex.map (1 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_two, p_ConeSphereHomotopy_coneFaceHomotopy_face_one]
      exact hf 1 2 (sx_vertexContraction (0 : Fin 2) (t, p))
    · change p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
        (t, stdSimplex.map (0 : Fin 3).succAbove p) =
          F (t, stdSimplex.map (1 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_zero]
      exact (hF t 1 p).symm
    · change p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
        (t, stdSimplex.map (1 : Fin 3).succAbove p) =
          p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
            (t, stdSimplex.map (1 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_one, p_ConeSphereHomotopy_coneFaceHomotopy_face_one]
      exact hf 2 1 (sx_vertexContraction (0 : Fin 2) (t, p))
    · change p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
        (t, stdSimplex.map (2 : Fin 3).succAbove p) =
          p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
            (t, stdSimplex.map (2 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_two, p_ConeSphereHomotopy_coneFaceHomotopy_face_two]
      exact hf 2 2 (sx_vertexContraction (0 : Fin 2) (t, p))
    · change p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
        (t, stdSimplex.map (0 : Fin 3).succAbove p) =
          F (t, stdSimplex.map (2 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_zero]
      exact (hF t 2 p).symm
    · change p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
        (t, stdSimplex.map (1 : Fin 3).succAbove p) =
          p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
            (t, stdSimplex.map (2 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_one, p_ConeSphereHomotopy_coneFaceHomotopy_face_two]
      exact hf 3 1 (sx_vertexContraction (0 : Fin 2) (t, p))
    · change p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
        (t, stdSimplex.map (2 : Fin 3).succAbove p) =
          p_ConeSphereHomotopy_coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
            (t, stdSimplex.map (2 : Fin 3).succAbove p)
      rw [p_ConeSphereHomotopy_coneFaceHomotopy_face_two, p_ConeSphereHomotopy_coneFaceHomotopy_face_two]
      exact hf 3 2 (sx_vertexContraction (0 : Fin 2) (t, p))
  let B := sx_boundaryHomotopy hf (sx_triangleSphereFaces_compatible g x hg) H hH
  exact ⟨B.comp (ContinuousMap.Homotopy.refl
    ⟨(Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm,
      (Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm.continuous⟩)⟩

private theorem top_integralSingularConeSphereMap_free_class_eq_triangleSphereMap
    (x : X) (sigma : integralSingularSimplex 2 X)
    (g : C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x)
    (F : (integralSingularSimplexEquiv 2 X sigma).Homotopy g)
    (hF : ∀ (t : unitInterval) (i : Fin 3) (p : stdSimplex ℝ (Fin 2)),
      F (t, stdSimplex.map i.succAbove p) =
        top_integralSingularConeEdgeHomotopy x
          ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)
          (t, stdSimplexHomeomorphUnitInterval p)) :
    (homotopyGroupFreeSphereEquiv 1 x).symm
      (ZerothHomotopy.mk (top_integralSingularConeSphereMap x sigma)) =
      (homotopyGroupFreeSphereEquiv 1 x).symm
        (ZerothHomotopy.mk (sx_triangleSphereMap g x hg)) := by
  apply congrArg (homotopyGroupFreeSphereEquiv 1 x).symm
  exact Quotient.sound ((homotopic_iff_joined _ _).mp
    (top_integralSingularConeSphereMap_homotopic_triangleSphereMap x sigma g hg F hF))

end scope_ConeSphereHomotopy_1
end source_ConeSphereHomotopy

/- Source: DifferentialGeometry.Topology.Homology.TerminalTetrahedronFaces
SHA-256: ea8b4307dbaa7bd7911b13c5db2780b7ffa310b8c1bac68aaba63eec03b7e2fa
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TerminalTetrahedronFaces

section scope_TerminalTetrahedronFaces_1
open DifferentialGeometry DifferentialGeometry.Topology
open CategoryTheory AlgebraicTopology ContinuousMap
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private theorem top_exists_terminal_tetrahedron_faces
    (x : X) (tau : integralSingularSimplex 3 X) :
    ∃ G : C(stdSimplex ℝ (Fin 4), X),
      ∃ hG : ∀ p : sx_tetrahedronOneSkeleton, G p.val = x,
      ∀ i : Fin 4,
        (top_integralSingularConeSphereMap x
          ((TopCat.toSSet.obj (TopCat.of X)).δ i tau)).Homotopic
          (sx_triangleSphereMap
            (G.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩)
            x
            (fun p hp => hG (sx_faceBoundaryIntoTetrahedronOneSkeleton i ⟨p, hp⟩))) := by
  obtain ⟨F, hF0, hFtrace, hF1⟩ := top_exists_tetrahedron_cone_edge_homotopy x tau
  let G : C(stdSimplex ℝ (Fin 4), X) :=
    ⟨fun p => F (1, p), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hG : ∀ p : sx_tetrahedronOneSkeleton, G p.val = x := by
    intro p
    exact hF1 p
  refine ⟨G, hG, ?_⟩
  intro i
  let g : C(stdSimplex ℝ (Fin 3), X) :=
    G.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩
  let H : (integralSingularSimplexEquiv 2 X
      ((TopCat.toSSet.obj (TopCat.of X)).δ i tau)).Homotopy g := by
    let K : C(unitInterval × stdSimplex ℝ (Fin 3), X) := F.comp ⟨fun z => (z.1, stdSimplex.map i.succAbove z.2), continuous_fst.prodMk ((stdSimplex.continuous_map i.succAbove).comp continuous_snd)⟩
    refine { toContinuousMap := K, map_zero_left := ?_, map_one_left := ?_ }
    · intro p
      change F (0, stdSimplex.map i.succAbove p) = _
      rw [hF0]
      rfl
    · intro p
      change F (1, stdSimplex.map i.succAbove p) = _
      rfl
  have hH : ∀ (t : unitInterval) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)),
      H (t, stdSimplex.map j.succAbove p) =
        top_integralSingularConeEdgeHomotopy x
          ((TopCat.toSSet.obj (TopCat.of X)).δ j
            ((TopCat.toSSet.obj (TopCat.of X)).δ i tau))
          (t, stdSimplexHomeomorphUnitInterval p) := by
    intro t j p
    change F (t, stdSimplex.map i.succAbove (stdSimplex.map j.succAbove p)) = _
    exact hFtrace i j t p
  exact top_integralSingularConeSphereMap_homotopic_triangleSphereMap x
    ((TopCat.toSSet.obj (TopCat.of X)).δ i tau) g
    (fun p hp => hG (sx_faceBoundaryIntoTetrahedronOneSkeleton i ⟨p, hp⟩)) H hH

end scope_TerminalTetrahedronFaces_1
end source_TerminalTetrahedronFaces

/- Source: DifferentialGeometry.Topology.Homotopy.CubicalBoundary
SHA-256: 79132d8f9b6c2c7a99ebb63ca5a10fdb1ba777a601adae8af9c99bea3f46bcdd
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_CubicalBoundary


open scoped unitInterval

section scope_CubicalBoundary_1
open DifferentialGeometry DifferentialGeometry.Topology

variable {N X : Type*} [TopologicalSpace X] [DecidableEq N] {x : X}

private theorem top_genLoop_transAt_homotopic_of_square (i : N) (a b c d : GenLoop N X x)
    (F : C(I × I, GenLoop {j : N // j ≠ i} X x))
    (hbottom : ∀ t, F (0, t) = GenLoop.toLoop i a t)
    (htop : ∀ t, F (1, t) = GenLoop.toLoop i b t)
    (hleft : ∀ t, F (t, 0) = GenLoop.toLoop i c t)
    (hright : ∀ t, F (t, 1) = GenLoop.toLoop i d t) :
    GenLoop.Homotopic (GenLoop.transAt i a d) (GenLoop.transAt i c b) := by
  apply GenLoop.homotopicFrom i
  rw [← GenLoop.fromLoop_trans_toLoop, GenLoop.to_from,
    ← GenLoop.fromLoop_trans_toLoop, GenLoop.to_from]
  exact square_boundary_homotopic (GenLoop.toLoop i a) (GenLoop.toLoop i b)
    (GenLoop.toLoop i c) (GenLoop.toLoop i d) F hbottom htop hleft hright

private theorem top_homotopyGroup_mul_eq_mul_of_square [Nonempty N] (i : N) (a b c d : GenLoop N X x)
    (F : C(I × I, GenLoop {j : N // j ≠ i} X x))
    (hbottom : ∀ t, F (0, t) = GenLoop.toLoop i a t)
    (htop : ∀ t, F (1, t) = GenLoop.toLoop i b t)
    (hleft : ∀ t, F (t, 0) = GenLoop.toLoop i c t)
    (hright : ∀ t, F (t, 1) = GenLoop.toLoop i d t) :
    ((· * ·) : _ → _ → HomotopyGroup N X x) ⟦d⟧ ⟦a⟧ =
      ((· * ·) : _ → _ → HomotopyGroup N X x) ⟦b⟧ ⟦c⟧ := by
  rw [HomotopyGroup.mul_spec (i := i), HomotopyGroup.mul_spec (i := i)]
  exact Quotient.sound (top_genLoop_transAt_homotopic_of_square i a b c d F
    hbottom htop hleft hright)

end scope_CubicalBoundary_1
end source_CubicalBoundary

/- Source: DifferentialGeometry.Topology.Simplex.CubicalBoundaryHomotopy
SHA-256: ffd3f7a73ebf14409dd6f290e3a846322f821d6b1e590881cda603685e0b1fb3
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_CubicalBoundaryHomotopy


open scoped unitInterval

section scope_CubicalBoundaryHomotopy_1
open DifferentialGeometry DifferentialGeometry.Simplex

private def p_CubicalBoundaryHomotopy_joinLine {X : Type*} [TopologicalSpace X]
    (f : C(stdSimplex ℝ (Fin 3), X)) :
    C(unitInterval × (unitInterval × unitInterval), X) where
  toFun p :=
    f ⟨(1 - (p.1 : ℝ)) • (sx_triangleJoinReverse p.2 : Fin 3 → ℝ) +
      (p.1 : ℝ) • (sx_triangleJoin (p.2.2, p.2.1) : Fin 3 → ℝ),
      (convex_stdSimplex ℝ _) (sx_triangleJoinReverse p.2).property
        (sx_triangleJoin (p.2.2, p.2.1)).property
        (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩
  continuous_toFun := by fun_prop

private theorem p_CubicalBoundaryHomotopy_joinLine_boundary {X : Type*} [TopologicalSpace X]
    (f : C(stdSimplex ℝ (Fin 3), X)) {x : X}
    (hf : ∀ y ∈ boundary (Fin 3), f y = x)
    {p : unitInterval × unitInterval × unitInterval}
    (hp : p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.2 = 0 ∨ p.2.2 = 1) :
    p_CubicalBoundaryHomotopy_joinLine f p = x := by
  apply hf
  rcases hp with h | h | h | h
  · refine ⟨2, ?_⟩
    change (1 - (p.1 : ℝ)) * (p.2.1 : ℝ) +
      (p.1 : ℝ) * ((p.2.2 : ℝ) * (p.2.1 : ℝ)) = 0
    simp [h]
  · refine ⟨1, ?_⟩
    change (1 - (p.1 : ℝ)) * ((1 - (p.2.1 : ℝ)) * (p.2.2 : ℝ)) +
      (p.1 : ℝ) * ((p.2.2 : ℝ) * (1 - (p.2.1 : ℝ))) = 0
    simp [h]
  · refine ⟨1, ?_⟩
    change (1 - (p.1 : ℝ)) * ((1 - (p.2.1 : ℝ)) * (p.2.2 : ℝ)) +
      (p.1 : ℝ) * ((p.2.2 : ℝ) * (1 - (p.2.1 : ℝ))) = 0
    simp [h]
  · refine ⟨0, ?_⟩
    change (1 - (p.1 : ℝ)) * ((1 - (p.2.1 : ℝ)) * (1 - (p.2.2 : ℝ))) +
      (p.1 : ℝ) * (1 - (p.2.2 : ℝ)) = 0
    simp [h]

private def sx_triangleJoinReverseHomotopyRel {X : Type*} [TopologicalSpace X]
    (f : C(stdSimplex ℝ (Fin 3), X)) {x : X}
    (hf : ∀ y ∈ boundary (Fin 3), f y = x) :
    (f.comp sx_triangleJoinReverse).HomotopyRel
      ((f.comp sx_triangleJoin).comp ⟨Prod.swap, continuous_swap⟩)
      {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1} where
  toContinuousMap := p_CubicalBoundaryHomotopy_joinLine f
  map_zero_left p := by
    change f _ = f (sx_triangleJoinReverse p)
    congr 1
    apply Subtype.ext
    funext i
    simp
    rfl
  map_one_left p := by
    change f _ = f (sx_triangleJoin (p.2, p.1))
    congr 1
    apply Subtype.ext
    funext i
    simp
    rfl
  prop' t p hp := by
    change p_CubicalBoundaryHomotopy_joinLine f (t, p) = f (sx_triangleJoinReverse p)
    rw [p_CubicalBoundaryHomotopy_joinLine_boundary f hf (p := (t, p)) hp]
    symm
    have he : p_CubicalBoundaryHomotopy_joinLine f (0, p) = f (sx_triangleJoinReverse p) := by
      change f _ = _
      congr 1
      apply Subtype.ext
      funext i
      simp
      rfl
    rw [← he]
    exact p_CubicalBoundaryHomotopy_joinLine_boundary f hf (p := (0, p)) hp

end scope_CubicalBoundaryHomotopy_1
end source_CubicalBoundaryHomotopy

/- Source: DifferentialGeometry.Topology.Homotopy.Reindex
SHA-256: ead8e75099e56f85b08c685a965f313e01a97d85887ad8212a159a757802569d
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_Reindex




open Set Function ContinuousMap
open scoped Topology

section scope_Reindex_1
open DifferentialGeometry DifferentialGeometry.Topology

variable {K N X : Type*} [TopologicalSpace X] [DecidableEq K] [DecidableEq N]


private theorem top_genLoop_reindex_transAt (e : K ≃ N) (x : X) (i : K) (p q : GenLoop K X x) :
    GenLoop.congr x e (GenLoop.transAt i p q) =
      GenLoop.transAt (e i) (GenLoop.congr x e p) (GenLoop.congr x e q) := by
  ext t
  change (GenLoop.transAt i p q) (t ∘ e) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy, Function.comp_apply]
  split_ifs
  · change p _ = p _
    exact congrArg p (update_comp_eq_of_injective t e.injective i _).symm
  · change q _ = q _
    exact congrArg q (update_comp_eq_of_injective t e.injective i _).symm


private def top_homotopyGroupReindexMulEquiv [Nonempty K] [Nonempty N] (e : K ≃ N) (x : X) :
    HomotopyGroup K X x ≃* HomotopyGroup N X x where
  toEquiv := Quotient.congr (GenLoop.congr x e).toEquiv
    (fun p q => (genLoopHomeomorph_homotopic_iff (GenLoop.congr x e) p q).symm)
  map_mul' a b := by
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        let i : K := Classical.arbitrary K
        let E : HomotopyGroup K X x ≃ HomotopyGroup N X x :=
          Quotient.congr (GenLoop.congr x e).toEquiv
            (fun p q => (genLoopHomeomorph_homotopic_iff (GenLoop.congr x e) p q).symm)
        have hmul := congrArg E (HomotopyGroup.mul_spec (i := i) (p := p) (q := q))
        refine hmul.trans ?_
        exact (congrArg (fun r : GenLoop N X x => (⟦r⟧ : HomotopyGroup N X x))
          (top_genLoop_reindex_transAt e x i q p)).trans
            (HomotopyGroup.mul_spec (i := e i) (p := GenLoop.congr x e p) (q := GenLoop.congr x e q)).symm

end scope_Reindex_1
end source_Reindex

/- Source: DifferentialGeometry.Topology.Homotopy.CoordinateSwap
SHA-256: 616acf63630347344955dab225b22831a7dce9caf7bd001fadfae3adacd6d8c0
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_CoordinateSwap


open Set ContinuousMap
open scoped unitInterval

section scope_CoordinateSwap_1
open DifferentialGeometry DifferentialGeometry.Topology

private def p_CoordinateSwap_squareSwapDenom (r : unitInterval) : ℝ :=
  (1 - (r : ℝ)) ^ 2 + (r : ℝ) ^ 2

private theorem p_CoordinateSwap_squareSwapDenom_pos (r : unitInterval) : 0 < p_CoordinateSwap_squareSwapDenom r := by
  dsimp [p_CoordinateSwap_squareSwapDenom]
  nlinarith [sq_nonneg ((r : ℝ) - 1 / 2)]

private def p_CoordinateSwap_squareSwapRaw (r : unitInterval) (v : Fin 2 → unitInterval) : Fin 2 → ℝ :=
  ![((1 - (r : ℝ)) * (2 * (v 1 : ℝ) - 1) - (r : ℝ) * (2 * (v 0 : ℝ) - 1)) /
      p_CoordinateSwap_squareSwapDenom r,
    ((1 - (r : ℝ)) * (2 * (v 0 : ℝ) - 1) + (r : ℝ) * (2 * (v 1 : ℝ) - 1)) /
      p_CoordinateSwap_squareSwapDenom r]

private theorem p_CoordinateSwap_squareSwapRaw_inverse_zero (r : unitInterval) (v : Fin 2 → unitInterval) :
    (1 - (r : ℝ)) * p_CoordinateSwap_squareSwapRaw r v 1 - (r : ℝ) * p_CoordinateSwap_squareSwapRaw r v 0 =
      2 * (v 0 : ℝ) - 1 := by
  simp only [p_CoordinateSwap_squareSwapRaw, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ne_of_gt (p_CoordinateSwap_squareSwapDenom_pos r)]
  dsimp [p_CoordinateSwap_squareSwapDenom]
  ring

private theorem p_CoordinateSwap_squareSwapRaw_inverse_one (r : unitInterval) (v : Fin 2 → unitInterval) :
    (1 - (r : ℝ)) * p_CoordinateSwap_squareSwapRaw r v 0 + (r : ℝ) * p_CoordinateSwap_squareSwapRaw r v 1 =
      2 * (v 1 : ℝ) - 1 := by
  simp only [p_CoordinateSwap_squareSwapRaw, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ne_of_gt (p_CoordinateSwap_squareSwapDenom_pos r)]
  dsimp [p_CoordinateSwap_squareSwapDenom]
  ring

private def p_CoordinateSwap_squareSwapParam :
    C(unitInterval × (Fin 2 → unitInterval), Fin 2 → unitInterval) where
  toFun p i := projIcc 0 1 zero_le_one ((p_CoordinateSwap_squareSwapRaw p.1 p.2 i + 1) / 2)
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply continuous_projIcc.comp
    apply Continuous.div_const
    apply Continuous.add_const
    have hd : Continuous (fun p : unitInterval × (Fin 2 → unitInterval) => p_CoordinateSwap_squareSwapDenom p.1) := by
      dsimp [p_CoordinateSwap_squareSwapDenom]
      fun_prop
    fin_cases i <;> dsimp [p_CoordinateSwap_squareSwapRaw] <;>
      exact Continuous.div (by fun_prop) hd (fun p => ne_of_gt (p_CoordinateSwap_squareSwapDenom_pos p.1))

private theorem p_CoordinateSwap_convex_combo_strict (r : unitInterval) (a b : ℝ)
    (ha : -1 < a ∧ a < 1) (hb : -1 < b ∧ b < 1) :
    -1 < (1 - (r : ℝ)) * a + (r : ℝ) * b ∧
      (1 - (r : ℝ)) * a + (r : ℝ) * b < 1 := by
  exact convex_Ioo (-1 : ℝ) 1 ha hb (sub_nonneg.mpr r.property.2) r.property.1 (by ring)

private theorem p_CoordinateSwap_squareSwapParam_boundary (r : unitInterval) (v : Fin 2 → unitInterval)
    (hv : v ∈ Cube.boundary (Fin 2)) : p_CoordinateSwap_squareSwapParam (r, v) ∈ Cube.boundary (Fin 2) := by
  by_contra h
  have hi (i : Fin 2) : -1 < p_CoordinateSwap_squareSwapRaw r v i ∧ p_CoordinateSwap_squareSwapRaw r v i < 1 := by
    have h0 : ¬ p_CoordinateSwap_squareSwapParam (r, v) i = 0 := fun hi => h ⟨i, Or.inl hi⟩
    have h1 : ¬ p_CoordinateSwap_squareSwapParam (r, v) i = 1 := fun hi => h ⟨i, Or.inr hi⟩
    have hlo : 0 < (p_CoordinateSwap_squareSwapRaw r v i + 1) / 2 := by
      by_contra hh
      apply h0
      exact projIcc_of_le_left zero_le_one (le_of_not_gt hh)
    have hhi : (p_CoordinateSwap_squareSwapRaw r v i + 1) / 2 < 1 := by
      by_contra hh
      apply h1
      exact projIcc_of_right_le zero_le_one (le_of_not_gt hh)
    constructor <;> linarith
  have hzero := p_CoordinateSwap_convex_combo_strict r (p_CoordinateSwap_squareSwapRaw r v 1) (-p_CoordinateSwap_squareSwapRaw r v 0)
    (hi 1) (by constructor <;> linarith [(hi 0).1, (hi 0).2])
  have hone := p_CoordinateSwap_convex_combo_strict r (p_CoordinateSwap_squareSwapRaw r v 0) (p_CoordinateSwap_squareSwapRaw r v 1) (hi 0) (hi 1)
  rw [mul_neg, ← sub_eq_add_neg, p_CoordinateSwap_squareSwapRaw_inverse_zero] at hzero
  rw [p_CoordinateSwap_squareSwapRaw_inverse_one] at hone
  rcases hv with ⟨i, hi⟩
  fin_cases i <;> rcases hi with hi | hi
  · change v 0 = 0 at hi
    rw [hi] at hzero
    norm_num at hzero
  · change v 0 = 1 at hi
    rw [hi] at hzero
    norm_num at hzero
  · change v 1 = 0 at hi
    rw [hi] at hone
    norm_num at hone
  · change v 1 = 1 at hi
    rw [hi] at hone
    norm_num at hone

private theorem p_CoordinateSwap_squareSwapParam_zero (v : Fin 2 → unitInterval) :
    p_CoordinateSwap_squareSwapParam (0, v) = fun i => v ((Equiv.swap (0 : Fin 2) 1) i) := by
  funext i
  fin_cases i
  · change projIcc 0 1 zero_le_one _ = v 1
    convert projIcc_of_mem zero_le_one (v 1).property using 1
    simp [p_CoordinateSwap_squareSwapRaw, p_CoordinateSwap_squareSwapDenom]
  · change projIcc 0 1 zero_le_one _ = v 0
    convert projIcc_of_mem zero_le_one (v 0).property using 1
    simp [p_CoordinateSwap_squareSwapRaw, p_CoordinateSwap_squareSwapDenom]

private theorem p_CoordinateSwap_squareSwapParam_one (v : Fin 2 → unitInterval) :
    p_CoordinateSwap_squareSwapParam (1, v) = fun i => if i = 0 then unitInterval.symm (v 0) else v i := by
  funext i
  fin_cases i
  · change projIcc 0 1 zero_le_one ((p_CoordinateSwap_squareSwapRaw 1 v 0 + 1) / 2) = unitInterval.symm (v 0)
    have he : (p_CoordinateSwap_squareSwapRaw 1 v 0 + 1) / 2 = (unitInterval.symm (v 0) : ℝ) := by
      norm_num [p_CoordinateSwap_squareSwapRaw, p_CoordinateSwap_squareSwapDenom, unitInterval.symm]
      ring
    rw [he]
    exact projIcc_of_mem zero_le_one (unitInterval.symm (v 0)).property
  · change projIcc 0 1 zero_le_one _ = v 1
    convert projIcc_of_mem zero_le_one (v 1).property using 1
    simp [p_CoordinateSwap_squareSwapRaw, p_CoordinateSwap_squareSwapDenom]


private def p_CoordinateSwap_cubeSwapParam {N : Type*} [DecidableEq N] (i j : N) :
    C(unitInterval × (N → unitInterval), N → unitInterval) where
  toFun p k := if k = i then p_CoordinateSwap_squareSwapParam (p.1, ![p.2 i, p.2 j]) 0
    else if k = j then p_CoordinateSwap_squareSwapParam (p.1, ![p.2 i, p.2 j]) 1 else p.2 k
  continuous_toFun := by
    apply continuous_pi
    intro k
    split_ifs <;> fun_prop

private theorem p_CoordinateSwap_cubeSwapParam_boundary {N : Type*} [DecidableEq N] (i j : N) (hij : i ≠ j)
    (r : unitInterval) (v : N → unitInterval) (hv : v ∈ Cube.boundary N) :
    p_CoordinateSwap_cubeSwapParam i j (r,v) ∈ Cube.boundary N := by
  obtain ⟨k,hk⟩ := hv
  by_cases hki : k = i
  · subst k
    have hb : (![v i,v j] : Fin 2 → unitInterval) ∈ Cube.boundary (Fin 2) := ⟨0, by simpa using hk⟩
    obtain ⟨a,ha⟩ := p_CoordinateSwap_squareSwapParam_boundary r ![v i,v j] hb
    fin_cases a
    · exact ⟨i, by simpa [p_CoordinateSwap_cubeSwapParam] using ha⟩
    · exact ⟨j, by simpa [p_CoordinateSwap_cubeSwapParam, hij.symm] using ha⟩
  · by_cases hkj : k = j
    · subst k
      have hb : (![v i,v j] : Fin 2 → unitInterval) ∈ Cube.boundary (Fin 2) := ⟨1, by simpa using hk⟩
      obtain ⟨a,ha⟩ := p_CoordinateSwap_squareSwapParam_boundary r ![v i,v j] hb
      fin_cases a
      · exact ⟨i, by simpa [p_CoordinateSwap_cubeSwapParam] using ha⟩
      · exact ⟨j, by simpa [p_CoordinateSwap_cubeSwapParam, hij.symm] using ha⟩
    · exact ⟨k, by simpa [p_CoordinateSwap_cubeSwapParam, hki, hkj] using hk⟩

private theorem p_CoordinateSwap_cubeSwapParam_zero {N : Type*} [DecidableEq N] (i j : N) (hij : i ≠ j)
    (v : N → unitInterval) : p_CoordinateSwap_cubeSwapParam i j (0,v) = fun k => v ((Equiv.swap i j) k) := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [p_CoordinateSwap_cubeSwapParam, p_CoordinateSwap_squareSwapParam_zero]
  · by_cases hkj : k = j
    · subst k
      simp [p_CoordinateSwap_cubeSwapParam, p_CoordinateSwap_squareSwapParam_zero, hij.symm]
    · simp [p_CoordinateSwap_cubeSwapParam, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem p_CoordinateSwap_cubeSwapParam_one {N : Type*} [DecidableEq N] (i j : N) (hij : i ≠ j)
    (v : N → unitInterval) :
    p_CoordinateSwap_cubeSwapParam i j (1,v) = fun k => if k = i then unitInterval.symm (v i) else v k := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [p_CoordinateSwap_cubeSwapParam, p_CoordinateSwap_squareSwapParam_one]
  · by_cases hkj : k = j
    · subst k
      simp [p_CoordinateSwap_cubeSwapParam, p_CoordinateSwap_squareSwapParam_one, hij.symm]
    · simp [p_CoordinateSwap_cubeSwapParam, hki, hkj]

private def top_genLoopSwapHomotopyRelOfNe {N X : Type*} [DecidableEq N] [TopologicalSpace X] {x : X}
    (i j : N) (hij : i ≠ j) (p : GenLoop N X x) :
    (GenLoop.congr x (Equiv.swap i j) p).val.HomotopyRel
      (GenLoop.symmAt i p).val (Cube.boundary N) where
  toContinuousMap := p.val.comp (p_CoordinateSwap_cubeSwapParam i j)
  map_zero_left v := by
    change p (p_CoordinateSwap_cubeSwapParam i j (0,v)) = _
    rw [p_CoordinateSwap_cubeSwapParam_zero i j hij]
    rfl
  map_one_left v := by
    change p (p_CoordinateSwap_cubeSwapParam i j (1,v)) = _
    rw [p_CoordinateSwap_cubeSwapParam_one i j hij]
    rfl
  prop' r v hv := by
    change p (p_CoordinateSwap_cubeSwapParam i j (r,v)) = _
    rw [GenLoop.boundary p _ (p_CoordinateSwap_cubeSwapParam_boundary i j hij r v hv)]
    exact (GenLoop.boundary (GenLoop.congr x (Equiv.swap i j) p) v hv).symm

private theorem top_homotopyGroup_swap_eq_inv_of_ne {N X : Type*} [DecidableEq N] [TopologicalSpace X]
    {x : X} (i j : N) (hij : i ≠ j) (p : GenLoop N X x) [Nonempty N] :
    (⟦GenLoop.congr x (Equiv.swap i j) p⟧ : HomotopyGroup N X x) =
      ((⟦p⟧)⁻¹ : HomotopyGroup N X x) := by
  rw [HomotopyGroup.inv_spec (i := i)]
  exact Quotient.sound ⟨top_genLoopSwapHomotopyRelOfNe i j hij p⟩

private def top_genLoopSwapHomotopyRel {X : Type*} [TopologicalSpace X] {x : X}
    (p : GenLoop (Fin 2) X x) :
    (GenLoop.congr x (Equiv.swap (0 : Fin 2) 1) p).val.HomotopyRel
      (GenLoop.symmAt 0 p).val (Cube.boundary (Fin 2)) :=
  top_genLoopSwapHomotopyRelOfNe 0 1 (by decide) p

private theorem top_homotopyGroup_swap_eq_inv {X : Type*} [TopologicalSpace X] {x : X}
    (p : GenLoop (Fin 2) X x) :
    (⟦GenLoop.congr x (Equiv.swap (0 : Fin 2) 1) p⟧ : HomotopyGroup (Fin 2) X x) =
      ((⟦p⟧)⁻¹ : HomotopyGroup (Fin 2) X x) :=
  top_homotopyGroup_swap_eq_inv_of_ne 0 1 (by decide) p

end scope_CoordinateSwap_1
end source_CoordinateSwap

/- Source: DifferentialGeometry.Topology.Simplex.TetrahedronHomotopyRelation
SHA-256: 29d034cbf0c89e3ea190d66dc9af8bda76d9abb76bc3337f1d6475906e7418c0
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TetrahedronHomotopyRelation

open Set ContinuousMap
open scoped unitInterval
section scope_TetrahedronHomotopyRelation_1
open DifferentialGeometry DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {x : X}

private abbrev p_TetrahedronHomotopyRelation_Other := {j : Fin 2 // j ≠ 0}

private theorem p_TetrahedronHomotopyRelation_other_eq (j : p_TetrahedronHomotopyRelation_Other) : j = ⟨1, by decide⟩ := by
  apply Subtype.ext
  have h := j.property
  rcases j with ⟨j, hj⟩
  fin_cases j <;> simp_all

private def p_TetrahedronHomotopyRelation_cubeLoop (G : C(I × I × I, X))
    (hG : ∀ s t u, (s = 0 ∨ s = 1) ∨
      ((t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1)) → G (s, t, u) = x)
    (t u : I) : GenLoop p_TetrahedronHomotopyRelation_Other X x :=
  ⟨⟨fun v => G (v ⟨1, by decide⟩, t, u), by fun_prop⟩, by
    rintro v ⟨i, hi⟩
    rw [p_TetrahedronHomotopyRelation_other_eq i] at hi
    exact hG _ _ _ (Or.inl hi)⟩

private def p_TetrahedronHomotopyRelation_cubeFace0 (G : C(I × I × I, X))
    (hG : ∀ s t u, (s = 0 ∨ s = 1) ∨
      ((t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1)) → G (s, t, u) = x) :
    GenLoop (Fin 2) X x :=
  ⟨⟨fun v => G (v 1, 0, v 0), by fun_prop⟩, by
    rintro v ⟨i, hi⟩
    fin_cases i
    · exact hG _ _ _ (Or.inr ⟨Or.inl rfl, hi⟩)
    · exact hG _ _ _ (Or.inl hi)⟩

private def p_TetrahedronHomotopyRelation_cubeFace1 (G : C(I × I × I, X))
    (hG : ∀ s t u, (s = 0 ∨ s = 1) ∨
      ((t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1)) → G (s, t, u) = x) :
    GenLoop (Fin 2) X x :=
  ⟨⟨fun v => G (v 1, 1, v 0), by fun_prop⟩, by
    rintro v ⟨i, hi⟩
    fin_cases i
    · exact hG _ _ _ (Or.inr ⟨Or.inr rfl, hi⟩)
    · exact hG _ _ _ (Or.inl hi)⟩

private def p_TetrahedronHomotopyRelation_cubeFace2 (G : C(I × I × I, X))
    (hG : ∀ s t u, (s = 0 ∨ s = 1) ∨
      ((t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1)) → G (s, t, u) = x) :
    GenLoop (Fin 2) X x :=
  ⟨⟨fun v => G (v 1, v 0, 0), by fun_prop⟩, by
    rintro v ⟨i, hi⟩
    fin_cases i
    · exact hG _ _ _ (Or.inr ⟨hi, Or.inl rfl⟩)
    · exact hG _ _ _ (Or.inl hi)⟩

private def p_TetrahedronHomotopyRelation_cubeFace3 (G : C(I × I × I, X))
    (hG : ∀ s t u, (s = 0 ∨ s = 1) ∨
      ((t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1)) → G (s, t, u) = x) :
    GenLoop (Fin 2) X x :=
  ⟨⟨fun v => G (v 1, v 0, 1), by fun_prop⟩, by
    rintro v ⟨i, hi⟩
    fin_cases i
    · exact hG _ _ _ (Or.inr ⟨hi, Or.inr rfl⟩)
    · exact hG _ _ _ (Or.inl hi)⟩

private theorem p_TetrahedronHomotopyRelation_homotopyGroup_cube_faces_relation
    (G : C(I × I × I, X))
    (hG : ∀ s t u, (s = 0 ∨ s = 1) ∨
      ((t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1)) → G (s, t, u) = x) :
    ((· * ·) : _ → _ → HomotopyGroup (Fin 2) X x)
        ⟦p_TetrahedronHomotopyRelation_cubeFace3 G hG⟧ ⟦p_TetrahedronHomotopyRelation_cubeFace0 G hG⟧ =
      ((· * ·) : _ → _ → HomotopyGroup (Fin 2) X x)
        ⟦p_TetrahedronHomotopyRelation_cubeFace1 G hG⟧ ⟦p_TetrahedronHomotopyRelation_cubeFace2 G hG⟧ := by
  let H : C(I × I, GenLoop p_TetrahedronHomotopyRelation_Other X x) :=
    ⟨fun p => p_TetrahedronHomotopyRelation_cubeLoop G hG p.1 p.2, by
      apply Continuous.subtype_mk
      apply continuous_of_continuous_uncurry
      change Continuous (fun p : (I × I) × (p_TetrahedronHomotopyRelation_Other → I) =>
        G (p.2 ⟨1, by decide⟩, p.1.1, p.1.2))
      fun_prop⟩
  apply top_homotopyGroup_mul_eq_mul_of_square (i := 0)
    (a := p_TetrahedronHomotopyRelation_cubeFace0 G hG) (b := p_TetrahedronHomotopyRelation_cubeFace1 G hG)
    (c := p_TetrahedronHomotopyRelation_cubeFace2 G hG) (d := p_TetrahedronHomotopyRelation_cubeFace3 G hG) H
  · intro t
    ext v
    change G (v ⟨1, by decide⟩, 0, t) = G ((Cube.insertAt (0 : Fin 2) (t, v)) 1, 0, (Cube.insertAt (0 : Fin 2) (t, v)) 0)
    simp
  · intro t
    ext v
    change G (v ⟨1, by decide⟩, 1, t) = G ((Cube.insertAt (0 : Fin 2) (t, v)) 1, 1, (Cube.insertAt (0 : Fin 2) (t, v)) 0)
    simp
  · intro t
    ext v
    change G (v ⟨1, by decide⟩, t, 0) = G ((Cube.insertAt (0 : Fin 2) (t, v)) 1, (Cube.insertAt (0 : Fin 2) (t, v)) 0, 0)
    simp
  · intro t
    ext v
    change G (v ⟨1, by decide⟩, t, 1) = G ((Cube.insertAt (0 : Fin 2) (t, v)) 1, (Cube.insertAt (0 : Fin 2) (t, v)) 0, 1)
    simp

private def p_TetrahedronHomotopyRelation_tetrahedronFace (F : C(stdSimplex ℝ (Fin 4), X)) (i : Fin 4) :
    C(stdSimplex ℝ (Fin 3), X) :=
  F.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

private theorem p_TetrahedronHomotopyRelation_tetrahedronFace_boundary (F : C(stdSimplex ℝ (Fin 4), X))
    (hF : ∀ p : sx_tetrahedronOneSkeleton, F p.val = x) (i : Fin 4) :
    ∀ p ∈ Simplex.boundary (Fin 3), p_TetrahedronHomotopyRelation_tetrahedronFace F i p = x := by
  intro p hp
  exact hF (sx_faceBoundaryIntoTetrahedronOneSkeleton i ⟨p, hp⟩)

private theorem p_TetrahedronHomotopyRelation_tetrahedronJoin_skeleton (F : C(stdSimplex ℝ (Fin 4), X))
    (hF : ∀ p : sx_tetrahedronOneSkeleton, F p.val = x) :
    ∀ s t u, (s = 0 ∨ s = 1) ∨
      ((t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1)) →
        (F.comp sx_tetrahedronJoin) (s, t, u) = x := by
  intro s t u h
  apply hF ⟨sx_tetrahedronJoin (s,t,u), ?_⟩
  rcases h with (rfl | rfl) | ⟨(rfl | rfl), (rfl | rfl)⟩
  · exact ⟨2, 3, by decide, by simp [sx_tetrahedronJoin], by simp [sx_tetrahedronJoin]⟩
  · exact ⟨0, 1, by decide, by simp [sx_tetrahedronJoin], by simp [sx_tetrahedronJoin]⟩
  · exact ⟨1, 3, by decide, by simp [sx_tetrahedronJoin], by simp [sx_tetrahedronJoin]⟩
  · exact ⟨1, 2, by decide, by simp [sx_tetrahedronJoin], by simp [sx_tetrahedronJoin]⟩
  · exact ⟨0, 3, by decide, by simp [sx_tetrahedronJoin], by simp [sx_tetrahedronJoin]⟩
  · exact ⟨0, 2, by decide, by simp [sx_tetrahedronJoin], by simp [sx_tetrahedronJoin]⟩

private theorem p_TetrahedronHomotopyRelation_cubeFace0_tetrahedron (F : C(stdSimplex ℝ (Fin 4), X))
    (hF : ∀ p : sx_tetrahedronOneSkeleton, F p.val = x) :
    p_TetrahedronHomotopyRelation_cubeFace0 (F.comp sx_tetrahedronJoin) (p_TetrahedronHomotopyRelation_tetrahedronJoin_skeleton F hF) =
      GenLoop.congr x (Equiv.swap (0 : Fin 2) 1)
        (sx_triangleGenLoop (p_TetrahedronHomotopyRelation_tetrahedronFace F 1) x (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 1)) := by
  ext v
  change F (sx_tetrahedronJoin (v 1, 0, v 0)) =
    F (stdSimplex.map (1 : Fin 4).succAbove
      (sx_triangleJoin (v ((Equiv.swap (0 : Fin 2) 1) 0),
        v ((Equiv.swap (0 : Fin 2) 1) 1))))
  simp only [sx_tetrahedronJoin_middle_zero, Equiv.swap_apply_left, Equiv.swap_apply_right]

private theorem p_TetrahedronHomotopyRelation_cubeFace1_tetrahedron (F : C(stdSimplex ℝ (Fin 4), X))
    (hF : ∀ p : sx_tetrahedronOneSkeleton, F p.val = x) :
    p_TetrahedronHomotopyRelation_cubeFace1 (F.comp sx_tetrahedronJoin) (p_TetrahedronHomotopyRelation_tetrahedronJoin_skeleton F hF) =
      GenLoop.congr x (Equiv.swap (0 : Fin 2) 1)
        (sx_triangleGenLoop (p_TetrahedronHomotopyRelation_tetrahedronFace F 0) x (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 0)) := by
  ext v
  change F (sx_tetrahedronJoin (v 1, 1, v 0)) =
    F (stdSimplex.map (0 : Fin 4).succAbove
      (sx_triangleJoin (v ((Equiv.swap (0 : Fin 2) 1) 0),
        v ((Equiv.swap (0 : Fin 2) 1) 1))))
  simp only [sx_tetrahedronJoin_middle_one, Equiv.swap_apply_left, Equiv.swap_apply_right]

private def p_TetrahedronHomotopyRelation_cubeFace2HomotopyRel (F : C(stdSimplex ℝ (Fin 4), X))
    (hF : ∀ p : sx_tetrahedronOneSkeleton, F p.val = x) :
    (p_TetrahedronHomotopyRelation_cubeFace2 (F.comp sx_tetrahedronJoin) (p_TetrahedronHomotopyRelation_tetrahedronJoin_skeleton F hF)).val.HomotopyRel
      (sx_triangleGenLoop (p_TetrahedronHomotopyRelation_tetrahedronFace F 3) x (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 3)).val
      (Cube.boundary (Fin 2)) where
  toContinuousMap :=
    (sx_triangleJoinReverseHomotopyRel (p_TetrahedronHomotopyRelation_tetrahedronFace F 3)
      (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 3)).toContinuousMap.comp
        ⟨fun p => (p.1, p.2 1, p.2 0), by fun_prop⟩
  map_zero_left v := by
    change (sx_triangleJoinReverseHomotopyRel (p_TetrahedronHomotopyRelation_tetrahedronFace F 3)
      (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 3)) (0, v 1, v 0) = _
    rw [ContinuousMap.HomotopyWith.apply_zero]
    change F (stdSimplex.map (3 : Fin 4).succAbove
      (sx_triangleJoinReverse (v 1, v 0))) =
        F (sx_tetrahedronJoin (v 1, v 0, 0))
    rw [sx_tetrahedronJoin_last_zero]
  map_one_left v := by
    change (sx_triangleJoinReverseHomotopyRel (p_TetrahedronHomotopyRelation_tetrahedronFace F 3)
      (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 3)) (1, v 1, v 0) = _
    rw [ContinuousMap.HomotopyWith.apply_one]
    rfl
  prop' t v hv := by
    change (sx_triangleJoinReverseHomotopyRel (p_TetrahedronHomotopyRelation_tetrahedronFace F 3)
      (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 3)) (t, v 1, v 0) = _
    have hb : (v 1, v 0) ∈ {p : I × I | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by
      obtain ⟨j, hj⟩ := hv
      fin_cases j
      · exact Or.inr (Or.inr hj)
      · rcases hj with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    rw [ContinuousMap.HomotopyRel.eq_fst _ t hb]
    change F (stdSimplex.map (3 : Fin 4).succAbove
      (sx_triangleJoinReverse (v 1, v 0))) =
        F (sx_tetrahedronJoin (v 1, v 0, 0))
    rw [sx_tetrahedronJoin_last_zero]

private def p_TetrahedronHomotopyRelation_cubeFace3HomotopyRel (F : C(stdSimplex ℝ (Fin 4), X))
    (hF : ∀ p : sx_tetrahedronOneSkeleton, F p.val = x) :
    (p_TetrahedronHomotopyRelation_cubeFace3 (F.comp sx_tetrahedronJoin) (p_TetrahedronHomotopyRelation_tetrahedronJoin_skeleton F hF)).val.HomotopyRel
      (sx_triangleGenLoop (p_TetrahedronHomotopyRelation_tetrahedronFace F 2) x (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 2)).val
      (Cube.boundary (Fin 2)) where
  toContinuousMap :=
    (sx_triangleJoinReverseHomotopyRel (p_TetrahedronHomotopyRelation_tetrahedronFace F 2)
      (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 2)).toContinuousMap.comp
        ⟨fun p => (p.1, p.2 1, p.2 0), by fun_prop⟩
  map_zero_left v := by
    change (sx_triangleJoinReverseHomotopyRel (p_TetrahedronHomotopyRelation_tetrahedronFace F 2)
      (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 2)) (0, v 1, v 0) = _
    rw [ContinuousMap.HomotopyWith.apply_zero]
    change F (stdSimplex.map (2 : Fin 4).succAbove
      (sx_triangleJoinReverse (v 1, v 0))) =
        F (sx_tetrahedronJoin (v 1, v 0, 1))
    rw [sx_tetrahedronJoin_last_one]
  map_one_left v := by
    change (sx_triangleJoinReverseHomotopyRel (p_TetrahedronHomotopyRelation_tetrahedronFace F 2)
      (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 2)) (1, v 1, v 0) = _
    rw [ContinuousMap.HomotopyWith.apply_one]
    rfl
  prop' t v hv := by
    change (sx_triangleJoinReverseHomotopyRel (p_TetrahedronHomotopyRelation_tetrahedronFace F 2)
      (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF 2)) (t, v 1, v 0) = _
    have hb : (v 1, v 0) ∈ {p : I × I | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by
      obtain ⟨j, hj⟩ := hv
      fin_cases j
      · exact Or.inr (Or.inr hj)
      · rcases hj with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    rw [ContinuousMap.HomotopyRel.eq_fst _ t hb]
    change F (stdSimplex.map (2 : Fin 4).succAbove
      (sx_triangleJoinReverse (v 1, v 0))) =
        F (sx_tetrahedronJoin (v 1, v 0, 1))
    rw [sx_tetrahedronJoin_last_one]

private theorem top_triangleGenLoop_tetrahedron_face_relation
    (F : C(stdSimplex ℝ (Fin 4), X))
    (hF : ∀ p : sx_tetrahedronOneSkeleton, F p.val = x) :
    let q : Fin 4 → HomotopyGroup (Fin 2) X x := fun i =>
      (⟦sx_triangleGenLoop
        (F.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩) x
        (fun p hp => hF (sx_faceBoundaryIntoTetrahedronOneSkeleton i ⟨p, hp⟩))⟧ :
          HomotopyGroup (Fin 2) X x)
    q 0 * q 2 = q 1 * q 3 := by
  let q : Fin 4 → HomotopyGroup (Fin 2) X x := fun i =>
    (⟦sx_triangleGenLoop (p_TetrahedronHomotopyRelation_tetrahedronFace F i) x (p_TetrahedronHomotopyRelation_tetrahedronFace_boundary F hF i)⟧ :
      HomotopyGroup (Fin 2) X x)
  change q 0 * q 2 = q 1 * q 3
  have h := p_TetrahedronHomotopyRelation_homotopyGroup_cube_faces_relation (F.comp sx_tetrahedronJoin)
    (p_TetrahedronHomotopyRelation_tetrahedronJoin_skeleton F hF)
  have h2 : (⟦p_TetrahedronHomotopyRelation_cubeFace2 (F.comp sx_tetrahedronJoin) (p_TetrahedronHomotopyRelation_tetrahedronJoin_skeleton F hF)⟧ :
      HomotopyGroup (Fin 2) X x) = q 3 :=
    Quotient.sound ⟨p_TetrahedronHomotopyRelation_cubeFace2HomotopyRel F hF⟩
  have h3 : (⟦p_TetrahedronHomotopyRelation_cubeFace3 (F.comp sx_tetrahedronJoin) (p_TetrahedronHomotopyRelation_tetrahedronJoin_skeleton F hF)⟧ :
      HomotopyGroup (Fin 2) X x) = q 2 :=
    Quotient.sound ⟨p_TetrahedronHomotopyRelation_cubeFace3HomotopyRel F hF⟩
  rw [p_TetrahedronHomotopyRelation_cubeFace0_tetrahedron F hF, p_TetrahedronHomotopyRelation_cubeFace1_tetrahedron F hF,
    top_homotopyGroup_swap_eq_inv, top_homotopyGroup_swap_eq_inv, h2, h3] at h
  change q 2 * (q 1)⁻¹ = (q 0)⁻¹ * q 3 at h
  calc
    q 0 * q 2 = q 0 * (q 2 * (q 1)⁻¹) * q 1 := by simp [mul_assoc]
    _ = q 0 * ((q 0)⁻¹ * q 3) * q 1 := by rw [h]
    _ = q 1 * q 3 := by simp [mul_comm]

end scope_TetrahedronHomotopyRelation_1
end source_TetrahedronHomotopyRelation

/- Source: DifferentialGeometry.Topology.Homology.TriangleSphereRelation
SHA-256: bdbdaa60bbdc94477abb1b06fed6dfd8b021bb9640327d2f947768549bb917f4
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TriangleSphereRelation

section scope_TriangleSphereRelation_1
open DifferentialGeometry DifferentialGeometry.Topology
open CategoryTheory AlgebraicTopology
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private theorem top_integralSingularTriangleSphereClass_face_relation
    (x : X) (tau : integralSingularSimplex 3 X) :
    top_integralSingularTriangleSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 tau) *
      top_integralSingularTriangleSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 tau) =
    top_integralSingularTriangleSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 tau) *
      top_integralSingularTriangleSphereClass x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 tau) := by
  obtain ⟨G, hG, hfaces⟩ := top_exists_terminal_tetrahedron_faces x tau
  have heq (i : Fin 4) := top_integralSingularTriangleSphereClass_eq_triangleGenLoop x
    ((TopCat.toSSet.obj (TopCat.of X)).δ i tau)
    (G.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩)
    (fun p hp => hG (sx_faceBoundaryIntoTetrahedronOneSkeleton i ⟨p, hp⟩))
    (hfaces i)
  rw [heq 0, heq 2, heq 1, heq 3]
  exact top_triangleGenLoop_tetrahedron_face_relation G hG

end scope_TriangleSphereRelation_1
end source_TriangleSphereRelation

/- Source: DifferentialGeometry.Topology.Homology.TriangleSphereHomologyPairing
SHA-256: 348889f731fb0a1bf7e6376c11b0e9ee0e908239c37c44303c0b7e6473635397
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TriangleSphereHomologyPairing


open CategoryTheory AlgebraicTopology
open scoped Simplicial

section scope_TriangleSphereHomologyPairing_1
open DifferentialGeometry DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private def top_integralSingularTriangleSpherePairing (x : X) :
    (integralSingularChains X).X 2 →ₗ[ℤ] Additive (HomotopyGroup (Fin 2) X x) :=
  (integralSingularChainBasis 2 X).constr ℕ
    (fun σ => Additive.ofMul (top_integralSingularTriangleSphereClass x σ))

private theorem top_integralSingularTriangleSpherePairing_simplex (x : X) (σ : integralSingularSimplex 2 X) :
    top_integralSingularTriangleSpherePairing x (integralSimplexChain 2 σ) =
      Additive.ofMul (top_integralSingularTriangleSphereClass x σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 2 X).constr_basis ℕ _ σ

variable (x : X)

private theorem top_integralSingularTriangleSpherePairing_boundary (b : (integralSingularChains X).X 3) :
    top_integralSingularTriangleSpherePairing x ((integralSingularChains X).d 3 2 b) = 0 := by
  have heq : (top_integralSingularTriangleSpherePairing x).comp
      ((integralSingularChains X).d 3 2).hom = 0 := by
    apply (integralSingularChainBasis 3 X).ext
    intro τ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply, LinearMap.zero_apply]
    rw [integralSimplexChain_boundary, map_sum]
    simp only [map_zsmul, top_integralSingularTriangleSpherePairing_simplex]
    rw [Fin.sum_univ_four]
    norm_num
    have h := congrArg Additive.ofMul (top_integralSingularTriangleSphereClass_face_relation x τ)
    change Additive.ofMul (top_integralSingularTriangleSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) +
      Additive.ofMul (top_integralSingularTriangleSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) =
      Additive.ofMul (top_integralSingularTriangleSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ)) +
      Additive.ofMul (top_integralSingularTriangleSphereClass x
        ((TopCat.toSSet.obj (TopCat.of X)).δ 3 τ)) at h
    have hz := sub_eq_zero.mpr h
    convert hz using 1
    abel
  exact LinearMap.congr_fun heq b

private theorem p_TriangleSphereHomologyPairing_integralSingularTriangleSpherePairing_range_le_ker :
    LinearMap.range (integralSingularBoundaryToCycles 1 X) ≤
      ((top_integralSingularTriangleSpherePairing x).comp
        (Submodule.subtype (integralSingularCycles 1 X))).ker := by
  rw [LinearMap.range_le_ker_iff]
  apply LinearMap.ext
  intro b
  rw [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    integralSingularBoundaryToCycles_coe, top_integralSingularTriangleSpherePairing_boundary x]

private def top_integralSingularTriangleSphereHomologyPairing :
    integralSingularHomology 2 X →+ Additive (HomotopyGroup (Fin 2) X x) :=
  AddMonoidHom.mk' (fun y =>
    (Submodule.liftQ (LinearMap.range (integralSingularBoundaryToCycles 1 X))
      ((top_integralSingularTriangleSpherePairing x).comp (integralSingularCycles 1 X).subtype)
      (p_TriangleSphereHomologyPairing_integralSingularTriangleSpherePairing_range_le_ker x))
        ((integralSingularHomologyCycleEquiv 1 X) y)) (by
          intro y₁ y₂
          rw [map_add, map_add])

private theorem top_integralSingularTriangleSphereHomologyPairing_cycle (z : integralSingularCycles 1 X) :
    top_integralSingularTriangleSphereHomologyPairing x (integralSingularCycleClass 1 X z) =
      top_integralSingularTriangleSpherePairing x z.val := by
  change (Submodule.liftQ (LinearMap.range (integralSingularBoundaryToCycles 1 X))
      ((top_integralSingularTriangleSpherePairing x).comp (integralSingularCycles 1 X).subtype)
      (p_TriangleSphereHomologyPairing_integralSingularTriangleSpherePairing_range_le_ker x))
      ((integralSingularHomologyCycleEquiv 1 X) (integralSingularCycleClass 1 X z)) = _
  rw [integralSingularCycleClass, AddEquiv.apply_symm_apply, Submodule.liftQ_apply,
    LinearMap.comp_apply, Submodule.subtype_apply]

end scope_TriangleSphereHomologyPairing_1
end source_TriangleSphereHomologyPairing

/- Source: DifferentialGeometry.Topology.Homology.SphereFaceChains
SHA-256: bf7bf62b5cf7f7e844795422582c8c4e85d06b454079e3ab9f7cece8a96d9aa1
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_SphereFaceChains


open CategoryTheory AlgebraicTopology ContinuousMap
open scoped Simplicial

section scope_SphereFaceChains_1
open DifferentialGeometry DifferentialGeometry.Topology

universe u
variable {X : Type u} [TopologicalSpace X]

private def top_integralSingularSphereFace
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) (i : Fin 4) :
    integralSingularSimplex 2 X :=
  integralSingularSimplexMap 2 (f.comp (liftedHomotopySphereDown 1))
    (integralSingularSimplexMap 2 (top_simplexBoundarySphereMap 1)
      ((integralSingularSimplexEquiv 2 _).symm (top_simplexBoundaryFace 1 i)))

private theorem top_integralSingularSphereFace_apply
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) (i : Fin 4)
    (p : stdSimplex ℝ (Fin 3)) :
    integralSingularSimplexEquiv 2 X (top_integralSingularSphereFace f i) p =
      f (Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ⟨stdSimplex.map i.succAbove p, ⟨i, Simplex.map_succAbove_apply_pivot i p⟩⟩) := by
  simp only [top_integralSingularSphereFace, integralSingularSimplexMap_apply,
    Equiv.apply_symm_apply, ContinuousMap.comp_apply]
  rfl

private theorem top_integralSingularChainMap_simplexBoundarySphereChain
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) :
    (integralSingularChainMap (f.comp (liftedHomotopySphereDown 1))).f 2
      (top_simplexBoundarySphereChain.{u} 1) =
      ∑ i : Fin 4, (-1 : ℤ) ^ i.val • integralSimplexChain 2 (top_integralSingularSphereFace f i) := by
  rw [top_simplexBoundarySphereChain, top_simplexBoundaryChain, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, map_zsmul, integralSimplexChain_map, integralSimplexChain_map]
  rfl
end scope_SphereFaceChains_1
end source_SphereFaceChains

/- Source: DifferentialGeometry.Topology.Homology.TriangleConeHomotopy
SHA-256: fce4eba54ac935a4b3600891b7f06cd1ea60b3bfd89a04b6bea7044f8ba26934
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TriangleConeHomotopy


section scope_TriangleConeHomotopy_1
open DifferentialGeometry DifferentialGeometry.Topology

open CategoryTheory AlgebraicTopology
open scoped Simplicial

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private theorem top_exists_triangle_cone_edge_homotopy
    (x : X) (sigma : integralSingularSimplex 2 X) :
    ∃ g : C(stdSimplex ℝ (Fin 3), X),
      (∀ p ∈ Simplex.boundary (Fin 3), g p = x) ∧
      ∃ F : (integralSingularSimplexEquiv 2 X sigma).Homotopy g,
        ∀ (t : unitInterval) (i : Fin 3) (p : stdSimplex ℝ (Fin 2)),
          F (t, stdSimplex.map i.succAbove p) =
            top_integralSingularConeEdgeHomotopy x
              ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)
              (t, stdSimplexHomeomorphUnitInterval p) := by
  let H (i : Fin 3) : C(unitInterval × stdSimplex ℝ (Fin 2), X) :=
    (top_integralSingularConeEdgeHomotopy x
      ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)).comp
      ⟨fun z => (z.1, stdSimplexHomeomorphUnitInterval z.2),
        continuous_fst.prodMk (stdSimplexHomeomorphUnitInterval.continuous.comp continuous_snd)⟩
  have hface (i : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
      integralSingularSimplexEquiv 1 X ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma) p =
        integralSingularSimplexEquiv 2 X sigma (stdSimplex.map i.succAbove p) := by
    change (TopCat.of X).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma) p = _
    rw [TopCat.toSSetObjEquiv_δ_apply]
    rfl
  have hH (i : Fin 3) (j : Fin 2) (t : unitInterval) (p : stdSimplex ℝ (Fin 1)) :
      H i (t, stdSimplex.map j.succAbove p) =
        H (i.succAbove j) (t, stdSimplex.map (j.predAbove i).succAbove p) := by
    change top_integralSingularConeEdgeHomotopy x
        ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)
        (t, stdSimplexHomeomorphUnitInterval (stdSimplex.map j.succAbove p)) =
      top_integralSingularConeEdgeHomotopy x
        ((TopCat.toSSet.obj (TopCat.of X)).δ (i.succAbove j) sigma)
        (t, stdSimplexHomeomorphUnitInterval (stdSimplex.map (j.predAbove i).succAbove p))
    rw [top_integralSingularConeEdgeHomotopy_boundary x _ _
        ⟨j, Simplex.map_succAbove_apply_pivot j p⟩,
      top_integralSingularConeEdgeHomotopy_boundary x _ _
        ⟨j.predAbove i, Simplex.map_succAbove_apply_pivot (j.predAbove i) p⟩,
      hface, hface]
    have he : stdSimplex.map i.succAbove (stdSimplex.map j.succAbove p) =
        stdSimplex.map (i.succAbove j).succAbove
          (stdSimplex.map (j.predAbove i).succAbove p) := by
      rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
      congr 1
      funext k
      exact (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
    rw [he]
  have h₀ (i : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
      H i (0, p) = integralSingularSimplexEquiv 2 X sigma (stdSimplex.map i.succAbove p) := by
    change top_integralSingularConeEdgeHomotopy x
      ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)
      (0, stdSimplexHomeomorphUnitInterval p) = _
    rw [top_integralSingularConeEdgeHomotopy_zero]
    have h := integralPathSimplex_apply
      (integralSimplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)) p
    rw [integralPathSimplex_simplexPath] at h
    exact h.symm.trans (hface i p)
  obtain ⟨G, hG₀, hGs⟩ := sx_exists_continuous_homotopy_extension_of_faces
    0 (integralSingularSimplexEquiv 2 X sigma) H hH h₀
  let g : C(stdSimplex ℝ (Fin 3), X) := G.comp ⟨fun p => (1, p), continuous_const.prodMk continuous_id⟩
  have hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x := by
    intro p hp
    obtain ⟨i, hi⟩ := hp
    let q := Simplex.faceDelete i ⟨p, hi⟩
    have hq : stdSimplex.map i.succAbove q = p :=
      congrArg Subtype.val (Simplex.faceInsert_faceDelete i ⟨p, hi⟩)
    change G (1, p) = x
    rw [← hq, hGs]
    exact top_integralSingularConeEdgeHomotopy_one x _ _
  let F : (integralSingularSimplexEquiv 2 X sigma).Homotopy g :=
    { toContinuousMap := G
      map_zero_left := hG₀
      map_one_left := fun _ => rfl }
  exact ⟨g, hg, F, fun t i p => hGs i t p⟩

end scope_TriangleConeHomotopy_1
end source_TriangleConeHomotopy

/- Source: DifferentialGeometry.Topology.Homology.SphereConeNormalization
SHA-256: 29e1697ee74f17914d83d862a1353896a064b722666ceac80f06e3ecc84d35e9
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_SphereConeNormalization

section scope_SphereConeNormalization_1
open DifferentialGeometry DifferentialGeometry.Topology
open CategoryTheory AlgebraicTopology
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X]

private theorem p_SphereConeNormalization_sphereFace_compatible
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X))
    (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
    integralSingularSimplexEquiv 2 X (top_integralSingularSphereFace f i)
        (stdSimplex.map j.succAbove p) =
      integralSingularSimplexEquiv 2 X (top_integralSingularSphereFace f (i.succAbove j))
        (stdSimplex.map (j.predAbove i).succAbove p) := by
  rw [top_integralSingularSphereFace_apply, top_integralSingularSphereFace_apply,
    sx_boundary_face_point_eq]

private theorem p_SphereConeNormalization_sphereFace_face_eq
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X))
    (i : Fin 4) (j : Fin 3) :
    (TopCat.toSSet.obj (TopCat.of X)).δ j (top_integralSingularSphereFace f i) =
      (TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
        (top_integralSingularSphereFace f (i.succAbove j)) := by
  apply (integralSingularSimplexEquiv 1 X).injective
  apply ContinuousMap.ext
  intro p
  change (TopCat.of X).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of X)).δ j (top_integralSingularSphereFace f i)) p =
    (TopCat.of X).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
        (top_integralSingularSphereFace f (i.succAbove j))) p
  rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply]
  exact p_SphereConeNormalization_sphereFace_compatible f i j p

private theorem p_SphereConeNormalization_sphereFace_boundarySphereDesc
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) :
    sx_boundarySphereDesc
      (fun i => integralSingularSimplexEquiv 2 X (top_integralSingularSphereFace f i))
      (p_SphereConeNormalization_sphereFace_compatible f) = f := by
  let e := Simplex.stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hb : sx_boundaryDesc
      (fun i => integralSingularSimplexEquiv 2 X (top_integralSingularSphereFace f i))
      (p_SphereConeNormalization_sphereFace_compatible f) = f.comp ⟨e,e.continuous⟩ := by
    symm
    apply sx_boundaryDesc_unique
    intro i p
    exact (top_integralSingularSphereFace_apply f i p).symm
  apply ContinuousMap.ext
  intro p
  rw [sx_boundarySphereDesc]
  change sx_boundaryDesc
    (fun i => integralSingularSimplexEquiv 2 X (top_integralSingularSphereFace f i))
    (p_SphereConeNormalization_sphereFace_compatible f) (e.symm p) = f p
  rw [hb]
  exact congrArg f (e.apply_symm_apply p)


private theorem p_SphereConeNormalization_terminalSphereFace_compatible
    (g : Fin 4 → C(stdSimplex ℝ (Fin 3), X)) (x : X)
    (hg : ∀ i, ∀ p ∈ Simplex.boundary (Fin 3), g i p = x)
    (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
    g i (stdSimplex.map j.succAbove p) =
      g (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p) :=
  (hg i _ ⟨j, Simplex.map_succAbove_apply_pivot j p⟩).trans
    (hg (i.succAbove j) _
      ⟨j.predAbove i, Simplex.map_succAbove_apply_pivot (j.predAbove i) p⟩).symm

variable [SimplyConnectedSpace X]

private theorem top_exists_sphere_cone_terminal_faces
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) (x : X) :
    ∃ g : Fin 4 → C(stdSimplex ℝ (Fin 3), X),
      ∃ hg : ∀ i, ∀ p ∈ Simplex.boundary (Fin 3), g i p = x,
        f.Homotopic (sx_boundarySphereDesc g (p_SphereConeNormalization_terminalSphereFace_compatible g x hg)) ∧
        ∀ i, (top_integralSingularConeSphereMap x (top_integralSingularSphereFace f i)).Homotopic
          (sx_triangleSphereMap (g i) x (hg i)) := by
  classical
  have hn (i : Fin 4) := top_exists_triangle_cone_edge_homotopy x (top_integralSingularSphereFace f i)
  choose g hg F hF using hn
  refine ⟨g, hg, ?_, ?_⟩
  · have hcomp : ∀ (i : Fin 4) (j : Fin 3) (t : unitInterval)
        (p : stdSimplex ℝ (Fin 2)),
        F i (t, stdSimplex.map j.succAbove p) =
          F (i.succAbove j) (t, stdSimplex.map (j.predAbove i).succAbove p) := by
      intro i j t p
      rw [hF, hF, p_SphereConeNormalization_sphereFace_face_eq f i j]
    let B := sx_boundaryHomotopy (p_SphereConeNormalization_sphereFace_compatible f)
      (p_SphereConeNormalization_terminalSphereFace_compatible g x hg) F hcomp
    have H : (sx_boundarySphereDesc
        (fun i => integralSingularSimplexEquiv 2 X (top_integralSingularSphereFace f i))
        (p_SphereConeNormalization_sphereFace_compatible f)).Homotopic
          (sx_boundarySphereDesc g (p_SphereConeNormalization_terminalSphereFace_compatible g x hg)) :=
      ⟨B.comp (ContinuousMap.Homotopy.refl
        ⟨(Simplex.stdSimplexNormedBoundarySphereHomeomorph
          (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm,
          (Simplex.stdSimplexNormedBoundarySphereHomeomorph
            (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm.continuous⟩)⟩
    rw [p_SphereConeNormalization_sphereFace_boundarySphereDesc] at H
    exact H
  · intro i
    exact top_integralSingularConeSphereMap_homotopic_triangleSphereMap
      x (top_integralSingularSphereFace f i) (g i) (hg i) (F i) (hF i)

end scope_SphereConeNormalization_1
end source_SphereConeNormalization

/- Source: DifferentialGeometry.Topology.Homology.TriangleSphereFacePairing
SHA-256: 5d1f5dac57d21d9c98b2d4e839f2c8ee36115a69c93613bec840690d9670bfd0
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TriangleSphereFacePairing


open ContinuousMap

section scope_TriangleSphereFacePairing_1
open DifferentialGeometry DifferentialGeometry.Topology

universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private theorem top_integralSingularTriangleSphereHomologyPairing_freeSphereHomologyImage
    (x : X) (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) :
    top_integralSingularTriangleSphereHomologyPairing x
      (freeSphereHomologyImage 1 (top_simplexBoundarySphereClass.{u} 1) (ZerothHomotopy.mk f)) =
        ∑ i : Fin 4, (-1 : ℤ) ^ i.val •
          Additive.ofMul (top_integralSingularTriangleSphereClass x (top_integralSingularSphereFace f i)) := by
  rw [freeSphereHomologyImage_mk, top_simplexBoundarySphereClass, integralSingularCycleClass_map,
    top_integralSingularTriangleSphereHomologyPairing_cycle, integralSingularCycleMap_val,
    top_integralSingularChainMap_simplexBoundarySphereChain, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, top_integralSingularTriangleSpherePairing_simplex]

private theorem top_integralSingularTriangleSphereHomologyPairing_terminal_faces
    (x : X) (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X))
    (g : Fin 4 → C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ i, ∀ p ∈ Simplex.boundary (Fin 3), g i p = x)
    (hcones : ∀ i, (top_integralSingularConeSphereMap x (top_integralSingularSphereFace f i)).Homotopic
      (sx_triangleSphereMap (g i) x (hg i))) :
    top_integralSingularTriangleSphereHomologyPairing x
      (freeSphereHomologyImage 1 (top_simplexBoundarySphereClass.{u} 1) (ZerothHomotopy.mk f)) =
        ∑ i : Fin 4, (-1 : ℤ) ^ i.val •
          (Additive.ofMul ⟦sx_triangleGenLoop (g i) x (hg i)⟧ :
            Additive (HomotopyGroup (Fin 2) X x)) := by
  rw [top_integralSingularTriangleSphereHomologyPairing_freeSphereHomologyImage]
  apply Finset.sum_congr rfl
  intro i _
  rw [top_integralSingularTriangleSphereClass_eq_triangleGenLoop x _ (g i) (hg i) (hcones i)]

end scope_TriangleSphereFacePairing_1
end source_TriangleSphereFacePairing

/- Source: DifferentialGeometry.Topology.Simplex.TetrahedronJoinQuotient
SHA-256: d3e079f4cfde93e27cc37b192868069942e7789ea7a03e20d63a3ddc47f55f35
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TetrahedronJoinQuotient


open scoped unitInterval

section scope_TetrahedronJoinQuotient_1
open DifferentialGeometry DifferentialGeometry.Simplex

private def p_TetrahedronJoinQuotient_simplexPairRatio (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : unitInterval :=
  ⟨b / (a + b), div_nonneg hb (add_nonneg ha hb), by
    by_cases h : a + b = 0
    · simp [h]
    · exact (div_le_one (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h))).mpr (by linarith)⟩

private theorem p_TetrahedronJoinQuotient_simplexPairRatio_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * (p_TetrahedronJoinQuotient_simplexPairRatio a b ha hb : ℝ) = b := by
  by_cases h : a + b = 0
  · have hb0 : b = 0 := by linarith
    simp [p_TetrahedronJoinQuotient_simplexPairRatio, hb0]
  · exact mul_div_cancel₀ b h

private theorem p_TetrahedronJoinQuotient_simplexPairRatio_compl_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * (1 - (p_TetrahedronJoinQuotient_simplexPairRatio a b ha hb : ℝ)) = a := by
  rw [mul_sub, mul_one, p_TetrahedronJoinQuotient_simplexPairRatio_mul]
  ring

private theorem sx_tetrahedronJoin_surjective : Function.Surjective sx_tetrahedronJoin := by
  intro p
  have hsum : p.val 0 + p.val 1 + p.val 2 + p.val 3 = 1 := by
    simpa only [Fin.sum_univ_four] using p.property.2
  let s : unitInterval := ⟨p.val 2 + p.val 3,
    add_nonneg (p.property.1 2) (p.property.1 3), by
      linarith [p.property.1 0, p.property.1 1]⟩
  let t := p_TetrahedronJoinQuotient_simplexPairRatio (p.val 0) (p.val 1) (p.property.1 0) (p.property.1 1)
  let u := p_TetrahedronJoinQuotient_simplexPairRatio (p.val 2) (p.val 3) (p.property.1 2) (p.property.1 3)
  have hs : 1 - (s : ℝ) = p.val 0 + p.val 1 := by dsimp [s]; linarith
  refine ⟨(s, t, u), ?_⟩
  apply Subtype.ext
  funext i
  fin_cases i
  · change (1 - (s : ℝ)) * (1 - (t : ℝ)) = _
    rw [hs]
    exact p_TetrahedronJoinQuotient_simplexPairRatio_compl_mul _ _ _ _
  · change (1 - (s : ℝ)) * (t : ℝ) = _
    rw [hs]
    exact p_TetrahedronJoinQuotient_simplexPairRatio_mul _ _ _ _
  · change (s : ℝ) * (1 - (u : ℝ)) = _
    exact p_TetrahedronJoinQuotient_simplexPairRatio_compl_mul _ _ _ _
  · change (s : ℝ) * (u : ℝ) = _
    exact p_TetrahedronJoinQuotient_simplexPairRatio_mul _ _ _ _

private theorem sx_tetrahedronJoin_isQuotientMap : Topology.IsQuotientMap sx_tetrahedronJoin :=
  Topology.IsQuotientMap.of_surjective_continuous sx_tetrahedronJoin_surjective
    sx_tetrahedronJoin.continuous

variable {X : Type*} [TopologicalSpace X]

private theorem sx_tetrahedronJoin_factorsThrough (G : C(unitInterval × unitInterval × unitInterval, X))
    (hzero : ∀ t u v, G (0, t, u) = G (0, t, v))
    (hone : ∀ t u v, G (1, t, u) = G (1, v, u)) :
    Function.FactorsThrough G sx_tetrahedronJoin := by
  rintro ⟨s, t, u⟩ ⟨r, v, w⟩ h
  have h2 := congrArg (fun p : stdSimplex ℝ (Fin 4) => p.val 2) h
  have h3 := congrArg (fun p : stdSimplex ℝ (Fin 4) => p.val 3) h
  change (s : ℝ) * (1 - (u : ℝ)) = (r : ℝ) * (1 - (w : ℝ)) at h2
  change (s : ℝ) * (u : ℝ) = (r : ℝ) * (w : ℝ) at h3
  have hsr : s = r := Subtype.ext (by nlinarith [h2, h3])
  subst r
  by_cases hs0 : s = 0
  · subst s
    have h1 := congrArg (fun p : stdSimplex ℝ (Fin 4) => p.val 1) h
    change (1 - (0 : ℝ)) * (t : ℝ) = (1 - (0 : ℝ)) * (v : ℝ) at h1
    have htv : t = v := Subtype.ext (by simpa using h1)
    subst v
    exact hzero t u w
  by_cases hs1 : s = 1
  · subst s
    have huw : u = w := Subtype.ext (by simpa using h3)
    subst w
    exact hone t u v
  have hs0' : (s : ℝ) ≠ 0 := fun h => hs0 (Subtype.ext h)
  have hs1' : 1 - (s : ℝ) ≠ 0 := by
    intro hzero'
    apply hs1
    apply Subtype.ext
    dsimp
    linarith
  have huw : u = w := Subtype.ext (mul_left_cancel₀ hs0' h3)
  have h1 := congrArg (fun p : stdSimplex ℝ (Fin 4) => p.val 1) h
  change (1 - (s : ℝ)) * (t : ℝ) = (1 - (s : ℝ)) * (v : ℝ) at h1
  have htv : t = v := Subtype.ext (mul_left_cancel₀ hs1' h1)
  subst v
  subst w
  rfl

private def sx_tetrahedronJoinDesc (G : C(unitInterval × unitInterval × unitInterval, X))
    (hzero : ∀ t u v, G (0, t, u) = G (0, t, v))
    (hone : ∀ t u v, G (1, t, u) = G (1, v, u)) :
    C(stdSimplex ℝ (Fin 4), X) :=
  sx_tetrahedronJoin_isQuotientMap.lift G (sx_tetrahedronJoin_factorsThrough G hzero hone)

@[simp] private theorem sx_tetrahedronJoinDesc_comp (G : C(unitInterval × unitInterval × unitInterval, X))
    (hzero : ∀ t u v, G (0, t, u) = G (0, t, v))
    (hone : ∀ t u v, G (1, t, u) = G (1, v, u)) :
    (sx_tetrahedronJoinDesc G hzero hone).comp sx_tetrahedronJoin = G :=
  sx_tetrahedronJoin_isQuotientMap.lift_comp G (sx_tetrahedronJoin_factorsThrough G hzero hone)

@[simp] private theorem sx_tetrahedronJoinDesc_apply (G : C(unitInterval × unitInterval × unitInterval, X))
    (hzero : ∀ t u v, G (0, t, u) = G (0, t, v))
    (hone : ∀ t u v, G (1, t, u) = G (1, v, u)) (p : unitInterval × unitInterval × unitInterval) :
    sx_tetrahedronJoinDesc G hzero hone (sx_tetrahedronJoin p) = G p :=
  congrArg (fun f => f p) (sx_tetrahedronJoinDesc_comp G hzero hone)

end scope_TetrahedronJoinQuotient_1
end source_TetrahedronJoinQuotient

/- Source: DifferentialGeometry.Topology.Homotopy.CubicalBoundaryFilling
SHA-256: becbed2adea1b3ffef501f8cd8806c51ff607ff612cf3962fa2b392983012a50
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_CubicalBoundaryFilling

open scoped unitInterval
section scope_CubicalBoundaryFilling_1
open DifferentialGeometry DifferentialGeometry.Topology
variable {N X : Type*} [TopologicalSpace X] [DecidableEq N] {x : X}

private theorem top_genLoop_transAt_homotopic_of_group_eq [Nonempty N]
    (i : N) (a b c d : GenLoop N X x)
    (h : ((· * ·) : _ → _ → HomotopyGroup N X x) ⟦d⟧ ⟦a⟧ =
      ((· * ·) : _ → _ → HomotopyGroup N X x) ⟦b⟧ ⟦c⟧) :
    GenLoop.Homotopic (GenLoop.transAt i a d) (GenLoop.transAt i c b) := by
  rw [HomotopyGroup.mul_spec (i := i), HomotopyGroup.mul_spec (i := i)] at h
  exact Quotient.exact h

private theorem top_exists_square_of_homotopyGroup_mul_eq_mul [Nonempty N]
    (i : N) (a b c d : GenLoop N X x)
    (h : ((· * ·) : _ → _ → HomotopyGroup N X x) ⟦d⟧ ⟦a⟧ =
      ((· * ·) : _ → _ → HomotopyGroup N X x) ⟦b⟧ ⟦c⟧) :
    ∃ F : C(unitInterval × unitInterval, GenLoop {j : N // j ≠ i} X x),
      (∀ t, F (0, t) = GenLoop.toLoop i a t) ∧
      (∀ t, F (1, t) = GenLoop.toLoop i b t) ∧
      (∀ t, F (t, 0) = GenLoop.toLoop i c t) ∧
      (∀ t, F (t, 1) = GenLoop.toLoop i d t) := by
  apply RauzyN4.BingSquareFilling.exists_square_of_boundary_homotopic
  have hloop := GenLoop.homotopicTo i (top_genLoop_transAt_homotopic_of_group_eq i a b c d h)
  rwa [← GenLoop.fromLoop_trans_toLoop, GenLoop.to_from,
    ← GenLoop.fromLoop_trans_toLoop, GenLoop.to_from] at hloop

end scope_CubicalBoundaryFilling_1
end source_CubicalBoundaryFilling

/- Source: DifferentialGeometry.Topology.Simplex.TetrahedronFill
SHA-256: a3c3c03cc412ed3d8b52ccca55fe9261d11fc38b3def15031c9c188f5a4d8a68
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_TetrahedronFill

open scoped unitInterval
section scope_TetrahedronFill_1
open DifferentialGeometry DifferentialGeometry.Topology
variable {X : Type*} [TopologicalSpace X] {x : X}

private abbrev p_TetrahedronFill_Other := {j : Fin 2 // j ≠ 0}

private theorem p_TetrahedronFill_other_eq (j : p_TetrahedronFill_Other) : j = ⟨1, by decide⟩ := by
  apply Subtype.ext
  have h := j.property
  rcases j with ⟨j, hj⟩
  fin_cases j <;> simp_all

private def p_TetrahedronFill_joinFaceLoop (g : C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x) : GenLoop (Fin 2) X x :=
  GenLoop.congr x (Equiv.swap (0 : Fin 2) 1) (sx_triangleGenLoop g x hg)

private def p_TetrahedronFill_joinReverseFaceLoop (g : C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x) : GenLoop (Fin 2) X x :=
  ⟨⟨fun v => g (sx_triangleJoinReverse (v 1, v 0)), by fun_prop⟩, by
    rintro v ⟨i, hi⟩
    apply hg
    fin_cases i
    · change v 0 = 0 ∨ v 0 = 1 at hi
      rcases hi with h | h
      · refine ⟨1, ?_⟩
        change (1 - (v 1 : ℝ)) * (v 0 : ℝ) = 0
        simp [h]
      · refine ⟨0, ?_⟩
        change (1 - (v 1 : ℝ)) * (1 - (v 0 : ℝ)) = 0
        simp [h]
    · change v 1 = 0 ∨ v 1 = 1 at hi
      rcases hi with h | h
      · refine ⟨2, ?_⟩
        change (v 1 : ℝ) = 0
        simp [h]
      · refine ⟨0, ?_⟩
        change (1 - (v 1 : ℝ)) * (1 - (v 0 : ℝ)) = 0
        simp [h]⟩

private theorem p_TetrahedronFill_joinReverseFaceLoop_homotopic (g : C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x) :
    GenLoop.Homotopic (p_TetrahedronFill_joinReverseFaceLoop g hg) (sx_triangleGenLoop g x hg) := by
  refine ⟨{
    toContinuousMap := (sx_triangleJoinReverseHomotopyRel g hg).toContinuousMap.comp
      ⟨fun p => (p.1, p.2 1, p.2 0), by fun_prop⟩
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro v
    exact (sx_triangleJoinReverseHomotopyRel g hg).apply_zero (v 1, v 0)
  · intro v
    exact (sx_triangleJoinReverseHomotopyRel g hg).apply_one (v 1, v 0)
  · intro t v hv
    have hb : (v 1, v 0) ∈ {p : unitInterval × unitInterval |
        p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by
      obtain ⟨j, hj⟩ := hv
      fin_cases j
      · exact Or.inr (Or.inr hj)
      · rcases hj with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    exact (sx_triangleJoinReverseHomotopyRel g hg).eq_fst t hb

private theorem p_TetrahedronFill_joinFaceLoop_apply (g : C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x) (t u : unitInterval) :
    GenLoop.toLoop 0 (p_TetrahedronFill_joinFaceLoop g hg) u (fun _ : p_TetrahedronFill_Other => t) =
      g (sx_triangleJoin (t, u)) := by
  change g (sx_triangleJoin
    ((Cube.insertAt (0 : Fin 2) (u, fun _ : p_TetrahedronFill_Other => t)) ((Equiv.swap (0 : Fin 2) 1) 0),
      (Cube.insertAt (0 : Fin 2) (u, fun _ : p_TetrahedronFill_Other => t)) ((Equiv.swap (0 : Fin 2) 1) 1))) = _
  simp

private theorem p_TetrahedronFill_joinReverseFaceLoop_apply (g : C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x) (t u : unitInterval) :
    GenLoop.toLoop 0 (p_TetrahedronFill_joinReverseFaceLoop g hg) u (fun _ : p_TetrahedronFill_Other => t) =
      g (sx_triangleJoinReverse (t, u)) := by
  change g (sx_triangleJoinReverse
    ((Cube.insertAt (0 : Fin 2) (u, fun _ : p_TetrahedronFill_Other => t)) 1,
      (Cube.insertAt (0 : Fin 2) (u, fun _ : p_TetrahedronFill_Other => t)) 0)) = _
  simp

private theorem p_TetrahedronFill_triangleJoinReverse_surjective : Function.Surjective sx_triangleJoinReverse := by
  intro p
  have hsum : p.val 0 + p.val 1 + p.val 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using p.property.2
  let s : unitInterval := ⟨p.val 2, p.property.1 2, by linarith [p.property.1 0, p.property.1 1]⟩
  let t : unitInterval := ⟨p.val 1 / (p.val 0 + p.val 1),
    unitInterval.div_mem (p.property.1 1) (add_nonneg (p.property.1 0) (p.property.1 1))
      (by linarith [p.property.1 0])⟩
  have hst : (1 - (s : ℝ)) * (t : ℝ) = p.val 1 := by
    have hs : 1 - (s : ℝ) = p.val 0 + p.val 1 := by dsimp [s]; linarith
    rw [hs]
    by_cases h : p.val 0 + p.val 1 = 0
    · have hz : p.val 1 = 0 := by linarith [p.property.1 0, p.property.1 1]
      simp [t, hz]
    · exact mul_div_cancel₀ _ h
  refine ⟨(s,t), ?_⟩
  apply Subtype.ext
  funext i
  fin_cases i
  · change (1 - (s : ℝ)) * (1 - (t : ℝ)) = p.val 0
    rw [mul_sub, mul_one, hst]
    dsimp [s]
    linarith
  · exact hst
  · rfl


private def p_TetrahedronFill_loopFamilyCube (F : C(unitInterval × unitInterval, GenLoop p_TetrahedronFill_Other X x)) :
    C(unitInterval × unitInterval × unitInterval, X) :=
  ⟨fun p => F (p.2.1, p.2.2) (fun _ : p_TetrahedronFill_Other => p.1), by fun_prop⟩

private theorem p_TetrahedronFill_loopFamilyCube_zero (F : C(unitInterval × unitInterval, GenLoop p_TetrahedronFill_Other X x))
    (t u : unitInterval) : p_TetrahedronFill_loopFamilyCube F (0,t,u) = x :=
  GenLoop.boundary _ _ ⟨⟨1, by decide⟩, Or.inl rfl⟩

private theorem p_TetrahedronFill_loopFamilyCube_one (F : C(unitInterval × unitInterval, GenLoop p_TetrahedronFill_Other X x))
    (t u : unitInterval) : p_TetrahedronFill_loopFamilyCube F (1,t,u) = x :=
  GenLoop.boundary _ _ ⟨⟨1, by decide⟩, Or.inr rfl⟩

private theorem top_exists_tetrahedron_extension_of_triangleGenLoop_relation
    (g : Fin 4 → C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ i, ∀ p ∈ Simplex.boundary (Fin 3), g i p = x)
    (h : let q : Fin 4 → HomotopyGroup (Fin 2) X x := fun i =>
      ⟦sx_triangleGenLoop (g i) x (hg i)⟧
      q 0 * q 2 = q 1 * q 3) :
    ∃ F : C(stdSimplex ℝ (Fin 4), X),
      ∀ (i : Fin 4) (p : stdSimplex ℝ (Fin 3)),
        F (stdSimplex.map i.succAbove p) = g i p := by
  let q : Fin 4 → HomotopyGroup (Fin 2) X x := fun i =>
    ⟦sx_triangleGenLoop (g i) x (hg i)⟧
  change q 0 * q 2 = q 1 * q 3 at h
  have ha (i : Fin 4) : (⟦p_TetrahedronFill_joinFaceLoop (g i) (hg i)⟧ : HomotopyGroup (Fin 2) X x) = (q i)⁻¹ :=
    top_homotopyGroup_swap_eq_inv _
  have hb (i : Fin 4) : (⟦p_TetrahedronFill_joinReverseFaceLoop (g i) (hg i)⟧ : HomotopyGroup (Fin 2) X x) = q i :=
    Quotient.sound (p_TetrahedronFill_joinReverseFaceLoop_homotopic (g i) (hg i))
  have he : ((· * ·) : _ → _ → HomotopyGroup (Fin 2) X x)
      ⟦p_TetrahedronFill_joinReverseFaceLoop (g 2) (hg 2)⟧ ⟦p_TetrahedronFill_joinFaceLoop (g 1) (hg 1)⟧ =
      ((· * ·) : _ → _ → HomotopyGroup (Fin 2) X x)
        ⟦p_TetrahedronFill_joinFaceLoop (g 0) (hg 0)⟧ ⟦p_TetrahedronFill_joinReverseFaceLoop (g 3) (hg 3)⟧ := by
    rw [ha, ha, hb, hb]
    have he := congrArg (fun z => (q 0)⁻¹ * z * (q 1)⁻¹) h
    simpa [mul_assoc, mul_comm, mul_left_comm] using he
  obtain ⟨F, hbottom, htop, hleft, hright⟩ :=
    top_exists_square_of_homotopyGroup_mul_eq_mul 0
      (p_TetrahedronFill_joinFaceLoop (g 1) (hg 1)) (p_TetrahedronFill_joinFaceLoop (g 0) (hg 0))
      (p_TetrahedronFill_joinReverseFaceLoop (g 3) (hg 3)) (p_TetrahedronFill_joinReverseFaceLoop (g 2) (hg 2)) he
  let G := p_TetrahedronFill_loopFamilyCube F
  have hzero : ∀ t u v, G (0,t,u) = G (0,t,v) :=
    fun t u v => (p_TetrahedronFill_loopFamilyCube_zero F t u).trans (p_TetrahedronFill_loopFamilyCube_zero F t v).symm
  have hone : ∀ t u v, G (1,t,u) = G (1,v,u) :=
    fun t u v => (p_TetrahedronFill_loopFamilyCube_one F t u).trans (p_TetrahedronFill_loopFamilyCube_one F v u).symm
  let K := sx_tetrahedronJoinDesc G hzero hone
  have hk (p : unitInterval × unitInterval × unitInterval) :
      K (sx_tetrahedronJoin p) = G p := sx_tetrahedronJoinDesc_apply G hzero hone p
  have h0 (s u : unitInterval) : G (s,1,u) = g 0 (sx_triangleJoin (s,u)) := by
    change F (1,u) (fun _ : p_TetrahedronFill_Other => s) = _
    rw [htop]
    exact p_TetrahedronFill_joinFaceLoop_apply (g 0) (hg 0) s u
  have h1 (s u : unitInterval) : G (s,0,u) = g 1 (sx_triangleJoin (s,u)) := by
    change F (0,u) (fun _ : p_TetrahedronFill_Other => s) = _
    rw [hbottom]
    exact p_TetrahedronFill_joinFaceLoop_apply (g 1) (hg 1) s u
  have h2 (s t : unitInterval) : G (s,t,1) = g 2 (sx_triangleJoinReverse (s,t)) := by
    change F (t,1) (fun _ : p_TetrahedronFill_Other => s) = _
    rw [hright]
    exact p_TetrahedronFill_joinReverseFaceLoop_apply (g 2) (hg 2) s t
  have h3 (s t : unitInterval) : G (s,t,0) = g 3 (sx_triangleJoinReverse (s,t)) := by
    change F (t,0) (fun _ : p_TetrahedronFill_Other => s) = _
    rw [hleft]
    exact p_TetrahedronFill_joinReverseFaceLoop_apply (g 3) (hg 3) s t
  refine ⟨K, ?_⟩
  intro i p
  fin_cases i
  · obtain ⟨⟨s,u⟩, rfl⟩ := sx_triangleJoin_surjective p
    change K (stdSimplex.map (0 : Fin 4).succAbove (sx_triangleJoin (s,u))) = g 0 _
    rw [← sx_tetrahedronJoin_middle_one, hk, h0]
  · obtain ⟨⟨s,u⟩, rfl⟩ := sx_triangleJoin_surjective p
    change K (stdSimplex.map (1 : Fin 4).succAbove (sx_triangleJoin (s,u))) = g 1 _
    rw [← sx_tetrahedronJoin_middle_zero, hk, h1]
  · obtain ⟨⟨s,t⟩, rfl⟩ := p_TetrahedronFill_triangleJoinReverse_surjective p
    change K (stdSimplex.map (2 : Fin 4).succAbove (sx_triangleJoinReverse (s,t))) = g 2 _
    rw [← sx_tetrahedronJoin_last_one, hk, h2]
  · obtain ⟨⟨s,t⟩, rfl⟩ := p_TetrahedronFill_triangleJoinReverse_surjective p
    change K (stdSimplex.map (3 : Fin 4).succAbove (sx_triangleJoinReverse (s,t))) = g 3 _
    rw [← sx_tetrahedronJoin_last_zero, hk, h3]

private theorem top_exists_tetrahedron_extension_iff_triangleGenLoop_relation
    (g : Fin 4 → C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ i, ∀ p ∈ Simplex.boundary (Fin 3), g i p = x) :
    (∃ F : C(stdSimplex ℝ (Fin 4), X),
      ∀ (i : Fin 4) (p : stdSimplex ℝ (Fin 3)),
        F (stdSimplex.map i.succAbove p) = g i p) ↔
      (let q : Fin 4 → HomotopyGroup (Fin 2) X x := fun i =>
        ⟦sx_triangleGenLoop (g i) x (hg i)⟧;
        q 0 * q 2 = q 1 * q 3) := by
  constructor
  · rintro ⟨F, hF⟩
    have hskel : ∀ p : sx_tetrahedronOneSkeleton, F p.val = x := by
      intro p
      obtain ⟨i, q, hq⟩ := sx_exists_faceBoundaryIntoTetrahedronOneSkeleton_eq p
      have hmap : stdSimplex.map i.succAbove q.val = p.val := congrArg Subtype.val hq
      rw [← hmap, hF]
      exact hg i q.val q.property
    have hrel := top_triangleGenLoop_tetrahedron_face_relation F hskel
    have hgi (i : Fin 4) :
        g i = F.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩ := by
      ext p
      exact (hF i p).symm
    simpa only [hgi] using hrel
  · intro h
    exact top_exists_tetrahedron_extension_of_triangleGenLoop_relation g hg h

end scope_TetrahedronFill_1
end source_TetrahedronFill

/- Source: DifferentialGeometry.Topology.Simplex.BoundarySphereFilling
SHA-256: 8bad6aa015b588b813c2f70ea1663f963b57aaee3ab2b085f0b64ce4f02bf92f
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_BoundarySphereFilling


section scope_BoundarySphereFilling_1
open DifferentialGeometry DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X]

private theorem sx_boundarySphereDesc_nullhomotopic_of_extension
    (g : Fin 4 → C(stdSimplex ℝ (Fin 3), X))
    (hg : ∀ (i : Fin 4) (j : Fin 3) (p : stdSimplex ℝ (Fin 2)),
      g i (stdSimplex.map j.succAbove p) =
        g (i.succAbove j) (stdSimplex.map (j.predAbove i).succAbove p))
    (F : C(stdSimplex ℝ (Fin 4), X))
    (hF : ∀ i p, F (stdSimplex.map i.succAbove p) = g i p) :
    (sx_boundarySphereDesc g hg).Nullhomotopic := by
  let e := stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let j : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      stdSimplex ℝ (Fin 4)) :=
    ⟨fun z => (e.symm z).val, continuous_subtype_val.comp e.symm.continuous⟩
  have heq : F.comp j = sx_boundarySphereDesc g hg := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨q, rfl⟩ := e.surjective z
    obtain ⟨i, hi⟩ := q.property
    let p := faceDelete i ⟨q.val, hi⟩
    have hq : q = ⟨stdSimplex.map i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩ :=
      Subtype.ext (congrArg Subtype.val (faceInsert_faceDelete i ⟨q.val, hi⟩)).symm
    rw [hq, sx_boundarySphereDesc_face]
    change F ((e.symm (e _)).val) = _
    rw [Homeomorph.symm_apply_apply]
    exact hF i p
  let K : ContinuousMap.Homotopy F (ContinuousMap.const _ (F (stdSimplex.vertex (0 : Fin 4)))) :=
    { toContinuousMap := F.comp (sx_vertexContraction (0 : Fin 4))
      map_zero_left := fun p => congrArg F (sx_vertexContraction_zero (0 : Fin 4) p)
      map_one_left := fun p => congrArg F (sx_vertexContraction_one (0 : Fin 4) p) }
  rw [← heq]
  exact (show F.Nullhomotopic from ⟨_, ⟨K⟩⟩).comp_left j

end scope_BoundarySphereFilling_1
end source_BoundarySphereFilling

/- Source: DifferentialGeometry.Topology.Homology.SphereNullity
SHA-256: 54a56a5d7836b8baab03e3af0acec951998863baaf53cf05bd2236809abd1056
Retained proof text; only names, visibility, and scope commands are transported. -/
section source_SphereNullity


section scope_SphereNullity_1
open DifferentialGeometry DifferentialGeometry.Topology

universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private theorem top_nullhomotopic_of_freeSphereHomologyImage_simplexBoundary_eq_zero
    (x : X) (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X))
    (hf : freeSphereHomologyImage 1 (top_simplexBoundarySphereClass.{u} 1)
      (ZerothHomotopy.mk f) = 0) : f.Nullhomotopic := by
  obtain ⟨g, hg, H, hcones⟩ := top_exists_sphere_cone_terminal_faces f x
  have hs := top_integralSingularTriangleSphereHomologyPairing_terminal_faces x f g hg hcones
  rw [hf, map_zero] at hs
  let q : Fin 4 → HomotopyGroup (Fin 2) X x :=
    fun i => ⟦sx_triangleGenLoop (g i) x (hg i)⟧
  have hq : q 0 * q 2 = q 1 * q 3 := by
    have hsum : (∑ i : Fin 4, (-1 : ℤ) ^ i.val • Additive.ofMul (q i)) = 0 := hs.symm
    rw [Fin.sum_univ_four] at hsum
    norm_num at hsum
    apply Additive.ofMul.injective
    change Additive.ofMul (q 0) + Additive.ofMul (q 2) =
      Additive.ofMul (q 1) + Additive.ofMul (q 3)
    have heq : Additive.ofMul (q 0) - Additive.ofMul (q 1) +
        Additive.ofMul (q 2) - Additive.ofMul (q 3) = 0 := by
      convert hsum using 1
      abel
    have he : (Additive.ofMul (q 0) + Additive.ofMul (q 2)) -
        (Additive.ofMul (q 1) + Additive.ofMul (q 3)) = 0 := by
      calc
        _ = Additive.ofMul (q 0) - Additive.ofMul (q 1) +
            Additive.ofMul (q 2) - Additive.ofMul (q 3) := by abel
        _ = 0 := heq
    exact sub_eq_zero.mp he
  obtain ⟨F, hF⟩ := top_exists_tetrahedron_extension_of_triangleGenLoop_relation g hg hq
  obtain ⟨y, hy⟩ := sx_boundarySphereDesc_nullhomotopic_of_extension g _ F hF
  exact ⟨y, H.trans hy⟩

end scope_SphereNullity_1
end source_SphereNullity

open DifferentialGeometry.Topology

universe u

/-- In a genuinely simply connected target, a two-sphere whose actual integral
homology image is zero for every source class is nullhomotopic.  The proof above
builds the triangle pairing and fills all four tetrahedron faces. -/
theorem nullhomotopic_of_free_sphere_homology_images_eq_zero
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X))
    (hf : ∀ c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1),
      freeSphereHomologyImage 1 c (ZerothHomotopy.mk f) = 0) :
    f.Nullhomotopic := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact top_nullhomotopic_of_freeSphereHomologyImage_simplexBoundary_eq_zero
    x f (hf _)

/-- The same genuine nullity producer stated directly with the induced second
homology map.  The universe lift is the actual homeomorphic lift of the standard
two-sphere used by integral singular homology. -/
theorem nullhomotopic_of_induced_second_homology_map_eq_zero
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X))
    (hf : integralSingularHomologyMap 2
      (f.comp (liftedHomotopySphereDown.{u} 1)) = 0) :
    f.Nullhomotopic := by
  apply nullhomotopic_of_free_sphere_homology_images_eq_zero f
  intro c
  rw [freeSphereHomologyImage_mk, hf]
  rfl

end RauzyN4.BingSphereNullityCore
