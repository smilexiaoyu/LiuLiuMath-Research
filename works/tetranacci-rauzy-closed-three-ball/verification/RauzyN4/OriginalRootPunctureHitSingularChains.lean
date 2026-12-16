import RauzyN4.OriginalRootPunctureHitTriangleGeometry
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.TriangleFilling
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexMaps

/-! Realize the dual finite relation chains by actual singular chains in the
unchanged punctured original root. Edge boundaries commute on the nose. Every
relation triangle bounds because its three selected edge paths lie in one
complete simply connected avoiding coface envelope. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.DowkerOne
set_option maxHeartbeats 7000000

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem linearCombination_single_one_int
    {A M : Type*} [AddCommGroup M] [Module ℤ M]
    (v : A → M) (a : A) :
    Finsupp.linearCombination ℤ v (Finsupp.single a 1) = v a := by
  rw [Finsupp.linearCombination_single]
  exact (int_smul_eq_zsmul (inferInstance : Module ℤ M) 1 (v a)).trans
    (one_zsmul _)

theorem integralPathChain_map_actual (f : C(X,Y)) {a b : X} (p : Path a b) :
    (integralSingularChainMap f).f 1 (integralPathChain p) =
      integralPathChain (p.map f.continuous) := by
  rw [integralPathChain, integralSimplexChain_map]
  congr 1

abbrev HitC0 (r : Fin 12) (x : rootContact r) (n : ℕ) :=
  DowkerOne.C0 (HitRelation r x n)
abbrev HitC1 (r : Fin 12) (x : rootContact r) (n : ℕ) :=
  DowkerOne.C1 (HitRelation r x n)

def hitVertexChainValue {r : Fin 12} {x : rootContact r} {n : ℕ}
    (a : HitVertex r x n) : (integralSingularChains (Puncture r x)).X 0 :=
  integralVertexChain (hitVertexAnchor a)

def hitEdgeChainValue {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) :
    (integralSingularChains (Puncture r x)).X 1 :=
  integralPathChain (hitEdgePath e)

def hitVertexChainMap (r : Fin 12) (x : rootContact r) (n : ℕ) :
    HitC0 r x n →ₗ[ℤ] (integralSingularChains (Puncture r x)).X 0 :=
  Finsupp.linearCombination ℤ hitVertexChainValue

def hitEdgeChainMap (r : Fin 12) (x : rootContact r) (n : ℕ) :
    HitC1 r x n →ₗ[ℤ] (integralSingularChains (Puncture r x)).X 1 :=
  Finsupp.linearCombination ℤ hitEdgeChainValue

theorem hitEdgeChain_boundary (r : Fin 12) (x : rootContact r) (n : ℕ) :
    ((integralSingularChains (Puncture r x)).d 1 0).hom.comp
        (hitEdgeChainMap r x n) =
      (hitVertexChainMap r x n).comp (DowkerOne.d1 (HitRelation r x n)) := by
  apply Finsupp.lhom_ext'
  intro e
  apply LinearMap.ext_ring
  change ((integralSingularChains (Puncture r x)).d 1 0)
      (hitEdgeChainMap r x n (Finsupp.single e 1)) =
    hitVertexChainMap r x n
      (DowkerOne.d1 (HitRelation r x n) (Finsupp.single e 1))
  rw [show hitEdgeChainMap r x n (Finsupp.single e 1) =
      hitEdgeChainValue e from linearCombination_single_one_int _ _]
  rw [show DowkerOne.d1 (HitRelation r x n) (Finsupp.single e 1) =
      Finsupp.single e.b 1 - Finsupp.single e.a 1 from
        linearCombination_single_one_int _ _]
  change ((integralSingularChains (Puncture r x)).d 1 0)
      (integralPathChain (hitEdgePath e)) =
    hitVertexChainMap r x n
      (Finsupp.single e.b 1 - Finsupp.single e.a 1)
  rw [integralPathChain_boundary, map_sub]
  rw [show hitVertexChainMap r x n (Finsupp.single e.b 1) =
      hitVertexChainValue e.b from linearCombination_single_one_int _ _]
  rw [show hitVertexChainMap r x n (Finsupp.single e.a 1) =
      hitVertexChainValue e.a from linearCombination_single_one_int _ _]

  rfl


def hitTriangleEnvelopeSimplex
    {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    integralSingularSimplex 2 (HitTriangleEnvelope t) := by
  letI : SimplyConnectedSpace (HitTriangleEnvelope t) :=
    hitTriangleEnvelope_simplyConnected t
  exact Classical.choose
    (exists_integralPathTriangle_boundary
      (hitTriangleABPath t) (hitTriangleBCPath t) (hitTriangleACPath t))

theorem hitTriangleEnvelopeSimplex_boundary
    {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (integralSingularChains (HitTriangleEnvelope t)).d 2 1
        (integralSimplexChain 2 (hitTriangleEnvelopeSimplex t)) =
      integralPathChain (hitTriangleBCPath t) -
        integralPathChain (hitTriangleACPath t) +
          integralPathChain (hitTriangleABPath t) := by
  letI : SimplyConnectedSpace (HitTriangleEnvelope t) :=
    hitTriangleEnvelope_simplyConnected t
  exact Classical.choose_spec
    (exists_integralPathTriangle_boundary
      (hitTriangleABPath t) (hitTriangleBCPath t) (hitTriangleACPath t))


def hitTriangleFillChain
    {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (integralSingularChains (Puncture r x)).X 2 :=
  (integralSingularChainMap (hitTriangleEnvelopeToPuncture t)).f 2
    (integralSimplexChain 2 (hitTriangleEnvelopeSimplex t))

theorem hitTriangleFillChain_comm
    {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (integralSingularChains (Puncture r x)).d 2 1
        (hitTriangleFillChain t) =
      (integralSingularChainMap (hitTriangleEnvelopeToPuncture t)).f 1
        ((integralSingularChains (HitTriangleEnvelope t)).d 2 1
          (integralSimplexChain 2 (hitTriangleEnvelopeSimplex t))) := by
  let F := integralSingularChainMap (hitTriangleEnvelopeToPuncture t)
  let c := integralSimplexChain 2 (hitTriangleEnvelopeSimplex t)
  exact congrArg
    (fun g : (integralSingularChains (HitTriangleEnvelope t)).X 2 ⟶
      (integralSingularChains (Puncture r x)).X 1 => g c)
    (F.comm 2 1)


theorem hitTriangleFillChain_boundary
    {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (integralSingularChains (Puncture r x)).d 2 1
        (hitTriangleFillChain t) =
      hitEdgeChainValue (t.bc (HitRelation r x n)) -
        hitEdgeChainValue (t.ac (HitRelation r x n)) +
          hitEdgeChainValue (t.ab (HitRelation r x n)) := by
  rw [hitTriangleFillChain_comm]
  rw [hitTriangleEnvelopeSimplex_boundary, map_add, map_sub]
  rw [integralPathChain_map_actual, integralPathChain_map_actual,
    integralPathChain_map_actual]
  rw [hitTriangleBCPath_map, hitTriangleACPath_map,
    hitTriangleABPath_map]
  rfl


abbrev HitC2 (r : Fin 12) (x : rootContact r) (n : ℕ) :=
  DowkerOne.C2 (HitRelation r x n)

def hitTriangleFillMap (r : Fin 12) (x : rootContact r) (n : ℕ) :
    HitC2 r x n →ₗ[ℤ] (integralSingularChains (Puncture r x)).X 2 :=
  Finsupp.linearCombination ℤ hitTriangleFillChain

theorem hitTriangleFillMap_boundary
    (r : Fin 12) (x : rootContact r) (n : ℕ) :
    ((integralSingularChains (Puncture r x)).d 2 1).hom.comp
        (hitTriangleFillMap r x n) =
      (hitEdgeChainMap r x n).comp (DowkerOne.d2 (HitRelation r x n)) := by
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  change ((integralSingularChains (Puncture r x)).d 2 1)
      (hitTriangleFillMap r x n (Finsupp.single t 1)) =
    hitEdgeChainMap r x n
      (DowkerOne.d2 (HitRelation r x n) (Finsupp.single t 1))
  rw [show hitTriangleFillMap r x n (Finsupp.single t 1) =
      hitTriangleFillChain t from linearCombination_single_one_int _ _]
  rw [show DowkerOne.d2 (HitRelation r x n) (Finsupp.single t 1) =
      DowkerOne.triangleBoundary (HitRelation r x n) t from
        linearCombination_single_one_int _ _]
  rw [hitTriangleFillChain_boundary]
  unfold DowkerOne.triangleBoundary
  rw [map_add, map_sub]
  rw [show hitEdgeChainMap r x n
      (Finsupp.single (t.bc (HitRelation r x n)) 1) =
        hitEdgeChainValue (t.bc (HitRelation r x n)) from
          linearCombination_single_one_int _ _]
  rw [show hitEdgeChainMap r x n
      (Finsupp.single (t.ac (HitRelation r x n)) 1) =
        hitEdgeChainValue (t.ac (HitRelation r x n)) from
          linearCombination_single_one_int _ _]
  rw [show hitEdgeChainMap r x n
      (Finsupp.single (t.ab (HitRelation r x n)) 1) =
        hitEdgeChainValue (t.ab (HitRelation r x n)) from
          linearCombination_single_one_int _ _]

end RauzyN4.PunctureGeometry
