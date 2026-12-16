import RauzyN4.OriginalRootPunctureSmallCoverSimplices

/-! Linear degree 0/1/2 maps from actual singular chains to the finite
realized-hit relation of one fixed compact avoiding coface cover. A basis
simplex not contained in one cover member is sent to zero. On small chains all
nonzero basis simplices are contained, and the maps commute with d1 and d2. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.DowkerOne
set_option maxHeartbeats 12000000

namespace CompactAvoidingCofaceCover
variable {r : Fin 12} {x : rootContact r} {K : Set (Puncture r x)}
variable (D : CompactAvoidingCofaceCover K)

def SimplexSmall (n : ℕ) (σ : integralSingularSimplex n (Puncture r x)) : Prop :=
  ∃ B : D.Vertex,
    range (integralSingularSimplexEquiv n (Puncture r x) σ) ⊆ D.openSet B

noncomputable def simplexUpper {n : ℕ}
    (σ : integralSingularSimplex n (Puncture r x))
    (hσ : D.SimplexSmall n σ) : D.Vertex := Classical.choose hσ

theorem simplexUpper_spec {n : ℕ}
    (σ : integralSingularSimplex n (Puncture r x))
    (hσ : D.SimplexSmall n σ) :
    range (integralSingularSimplexEquiv n (Puncture r x) σ) ⊆
      D.openSet (D.simplexUpper σ hσ) := Classical.choose_spec hσ

def zeroPoint (σ : integralSingularSimplex 0 (Puncture r x)) : Puncture r x :=
  TopCat.toSSetObj₀Equiv σ

theorem zeroPoint_mem (σ : integralSingularSimplex 0 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 0 (Puncture r x) σ) ⊆ D.openSet B) :
    zeroPoint σ ∈ D.openSet B := by
  apply hσ
  refine ⟨default,?_⟩
  rw [zeroPoint,TopCat.toSSetObj₀Equiv_apply]
  rfl


def zeroValue (σ : integralSingularSimplex 0 (Puncture r x)) :
    HitC0 r x D.HitDepth := by
  classical
  exact if hσ : D.SimplexSmall 0 σ then
    Finsupp.single
      (D.pointVertex (zeroPoint σ) (D.simplexUpper σ hσ)
        (zeroPoint_mem D σ (D.simplexUpper σ hσ) (D.simplexUpper_spec σ hσ))) 1
  else 0

def edgeValue (σ : integralSingularSimplex 1 (Puncture r x)) :
    HitC1 r x D.HitDepth := by
  classical
  exact if hσ : D.SimplexSmall 1 σ then
    Finsupp.single
      (D.simplexEdge σ (D.simplexUpper σ hσ) (D.simplexUpper_spec σ hσ)) 1
  else 0

def triangleValue (σ : integralSingularSimplex 2 (Puncture r x)) :
    HitC2 r x D.HitDepth := by
  classical
  exact if hσ : D.SimplexSmall 2 σ then
    Finsupp.single
      (D.simplexTriangle σ (D.simplexUpper σ hσ) (D.simplexUpper_spec σ hσ)) 1
  else 0

def vertexChainMap :
    (integralSingularChains (Puncture r x)).X 0 →ₗ[ℤ] HitC0 r x D.HitDepth :=
  (integralSingularChainBasis 0 (Puncture r x)).constr
    (M' := HitC0 r x D.HitDepth) ℕ (D.zeroValue)

def edgeChainMap :
    (integralSingularChains (Puncture r x)).X 1 →ₗ[ℤ] HitC1 r x D.HitDepth :=
  (integralSingularChainBasis 1 (Puncture r x)).constr
    (M' := HitC1 r x D.HitDepth) ℕ (D.edgeValue)

def triangleChainMap :
    (integralSingularChains (Puncture r x)).X 2 →ₗ[ℤ] HitC2 r x D.HitDepth :=
  (integralSingularChainBasis 2 (Puncture r x)).constr
    (M' := HitC2 r x D.HitDepth) ℕ (D.triangleValue)

theorem vertexChainMap_simplex_of_small
    (σ : integralSingularSimplex 0 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 0 (Puncture r x) σ) ⊆ D.openSet B) :
    D.vertexChainMap (integralSimplexChain 0 σ) =
      Finsupp.single (D.pointVertex (zeroPoint σ) B (zeroPoint_mem D σ B hσ)) 1 := by
  rw [← integralSingularChainBasis_apply]
  unfold vertexChainMap
  rw [(integralSingularChainBasis 0 (Puncture r x)).constr_basis]
  simp only [zeroValue,dif_pos (show D.SimplexSmall 0 σ from ⟨B,hσ⟩)]
  exact congrArg (fun v => Finsupp.single v (1 : ℤ))
    (D.pointVertex_eq_of_same_point (zeroPoint σ) _ _ _ _)

theorem edgeChainMap_simplex_of_small
    (σ : integralSingularSimplex 1 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B) :
    D.edgeChainMap (integralSimplexChain 1 σ) =
      Finsupp.single (D.simplexEdge σ B hσ) 1 := by
  rw [← integralSingularChainBasis_apply]
  unfold edgeChainMap
  rw [(integralSingularChainBasis 1 (Puncture r x)).constr_basis]
  simp only [edgeValue,dif_pos (show D.SimplexSmall 1 σ from ⟨B,hσ⟩)]
  exact congrArg (fun e => Finsupp.single e (1 : ℤ))
    (D.simplexEdge_eq_of_same_simplex σ _ _ _ _)
theorem triangleChainMap_simplex_of_small
    (σ : integralSingularSimplex 2 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆ D.openSet B) :
    D.triangleChainMap (integralSimplexChain 2 σ) =
      Finsupp.single (D.simplexTriangle σ B hσ) 1 := by
  rw [← integralSingularChainBasis_apply]
  unfold triangleChainMap
  rw [(integralSingularChainBasis 2 (Puncture r x)).constr_basis]
  simp only [triangleValue,dif_pos (show D.SimplexSmall 2 σ from ⟨B,hσ⟩)]
  exact congrArg (fun t => Finsupp.single t (1 : ℤ))
    (D.simplexTriangle_eq_of_same_simplex σ _ _ _ _)

end CompactAvoidingCofaceCover
end RauzyN4.PunctureGeometry
