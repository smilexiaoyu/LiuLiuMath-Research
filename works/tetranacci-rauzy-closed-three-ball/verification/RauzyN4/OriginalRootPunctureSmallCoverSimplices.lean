import RauzyN4.OriginalRootPunctureKernelGeometricTransition
import DifferentialGeometry.Topology.Homology.HurewiczOneKernel

/-! Canonical exact-hit vertices and genuine realized-hit edges/triangles for
actual singular simplices lying in one member of a compact avoiding coface
cover.  The underlying exact-hit vertex depends only on the actual point; the
chosen cover member supplies only the proof that it is an avoiding vertex. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.DowkerOne
set_option maxHeartbeats 10000000

namespace CompactAvoidingCofaceCover
variable {r : Fin 12} {x : rootContact r} {K : Set (Puncture r x)}
variable (D : CompactAvoidingCofaceCover K)

abbrev HitDepth : ℕ := 16 * D.depth

def selectedUpper (B : D.Vertex) : AvoidingLabel r x D.HitDepth :=
  ⟨B.val,D.avoid B.val B.property⟩

def pointLabel (y : Puncture r x) (B : D.Vertex)
    (hy : y ∈ D.openSet B) : AvoidingLabel r x D.HitDepth :=
  exactAvoidingLabelOfMem (D.selectedUpper B) y hy

def pointRealized (y : Puncture r x) (B : D.Vertex)
    (hy : y ∈ D.openSet B) : RealizedHitLabel r x D.HitDepth :=
  ⟨D.pointLabel y B hy,⟨y,rfl⟩⟩

def pointVertex (y : Puncture r x) (B : D.Vertex)
    (hy : y ∈ D.openSet B) : HitVertex r x D.HitDepth :=
  ⟨D.pointRealized y B hy,D.selectedUpper B,
    exactAvoidingLabel_val_subset (D.selectedUpper B) y hy⟩

theorem pointVertex_eq_of_same_point (y : Puncture r x)
    (B C : D.Vertex) (hyB : y ∈ D.openSet B) (hyC : y ∈ D.openSet C) :
    D.pointVertex y B hyB = D.pointVertex y C hyC := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rfl


def simplexOnePathPoint (σ : integralSingularSimplex 1 (Puncture r x))
    (t : unitInterval) : Puncture r x := integralSimplexPath σ t

theorem simplexOnePathPoint_mem
    (σ : integralSingularSimplex 1 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B)
    (t : unitInterval) : simplexOnePathPoint σ t ∈ D.openSet B := by
  apply hσ
  exact ⟨stdSimplexHomeomorphUnitInterval.symm t,rfl⟩

def simplexSourceLabel
    (σ : integralSingularSimplex 1 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B) :
    AvoidingLabel r x D.HitDepth :=
  D.pointLabel (simplexOnePathPoint σ 0) B
    (simplexOnePathPoint_mem D σ B hσ 0)

def simplexTargetLabel
    (σ : integralSingularSimplex 1 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B) :
    AvoidingLabel r x D.HitDepth :=
  D.pointLabel (simplexOnePathPoint σ 1) B
    (simplexOnePathPoint_mem D σ B hσ 1)

def simplexSourceVertex
    (σ : integralSingularSimplex 1 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B) :
    HitVertex r x D.HitDepth :=
  D.pointVertex (simplexOnePathPoint σ 0) B
    (simplexOnePathPoint_mem D σ B hσ 0)

def simplexTargetVertex
    (σ : integralSingularSimplex 1 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B) :
    HitVertex r x D.HitDepth :=
  D.pointVertex (simplexOnePathPoint σ 1) B
    (simplexOnePathPoint_mem D σ B hσ 1)


theorem simplexSourceBelow
    (σ : integralSingularSimplex 1 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B) :
    HitBelow (D.simplexSourceVertex σ B hσ).val (D.selectedUpper B) :=
  exactAvoidingLabel_val_subset (D.selectedUpper B)
    (simplexOnePathPoint σ 0) (simplexOnePathPoint_mem D σ B hσ 0)

theorem simplexTargetBelow
    (σ : integralSingularSimplex 1 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B) :
    HitBelow (D.simplexTargetVertex σ B hσ).val (D.selectedUpper B) :=
  exactAvoidingLabel_val_subset (D.selectedUpper B)
    (simplexOnePathPoint σ 1) (simplexOnePathPoint_mem D σ B hσ 1)

def simplexEdge
    (σ : integralSingularSimplex 1 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B) :
    DowkerOne.Edge (HitRelation r x D.HitDepth) :=
  ⟨D.simplexSourceVertex σ B hσ,D.simplexTargetVertex σ B hσ,
    D.selectedUpper B,D.simplexSourceBelow σ B hσ,D.simplexTargetBelow σ B hσ⟩

theorem simplexEdge_eq_of_same_simplex
    (σ : integralSingularSimplex 1 (Puncture r x))
    (B C : D.Vertex)
    (hσB : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet B)
    (hσC : range (integralSingularSimplexEquiv 1 (Puncture r x) σ) ⊆ D.openSet C) :
    D.simplexEdge σ B hσB = D.simplexEdge σ C hσC := by
  cases D.pointVertex_eq_of_same_point (simplexOnePathPoint σ 0) B C
    (simplexOnePathPoint_mem D σ B hσB 0)
    (simplexOnePathPoint_mem D σ C hσC 0)
  cases D.pointVertex_eq_of_same_point (simplexOnePathPoint σ 1) B C
    (simplexOnePathPoint_mem D σ B hσB 1)
    (simplexOnePathPoint_mem D σ C hσC 1)
  rfl

def simplexTwoVertexPoint (σ : integralSingularSimplex 2 (Puncture r x))
    (i : Fin 3) : Puncture r x :=
  integralSingularSimplexEquiv 2 (Puncture r x) σ (stdSimplex.vertex i)

theorem simplexTwoVertexPoint_mem
    (σ : integralSingularSimplex 2 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆ D.openSet B)
    (i : Fin 3) : simplexTwoVertexPoint σ i ∈ D.openSet B :=
  hσ ⟨stdSimplex.vertex i,rfl⟩

def simplexTwoVertex
    (σ : integralSingularSimplex 2 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆ D.openSet B)
    (i : Fin 3) : HitVertex r x D.HitDepth :=
  D.pointVertex (simplexTwoVertexPoint σ i) B
    (simplexTwoVertexPoint_mem D σ B hσ i)
theorem simplexTwoVertexBelow
    (σ : integralSingularSimplex 2 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆ D.openSet B)
    (i : Fin 3) :
    HitBelow (D.simplexTwoVertex σ B hσ i).val (D.selectedUpper B) :=
  exactAvoidingLabel_val_subset (D.selectedUpper B)
    (simplexTwoVertexPoint σ i) (simplexTwoVertexPoint_mem D σ B hσ i)

def simplexTriangle
    (σ : integralSingularSimplex 2 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆ D.openSet B) :
    DowkerOne.Triangle (HitRelation r x D.HitDepth) :=
  ⟨D.simplexTwoVertex σ B hσ 0,D.simplexTwoVertex σ B hσ 1,
    D.simplexTwoVertex σ B hσ 2,D.selectedUpper B,
    D.simplexTwoVertexBelow σ B hσ 0,D.simplexTwoVertexBelow σ B hσ 1,
    D.simplexTwoVertexBelow σ B hσ 2⟩

theorem simplexTriangle_eq_of_same_simplex
    (σ : integralSingularSimplex 2 (Puncture r x))
    (B C : D.Vertex)
    (hσB : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆ D.openSet B)
    (hσC : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆ D.openSet C) :
    D.simplexTriangle σ B hσB = D.simplexTriangle σ C hσC := by
  cases D.pointVertex_eq_of_same_point (simplexTwoVertexPoint σ 0) B C
    (simplexTwoVertexPoint_mem D σ B hσB 0)
    (simplexTwoVertexPoint_mem D σ C hσC 0)
  cases D.pointVertex_eq_of_same_point (simplexTwoVertexPoint σ 1) B C
    (simplexTwoVertexPoint_mem D σ B hσB 1)
    (simplexTwoVertexPoint_mem D σ C hσC 1)
  cases D.pointVertex_eq_of_same_point (simplexTwoVertexPoint σ 2) B C
    (simplexTwoVertexPoint_mem D σ B hσB 2)
    (simplexTwoVertexPoint_mem D σ C hσC 2)
  rfl

end CompactAvoidingCofaceCover
end RauzyN4.PunctureGeometry
