import RauzyN4.OriginalRootPunctureCompactSmallFill
import RauzyN4.OriginalRootPunctureHitSingularChains

/-! Every actual singular 2-simplex small for one selected avoiding original
coface determines a genuine realized-hit relation triangle from its three
actual vertices. The same selected complete coface is a common upper witness.
No whole-chain or eventual-kernel assertion is made here. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.DowkerOne
set_option maxHeartbeats 8000000

namespace SmallSimplexHitTriangle
variable {r : Fin 12} {x : rootContact r}
variable {c : (integralSingularChains (Puncture r x)).X 2}
variable (D : ChainAvoidingCofaceCarrier 2 c)

abbrev selectedDepth : ℕ := 16 * D.coverData.depth

def selectedUpper (B : D.Vertex) : AvoidingLabel r x (selectedDepth D) :=
  ⟨B.val,D.coverData.avoid B.val B.property⟩

def simplexVertexPoint (σ : integralSingularSimplex 2 (Puncture r x))
    (i : Fin 3) : Puncture r x :=
  (integralSingularSimplexEquiv 2 (Puncture r x) σ) (stdSimplex.vertex i)

theorem simplexVertexPoint_mem {σ : integralSingularSimplex 2 (Puncture r x)}
    {B : D.Vertex}
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆
      D.ambientOpenSet B) (i : Fin 3) :
    simplexVertexPoint σ i ∈ D.ambientOpenSet B :=
  hσ ⟨stdSimplex.vertex i,rfl⟩

def simplexVertexLabel (σ : integralSingularSimplex 2 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆
      D.ambientOpenSet B) (i : Fin 3) : AvoidingLabel r x (selectedDepth D) :=
  exactAvoidingLabelOfMem (selectedUpper D B) (simplexVertexPoint σ i)
    (simplexVertexPoint_mem D hσ i)

theorem simplexVertexLabel_subset_selected
    (σ : integralSingularSimplex 2 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆
      D.ambientOpenSet B) (i : Fin 3) :
    (simplexVertexLabel D σ B hσ i).val.val ⊆ (selectedUpper D B).val.val :=
  exactAvoidingLabel_val_subset (selectedUpper D B) (simplexVertexPoint σ i)
    (simplexVertexPoint_mem D hσ i)

def simplexVertexRealized (σ : integralSingularSimplex 2 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆
      D.ambientOpenSet B) (i : Fin 3) : RealizedHitLabel r x (selectedDepth D) :=
  ⟨simplexVertexLabel D σ B hσ i,⟨simplexVertexPoint σ i,rfl⟩⟩

def simplexHitVertex (σ : integralSingularSimplex 2 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆
      D.ambientOpenSet B) (i : Fin 3) : HitVertex r x (selectedDepth D) :=
  ⟨simplexVertexRealized D σ B hσ i,
    ⟨selectedUpper D B,simplexVertexLabel_subset_selected D σ B hσ i⟩⟩

def smallSimplexTriangle (σ : integralSingularSimplex 2 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆
      D.ambientOpenSet B) :
    DowkerOne.Triangle (HitRelation r x (selectedDepth D)) :=
  ⟨simplexHitVertex D σ B hσ 0,simplexHitVertex D σ B hσ 1,simplexHitVertex D σ B hσ 2,
    ⟨selectedUpper D B,
      simplexVertexLabel_subset_selected D σ B hσ 0,
      simplexVertexLabel_subset_selected D σ B hσ 1,
      simplexVertexLabel_subset_selected D σ B hσ 2⟩⟩

theorem triangle_has_selected_upper
    (σ : integralSingularSimplex 2 (Puncture r x))
    (B : D.Vertex)
    (hσ : range (integralSingularSimplexEquiv 2 (Puncture r x) σ) ⊆
      D.ambientOpenSet B) :
    ∃ U : AvoidingLabel r x (selectedDepth D),
      HitBelow (smallSimplexTriangle D σ B hσ).a.val U ∧
      HitBelow (smallSimplexTriangle D σ B hσ).b.val U ∧
      HitBelow (smallSimplexTriangle D σ B hσ).c.val U :=
  (smallSimplexTriangle D σ B hσ).common

end SmallSimplexHitTriangle
end RauzyN4.PunctureGeometry
